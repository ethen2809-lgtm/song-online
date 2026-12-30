// server/index.ts
import { randomBytes, randomInt } from "node:crypto";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { createServer } from "node:http";
import { fileURLToPath } from "node:url";

// src/engine/bank.ts
var START_MIN = 100;
var START_MAX = 1e7;
var ALL_IDS = ["player", "ai1", "ai2", "ai3", "ai4"];
var stakeOptions = (start) => [...new Set([0.02, 0.05, 0.1, 0.25].map((f) => Math.max(1, Math.round(start * f))))];
function createBank(start, record = {}) {
  return { start, chips: Object.fromEntries(ALL_IDS.map((id) => [id, start])), record, lastWinnerId: null, stake: 0, lastChange: {} };
}
var potOf = (bank, game) => bank.stake * game.players.length;
function placeStakes(bank, ids, stake, refill = (id) => id !== "player") {
  const chips = { ...bank.chips };
  for (const id of ids) {
    if (refill(id) && (chips[id] ?? 0) < stake) chips[id] = bank.start;
    chips[id] = (chips[id] ?? bank.start) - stake;
  }
  return { ...bank, chips, stake, lastChange: {} };
}
var count = (record, id, key) => {
  const old = record[id] ?? { win: 0, loss: 0 };
  return { ...record, [id]: { ...old, [key]: old[key] + 1 } };
};
function settle(bank, game) {
  if (game.status !== "finished") return bank;
  const winner = game.winnerIds[0] ?? null;
  const pot = potOf(bank, game);
  const chips = { ...bank.chips };
  const lastChange = {};
  let { record } = bank;
  for (const { id } of game.players) {
    const paid = winner === null ? bank.stake : id === winner ? pot : 0;
    chips[id] = (chips[id] ?? 0) + paid;
    lastChange[id] = paid - bank.stake;
    if (winner !== null) record = count(record, id, id === winner ? "win" : "loss");
  }
  return { ...bank, chips, record, lastChange, stake: 0, lastWinnerId: winner ?? bank.lastWinnerId };
}

// src/online/protocol.ts
var CODE_ALPHABET = "ABCDEFGHJKMNPQRSTUVWXYZ23456789";
var CODE_LENGTH = 5;
var cleanCode = (text) => [...text.toUpperCase()].filter((c) => CODE_ALPHABET.includes(c)).join("").slice(0, CODE_LENGTH);

// src/engine/rules.ts
var TOTAL_CARDS = 109;
var TOTAL_JOKERS = 5;
var JOKERS_PER_DECK = { 1: 2, 2: 3 };
var HAND_SIZE = { 4: 22, 5: 20 };
var DEFAULT_RULES = {
  minComboSize: 3,
  maxNewCombo: 5,
  maxSambung: 2,
  minNaturalCards: 1,
  firstPlayer: "random"
};

// src/engine/deck.ts
var SUITS = ["S", "H", "C", "D"];
var RANKS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13];
function createDeck() {
  const cards = [];
  for (const deck of [1, 2]) {
    for (const suit of SUITS) {
      for (const rank of RANKS) {
        cards.push({ id: `D${deck}-${suit}-${rank}`, deck, joker: false, suit, rank });
      }
    }
    for (let i = 1; i <= JOKERS_PER_DECK[deck]; i++) {
      cards.push({ id: `D${deck}-JOKER-${i}`, deck, joker: true });
    }
  }
  assertFullDeck(cards);
  return cards;
}
function shuffleDeck(cards, random = Math.random) {
  const out = [...cards];
  for (let i = out.length - 1; i > 0; i--) {
    const j = Math.floor(random() * (i + 1));
    [out[i], out[j]] = [out[j], out[i]];
  }
  return out;
}
function dealCards(deck, playerCount) {
  assertFullDeck(deck);
  const dealt = HAND_SIZE[playerCount] * playerCount;
  const hands = Array.from({ length: playerCount }, () => []);
  for (let i = 0; i < dealt; i++) hands[i % playerCount].push(deck[i]);
  return { hands, reserve: deck.slice(dealt) };
}
function assertFullDeck(cards) {
  const ids = new Set(cards.map((c) => c.id));
  const jokers = cards.filter((c) => c.joker).length;
  if (cards.length !== TOTAL_CARDS || ids.size !== TOTAL_CARDS || jokers !== TOTAL_JOKERS) {
    throw new Error(`Deck tidak valid: ${cards.length} kartu, ${ids.size} ID unik, ${jokers} Joker.`);
  }
}

// src/engine/validation.ts
var fail = (error) => ({ ok: false, error });
var isNatural = (c) => !c.joker;
var ACE_LOW = 1;
var ACE_HIGH = 14;
var rankAt = (pos) => pos === ACE_HIGH ? 1 : pos;
var layoutKey = (slots) => slots.map((s) => `${s.pos}${s.asSuit}${s.card.joker ? "*" : ""}`).sort().join("|");
function fillPositions(positions, suit, cards) {
  if (positions.length !== cards.length) return null;
  const free = new Set(positions);
  const slots = [];
  const put = (card, pos) => {
    free.delete(pos);
    slots.push({ card, asSuit: suit, asRank: rankAt(pos), pos });
  };
  for (const card of cards) {
    if (!isNatural(card)) continue;
    if (card.suit !== suit) return null;
    const options = card.rank === 1 ? [ACE_HIGH, ACE_LOW] : [card.rank];
    const pos = options.find((p) => free.has(p));
    if (pos === void 0) return null;
    put(card, pos);
  }
  const gaps = [...free].sort((a, b) => a - b);
  const jokers = cards.filter((c) => c.joker);
  if (gaps.length !== jokers.length) return null;
  jokers.forEach((j, i) => put(j, gaps[i]));
  return slots.sort((a, b) => a.pos - b.pos);
}
var isValidRun = (start, end) => start >= ACE_LOW && end <= ACE_HIGH && !(start === ACE_LOW && end >= 13) && !(end === ACE_HIGH && start <= 2);
var range = (from, to) => Array.from({ length: Math.max(0, to - from + 1) }, (_, i) => from + i);
function validateJoker(slots, rules = DEFAULT_RULES) {
  const natural = slots.filter((s) => !s.card.joker).length;
  if (natural < rules.minNaturalCards) {
    return fail(`Kombinasi harus memuat minimal ${rules.minNaturalCards} kartu asli, tidak boleh Joker semua.`);
  }
  if (slots.some((s) => s.card.joker && (!s.asSuit || !s.asRank))) return fail("Joker belum mewakili kartu apa pun.");
  return { ok: true };
}
function validateSeri(cards, rules = DEFAULT_RULES) {
  if (cards.length < rules.minComboSize) return fail(`Seri minimal ${rules.minComboSize} kartu.`);
  if (cards.length > rules.maxNewCombo) return fail(`Seri maksimal ${rules.maxNewCombo} kartu.`);
  const natural = cards.filter(isNatural);
  if (natural.length < rules.minNaturalCards) {
    return fail(`Seri harus memuat minimal ${rules.minNaturalCards} kartu asli.`);
  }
  if (new Set(natural.map((c) => c.suit)).size > 1) return fail("Semua kartu Seri harus bersimbol sama.");
  const suits = natural.length ? [natural[0].suit] : SUITS;
  const layouts = [];
  for (const suit of suits) {
    for (let start = ACE_HIGH - cards.length + 1; start >= ACE_LOW; start--) {
      const end = start + cards.length - 1;
      const slots = fillPositions(range(start, end), suit, cards);
      if (slots && validateJoker(slots, rules).ok) layouts.push(slots);
    }
  }
  return layouts.length ? { ok: true, layouts } : fail(explainSeri(natural));
}
function explainSeri(natural) {
  const ranks = natural.map((c) => c.rank);
  if (new Set(ranks).size < ranks.length) return "Seri tidak boleh memuat dua kartu dengan nilai yang sama.";
  if (ranks.includes(13) && ranks.includes(1) && ranks.includes(2)) {
    return "As tidak boleh berada di tengah: K-A-2 bukan Seri yang valid.";
  }
  return "Urutan kartu Seri harus berurutan tanpa celah.";
}
function pokSlots(cards, rank, existing) {
  const count2 = { S: 0, H: 0, C: 0, D: 0 };
  for (const s of existing) count2[s.asSuit]++;
  const ordered = [...cards].sort((a, b) => Number(a.joker) - Number(b.joker));
  return ordered.map((card, i) => {
    const suit = card.joker ? SUITS.reduce((best, s) => count2[s] < count2[best] ? s : best) : card.suit;
    count2[suit]++;
    return { card, asSuit: suit, asRank: rank, pos: existing.length + i + 1 };
  });
}
function validatePok(cards, rules = DEFAULT_RULES) {
  if (cards.length < rules.minComboSize) return fail(`Pok minimal ${rules.minComboSize} kartu.`);
  if (cards.length > rules.maxNewCombo) return fail(`Pok maksimal ${rules.maxNewCombo} kartu.`);
  const natural = cards.filter(isNatural);
  if (natural.length < Math.max(1, rules.minNaturalCards)) return fail("Pok harus memuat kartu asli, tidak boleh Joker semua.");
  if (new Set(natural.map((c) => c.rank)).size > 1) return fail("Semua kartu Pok harus bernilai sama.");
  return { ok: true, layouts: [pokSlots(cards, natural[0].rank, [])] };
}
var hasPok = (table, rank) => table.some((k) => k.type === "pok" && k.slots[0].asRank === rank);
var RANK_NAME = { 1: "As", 11: "J", 12: "Q", 13: "K" };
var pokBlockMessage = (rank) => `${RANK_NAME[rank] ?? rank} sudah menjadi Pok di meja, jadi tidak bisa disambung satuan ke Seri. Sambungkan 2 kartu berurutan sekaligus, atau pakai Joker.`;
function validateSambung(combo, cards, table = [], rules = DEFAULT_RULES) {
  if (!cards.length) return fail("Pilih kartu yang ingin disambungkan.");
  if (cards.length > rules.maxSambung) return fail(`Sambung maksimal ${rules.maxSambung} kartu per giliran.`);
  const natural = cards.filter(isNatural);
  if (combo.type === "pok") {
    const rank = combo.slots[0].asRank;
    if (natural.some((c) => c.rank !== rank)) return fail("Kartu tidak senilai dengan Pok tersebut.");
    return { ok: true, layouts: [pokSlots(cards, rank, combo.slots)] };
  }
  const suit = combo.slots[0].asSuit;
  if (natural.some((c) => c.suit !== suit)) return fail("Simbol kartu tidak sama dengan Seri tersebut.");
  const low = combo.slots[0].pos;
  const high = combo.slots[combo.slots.length - 1].pos;
  const layouts = [];
  let blocked = null;
  for (const [start, end] of [[high + 1, high + cards.length], [low - cards.length, low - 1]]) {
    if (!isValidRun(Math.min(start, low), Math.max(end, high))) continue;
    const slots = fillPositions(range(start, end), suit, cards);
    if (!slots) continue;
    if (slots.length === 1 && !slots[0].card.joker && hasPok(table, slots[0].asRank)) blocked = slots[0].asRank;
    else layouts.push(slots);
  }
  if (!layouts.length && blocked) return fail(pokBlockMessage(blocked));
  return layouts.length ? { ok: true, layouts } : fail("Kartu harus berurutan dan menyambung ke satu ujung Seri.");
}
var validateBuang = (cards) => cards.length === 1 && cards[0].joker ? { ok: true, slots: [] } : fail("Hanya Joker yang boleh dibuang, satu per giliran.");
function validateOpening(cards, rules = DEFAULT_RULES) {
  const seri = validateSeri(cards, rules);
  return seri.ok ? seri : fail(`Langkah pertamamu wajib membuka dengan Seri. ${seri.error}`);
}
function takeCards(player, cardIds) {
  if (!cardIds.length) return fail("Belum ada kartu yang dipilih.");
  if (new Set(cardIds).size !== cardIds.length) return fail("Kartu yang sama tidak boleh digunakan dua kali.");
  const cards = [];
  for (const id of cardIds) {
    const card = player.hand.find((c) => c.id === id);
    if (!card) return fail("Ada kartu yang tidak kamu miliki.");
    cards.push(card);
  }
  return { ok: true, cards };
}
function validateMove(state, playerId, move) {
  if (state.status !== "playing") return fail("Permainan sudah berakhir.");
  const player = state.players.find((p) => p.id === playerId);
  if (!player) return fail("Pemain tidak ditemukan.");
  if (player.status !== "playing") return fail("Pemain yang sudah mati tidak bisa bermain lagi.");
  if (state.players[state.currentIndex].id !== playerId) return fail("Belum giliranmu.");
  const taken = takeCards(player, move.cardIds);
  if (!taken.ok) return taken;
  const { cards } = taken;
  let check;
  if (!player.hasOpened) {
    if (move.kind !== "seri") return fail("Kamu wajib membuka dengan Seri terlebih dahulu.");
    check = validateOpening(cards, state.rules);
  } else if (move.kind === "seri") {
    check = validateSeri(cards, state.rules);
  } else if (move.kind === "buang") {
    return validateBuang(cards);
  } else if (move.kind === "pok") {
    check = validatePok(cards, state.rules);
  } else {
    const combo = state.combos.find((c) => c.id === move.comboId);
    if (!combo) return fail("Kombinasi tujuan tidak ditemukan.");
    check = validateSambung(combo, cards, state.combos, state.rules);
  }
  if (!check.ok) return check;
  const slots = move.layoutKey ? check.layouts.find((l) => layoutKey(l) === move.layoutKey) : check.layouts[0];
  return slots ? { ok: true, slots } : fail("Posisi Joker yang dipilih tidak valid.");
}

// src/engine/turnManager.ts
var currentPlayer = (state) => state.players[state.currentIndex];
function addHistory(state, entry) {
  return { ...state, history: [...state.history, { ...entry, id: state.history.length + 1, turn: state.turn }] };
}
function cardPoints(card) {
  if (card.joker) return 0;
  return card.rank === 1 ? 10 : Math.min(card.rank, 10);
}
var handPoints = (hand) => hand.reduce((sum, c) => sum + cardPoints(c), 0);
function checkWinner(state, now = Date.now()) {
  if (state.status !== "playing") return state;
  const winner = state.players.find((p) => p.status === "playing" && p.hand.length === 0);
  return winner ? finish(state, [winner], "Menang: seluruh kartu habis", now) : state;
}
function finish(state, winners, text, now) {
  const ids = winners.map((w) => w.id);
  let next = {
    ...state,
    status: "finished",
    winnerIds: ids,
    players: state.players.map((p) => ids.includes(p.id) ? { ...p, status: "winner" } : p)
  };
  if (!ids.length) next = addHistory(next, { at: now, kind: "draw", playerId: null, slots: [], text });
  for (const id of ids) next = addHistory(next, { at: now, kind: "win", playerId: id, slots: [], text });
  return next;
}
function nextTurn(state, now = Date.now()) {
  if (state.status !== "playing") return state;
  const n = state.players.length;
  for (let step = 1; step <= n; step++) {
    const index = (state.currentIndex + step) % n;
    if (state.players[index].status === "playing") return { ...state, currentIndex: index, turn: state.turn + 1 };
  }
  const ranked = state.players.filter((p) => p.hasOpened).sort((a, b) => handPoints(a.hand) - handPoints(b.hand) || (b.deathOrder ?? 0) - (a.deathOrder ?? 0));
  if (!ranked.length) return finish(state, [], "Semua pemain korslet, tidak ada pemenang", now);
  const [winner, second] = ranked;
  const least = handPoints(winner.hand);
  const tie = second && handPoints(second.hand) === least;
  return finish(state, [winner], `Menang: ${tie ? `poin sama (${least}), tetapi mati belakangan` : `poin sisa kartu terkecil (${least})`}`, now);
}
function markPlayerDead(state, playerId, now = Date.now()) {
  const player = state.players.find((p) => p.id === playerId);
  if (state.status !== "playing" || !player || player.status !== "playing") return state;
  const deathOrder = state.players.filter((p) => p.status === "dead").length + 1;
  const next = {
    ...state,
    players: state.players.map((p) => p.id === playerId ? { ...p, status: "dead", deathOrder } : p)
  };
  const text = player.hasOpened ? "Mati: tidak ada langkah valid" : "Korslet: tidak punya Seri pembuka, langsung hangus";
  return addHistory(next, { at: now, kind: "dead", playerId, slots: [], text });
}

// src/engine/gameEngine.ts
var HUMAN_ID = "player";
function createGame(playerCount, rules = {}, random = Math.random, now = Date.now(), extra = {}) {
  const config = { ...DEFAULT_RULES, ...rules };
  const { hands, reserve } = dealCards(shuffleDeck(createDeck(), random), playerCount);
  const players = hands.map((hand, i) => ({
    id: i === 0 ? HUMAN_ID : `ai${i}`,
    name: extra.names?.[i === 0 ? HUMAN_ID : `ai${i}`] || (i === 0 ? "Player" : `AI ${i}`),
    isHuman: i === 0,
    ...extra.seats?.[i],
    // permainan online menentukan sendiri isi kursinya
    hand,
    status: "playing",
    hasOpened: false
  }));
  const starter = players.findIndex((p) => p.id === extra.starterId);
  const currentIndex = starter >= 0 ? starter : config.firstPlayer === "human" ? 0 : Math.floor(random() * playerCount);
  const state = {
    playerCount,
    rules: config,
    players,
    combos: [],
    discards: [],
    reserve,
    history: [],
    currentIndex,
    turn: 1,
    status: "playing",
    winnerIds: [],
    startedAt: now
  };
  const text = `${hands[0].length} kartu per pemain, ${reserve.length} kartu cadangan. ${players[currentIndex].name} mulai.`;
  return addHistory(state, { at: now, kind: "start", playerId: null, slots: [], text });
}
function placeOnTable(combos, move, playerId, turn) {
  if (move.kind === "buang") return combos;
  if (move.kind !== "sambung") {
    return [...combos, { id: `K${combos.length + 1}`, type: move.kind, ownerId: playerId, slots: move.slots, additions: [] }];
  }
  return combos.map(
    (c) => c.id === move.comboId ? {
      ...c,
      slots: [...c.slots, ...move.slots].sort((a, b) => a.pos - b.pos),
      additions: [...c.additions, { playerId, turn, slots: move.slots }]
    } : c
  );
}
function executeMove(state, playerId, move, now = Date.now()) {
  const check = validateMove(state, playerId, move);
  if (!check.ok) return check;
  const { slots } = check;
  const player = state.players.find((p) => p.id === playerId);
  const used = new Set(move.cardIds);
  if (move.kind === "buang") {
    const discarded = player.hand.filter((c) => used.has(c.id));
    let next2 = {
      ...state,
      discards: [...state.discards, ...discarded],
      players: state.players.map((p) => p.id === playerId ? { ...p, hand: p.hand.filter((c) => !used.has(c.id)) } : p)
    };
    next2 = addHistory(next2, { at: now, kind: "buang", playerId, slots: [], discarded, text: "Membuang Joker" });
    return { ok: true, state: nextTurn(checkWinner(next2, now), now) };
  }
  const combos = placeOnTable(state.combos, { ...move, slots }, playerId, state.turn);
  const combo = move.kind === "sambung" ? combos.find((c) => c.id === move.comboId) : combos[combos.length - 1];
  let next = {
    ...state,
    combos,
    players: state.players.map(
      (p) => p.id === playerId ? { ...p, hasOpened: true, hand: p.hand.filter((c) => !used.has(c.id)) } : p
    )
  };
  const kind = player.hasOpened ? move.kind : "open";
  next = addHistory(next, { at: now, kind, playerId, slots, comboType: combo.type, result: combo.slots, text: describe(kind, combo, slots) });
  next = checkWinner(next, now);
  return { ok: true, state: nextTurn(next, now) };
}
function describe(kind, combo, slots) {
  const base = { open: "Membuka Seri", seri: "Mengeluarkan Seri", pok: "Mengeluarkan Pok", sambung: `Menyambung ${combo.type === "seri" ? "Seri" : "Pok"}` }[kind];
  const jokers = slots.filter((s) => s.card.joker).length;
  return jokers ? `${base} menggunakan ${jokers > 1 ? `${jokers} ` : ""}Joker` : base;
}
function passIfStuck(state, now = Date.now()) {
  if (state.status !== "playing") return state;
  const player = currentPlayer(state);
  if (hasLegalMove(state, player)) return state;
  return nextTurn(markPlayerDead(state, player.id, now), now);
}
var hasLegalMove = (state, player) => getLegalMoves(state, player).length > 0;
function getLegalMoves(state, player) {
  const jokers = player.hand.filter((c) => c.joker);
  const natural = player.hand.filter((c) => !c.joker);
  const moves = [];
  const add = (kind, slots, comboId) => moves.push({ kind, comboId, slots, cardIds: slots.map((s) => s.card.id), layoutKey: layoutKey(slots) });
  const cover = (suit, positions) => {
    const picked = [];
    let j = 0;
    for (const pos of positions) {
      const rank = pos === ACE_HIGH ? 1 : pos;
      const card = natural.find((c) => c.suit === suit && c.rank === rank && !picked.includes(c));
      if (card) picked.push(card);
      else if (j < jokers.length) picked.push(jokers[j++]);
      else return null;
    }
    return picked;
  };
  for (const suit of SUITS) {
    for (let start = ACE_LOW; start <= ACE_HIGH - state.rules.minComboSize + 1; start++) {
      for (let end = start + state.rules.minComboSize - 1; end <= Math.min(ACE_HIGH, start + state.rules.maxNewCombo - 1); end++) {
        const positions = Array.from({ length: end - start + 1 }, (_, i) => start + i);
        const cards = cover(suit, positions);
        if (!cards) break;
        if (cards.filter((c) => !c.joker).length < state.rules.minNaturalCards) continue;
        const slots = fillPositions(positions, suit, cards);
        if (slots) add("seri", slots);
      }
    }
  }
  if (!player.hasOpened) return moves;
  if (jokers.length) moves.push({ kind: "buang", slots: [], cardIds: [jokers[0].id], layoutKey: "buang" });
  for (const rank of RANKS) {
    for (const subset of subsets(natural.filter((c) => c.rank === rank))) {
      if (!subset.length) continue;
      for (let j = 0; j <= jokers.length; j++) {
        const v = validatePok([...subset, ...jokers.slice(0, j)], state.rules);
        if (v.ok) add("pok", v.layouts[0]);
      }
    }
  }
  for (const combo of state.combos) {
    if (combo.type === "pok") {
      const same = natural.filter((c) => c.rank === combo.slots[0].asRank);
      for (const subset of subsets(same)) {
        for (let j = 0; j <= jokers.length; j++) {
          const v = validateSambung(combo, [...subset, ...jokers.slice(0, j)], state.combos, state.rules);
          if (v.ok) add("sambung", v.layouts[0], combo.id);
        }
      }
      continue;
    }
    const suit = combo.slots[0].asSuit;
    const low = combo.slots[0].pos;
    const high = combo.slots[combo.slots.length - 1].pos;
    for (let n = 1; n <= state.rules.maxSambung; n++) {
      for (const start of [high + 1, low - n]) {
        if (!isValidRun(Math.min(start, low), Math.max(start + n - 1, high))) continue;
        const positions = Array.from({ length: n }, (_, i) => start + i);
        const cards = cover(suit, positions);
        const slots = cards && fillPositions(positions, suit, cards);
        if (!slots || n === 1 && !slots[0].card.joker && hasPok(state.combos, slots[0].asRank)) continue;
        add("sambung", slots, combo.id);
      }
    }
  }
  return moves;
}
function subsets(items) {
  return items.reduce((acc, item) => acc.concat(acc.map((s) => [...s, item])), [[]]);
}

// src/engine/aiPlayer.ts
var WEIGHT = { CARDS: 3, LEFTOVER: 10, JOKER: 8, OPEN_ENDS: 1, POINTS: 0.5 };
var MAX_CANDIDATES = 60;
var jokersIn = (m) => m.kind === "buang" ? 1 : m.slots.filter((s) => s.card.joker).length;
var quickScore = (m) => m.cardIds.length * WEIGHT.CARDS - jokersIn(m) * WEIGHT.JOKER;
var biggest = (moves) => moves.reduce((a, b) => quickScore(b) > quickScore(a) ? b : a);
var without = (hand, m) => hand.filter((c) => !m.cardIds.includes(c.id));
function leftoverAfter(state, hand, combos, playerId) {
  let rest = hand;
  let table = combos;
  while (rest.length) {
    const moves = getLegalMoves({ combos: table, rules: state.rules }, { hand: rest, hasOpened: true });
    if (!moves.length) break;
    const best = biggest(moves);
    rest = without(rest, best);
    table = placeOnTable(table, best, playerId, 0);
  }
  return rest.length * WEIGHT.LEFTOVER + handPoints(rest) * WEIGHT.POINTS;
}
function openEnds(hand, combos) {
  return hand.filter(
    (c) => !c.joker && combos.some(
      (k) => k.type === "pok" ? k.slots[0].asRank === c.rank : k.slots[0].asSuit === c.suit && (k.slots[0].pos - 1 === c.rank || k.slots[k.slots.length - 1].pos + 1 === (c.rank === 1 ? 14 : c.rank))
    )
  ).length;
}
function getAIAction(state, player, difficulty = "hard", random = Math.random) {
  const moves = getLegalMoves(state, player);
  if (!moves.length) return null;
  const finishing = moves.find((m) => m.cardIds.length === player.hand.length);
  if (finishing) return finishing;
  if (difficulty === "easy") return moves[Math.floor(random() * moves.length)];
  if (difficulty === "medium") return biggest(moves);
  const candidates = moves.sort((a, b) => quickScore(b) - quickScore(a)).slice(0, MAX_CANDIDATES);
  let best = candidates[0];
  let bestScore = -Infinity;
  for (const move of candidates) {
    const rest = without(player.hand, move);
    const table = placeOnTable(state.combos, move, player.id, state.turn);
    const score = quickScore(move) - leftoverAfter(state, rest, table, player.id) + openEnds(rest, table) * WEIGHT.OPEN_ENDS;
    if (score > bestScore) {
      best = move;
      bestScore = score;
    }
  }
  return best;
}
function playAITurn(state, now = Date.now(), difficulty = "hard") {
  if (state.status !== "playing") return state;
  const player = currentPlayer(state);
  const move = getAIAction(state, player, difficulty);
  if (!move) return passIfStuck(state, now);
  const result = executeMove(state, player.id, move, now);
  if (!result.ok) throw new Error(`AI mencoba langkah ilegal: ${result.error}`);
  return result.state;
}

// server/room.ts
var SPEED = Number(process.env.SONG_SPEED) || 1;
var AI_DELAY = 1e3 / SPEED;
var STUCK_DELAY = 1800 / SPEED;
var AWAY_DELAY = 8e3 / SPEED;
var HOST_AWAY = 2e4 / SPEED;
var LOBBY_AWAY = 6e4 / SPEED;
var ROOM_IDLE = 10 * 6e4 / SPEED;
var fail2 = (error) => ({ ok: false, error });
var Room = class {
  constructor(code, options) {
    this.code = code;
    this.options = options;
    this.bank = createBank(options.start);
    this.seats = Array.from({ length: options.playerCount }, (_, i) => ({
      id: `s${i}`,
      name: "",
      avatar: i,
      token: null,
      kind: "empty",
      listeners: /* @__PURE__ */ new Set(),
      awaySince: 0
    }));
    this.bank = { ...this.bank, chips: Object.fromEntries(this.seats.map((s) => [s.id, options.start])) };
  }
  code;
  options;
  seats;
  hostId = "s0";
  game = null;
  bank;
  timer = null;
  turnKey = "";
  turnStart = 0;
  lastActive = Date.now();
  closed = false;
  get phase() {
    return this.game ? this.game.status : "lobby";
  }
  seatOf(token) {
    return this.seats.find((s) => s.token !== null && s.token === token);
  }
  has(token) {
    return Boolean(this.seatOf(token));
  }
  /** Menempati kursi kosong, atau menggantikan AI bila permainan sudah berjalan. */
  join(token, profile) {
    const seat = this.seats.find((s) => s.kind === "empty") ?? this.seats.find((s) => s.kind === "ai");
    if (!seat) return fail2("Meja sudah penuh.");
    if (seat.kind === "ai") this.resetChips(seat);
    Object.assign(seat, { token, kind: "human", awaySince: Date.now() });
    this.applyProfile(seat, profile);
    this.changed();
    return { ok: true };
  }
  resetChips(seat) {
    const { [seat.id]: _gone, ...record } = this.bank.record;
    this.bank = { ...this.bank, record, chips: { ...this.bank.chips, [seat.id]: this.bank.start - this.bank.stake } };
  }
  applyProfile(seat, profile) {
    const taken = new Set(this.seats.filter((s) => s !== seat && s.kind !== "empty").map((s) => s.name));
    const base = profile.name || "Pemain";
    let name = base;
    for (let n = 2; taken.has(name); n++) name = `${base.slice(0, 10)} ${n}`;
    seat.name = name;
    seat.avatar = profile.avatar;
    this.syncPlayer(seat);
  }
  syncPlayer(seat) {
    if (!this.game) return;
    this.game = {
      ...this.game,
      players: this.game.players.map((p) => p.id === seat.id ? { ...p, name: seat.name, isHuman: seat.kind === "human" } : p)
    };
  }
  toAI(seat) {
    const names = new Set(this.seats.map((s) => s.name));
    const name = ["AI 1", "AI 2", "AI 3", "AI 4", "AI 5"].find((n) => !names.has(n));
    Object.assign(seat, { token: null, kind: "ai", name });
    this.syncPlayer(seat);
  }
  act(token, action) {
    const seat = this.seatOf(token);
    if (!seat) return fail2("Kamu tidak ada di meja ini.");
    switch (action.type) {
      case "start":
        if (seat.id !== this.hostId) return fail2("Hanya pembuat meja yang bisa memulai.");
        if (this.phase === "playing") return fail2("Permainan sedang berjalan.");
        this.start();
        break;
      case "move": {
        const reply = this.move(seat, action.move);
        if (!reply.ok) return reply;
        break;
      }
      case "profile":
        this.applyProfile(seat, action.profile);
        break;
      case "leave":
        this.leave(seat);
        break;
    }
    this.changed();
    return { ok: true };
  }
  start() {
    for (const seat of this.seats) if (seat.kind === "empty") this.toAI(seat);
    const stake = stakeOptions(this.options.start)[this.options.stakeIndex];
    this.game = createGame(this.options.playerCount, {}, Math.random, Date.now(), {
      seats: this.seats.map((s) => ({ id: s.id, name: s.name, isHuman: s.kind === "human" })),
      starterId: this.bank.lastWinnerId
    });
    this.bank = placeStakes(this.bank, this.seats.map((s) => s.id), stake, () => true);
  }
  move(seat, move) {
    if (!this.game) return fail2("Permainan belum dimulai.");
    const result = executeMove(this.game, seat.id, move);
    if (!result.ok) return result;
    this.setGame(result.state);
    return { ok: true };
  }
  setGame(next) {
    const finished = this.game?.status === "playing" && next.status === "finished";
    this.game = next;
    if (finished) this.bank = settle(this.bank, next);
  }
  leave(seat) {
    seat.listeners.clear();
    if (this.game) this.toAI(seat);
    else Object.assign(seat, { token: null, kind: "empty", name: "" });
    if (seat.id === this.hostId) this.passHost();
    if (!this.seats.some((s) => s.kind === "human")) this.close();
  }
  passHost() {
    const next = this.seats.find((s) => s.kind === "human" && s.listeners.size) ?? this.seats.find((s) => s.kind === "human");
    if (next) this.hostId = next.id;
  }
  close() {
    this.closed = true;
    if (this.timer) clearTimeout(this.timer);
  }
  /** Mendengarkan perubahan. Mengembalikan fungsi untuk berhenti. */
  listen(token, listener) {
    const seat = this.seatOf(token);
    if (!seat) return null;
    if (!this.seats.some((s) => s.listeners.size)) this.turnKey = "";
    seat.listeners.add(listener);
    this.changed();
    return () => {
      if (!seat.listeners.delete(listener) || seat.listeners.size) return;
      seat.awaySince = Date.now();
      this.changed();
    };
  }
  /** Dipanggil berkala: merapikan kursi yang ditinggal. */
  sweep(now) {
    if (this.seats.some((s) => s.listeners.size)) this.lastActive = now;
    const away = (s, limit) => s.kind === "human" && !s.listeners.size && now - s.awaySince > limit;
    let dirty = false;
    if (!this.game) {
      for (const seat of this.seats) {
        if (away(seat, LOBBY_AWAY)) {
          this.leave(seat);
          dirty = true;
        }
      }
    }
    const host = this.seats.find((s) => s.id === this.hostId);
    if (away(host, HOST_AWAY) && this.seats.some((s) => s.listeners.size)) {
      this.passHost();
      dirty = true;
    }
    if (dirty && !this.closed) this.changed();
  }
  changed() {
    if (this.closed) return;
    if (this.seats.some((s) => s.listeners.size)) this.lastActive = Date.now();
    this.schedule();
    for (const seat of this.seats) {
      if (!seat.listeners.size) continue;
      const view = this.viewFor(seat);
      for (const send2 of seat.listeners) send2(view);
    }
  }
  /** Kapan giliran sekarang harus diselesaikan oleh server, atau null bila menunggu. */
  dueAt() {
    if (!this.game || this.game.status !== "playing" || !this.seats.some((s) => s.listeners.size)) return null;
    const player = currentPlayer(this.game);
    const seat = this.seats.find((s) => s.id === player.id);
    if (seat.kind !== "human") {
      const watched = this.game.players.some((p) => p.status === "playing" && this.seats.find((s) => s.id === p.id).kind === "human");
      return this.turnStart + (watched ? AI_DELAY : AI_DELAY / 2);
    }
    if (!hasLegalMove(this.game, player)) return this.turnStart + STUCK_DELAY;
    const limit = this.turnStart + this.options.turnLimit * 1e3 / SPEED;
    return seat.listeners.size ? limit : Math.min(limit, Math.max(seat.awaySince, this.turnStart) + AWAY_DELAY);
  }
  schedule() {
    const key = this.game ? `${this.game.startedAt}:${this.game.turn}` : "";
    if (key !== this.turnKey) {
      this.turnKey = key;
      this.turnStart = Date.now();
    }
    if (this.timer) clearTimeout(this.timer);
    const due = this.dueAt();
    this.timer = due === null ? null : setTimeout(() => this.runTurn(), Math.max(0, due - Date.now()));
  }
  runTurn() {
    if (this.closed || !this.game || this.game.status !== "playing") return;
    const player = currentPlayer(this.game);
    const human = this.seats.find((s) => s.id === player.id).kind === "human";
    this.setGame(hasLegalMove(this.game, player) ? playAITurn(this.game, Date.now(), human ? "hard" : this.options.difficulty) : passIfStuck(this.game));
    this.changed();
  }
  /** Meja dilihat dari satu kursi: dia selalu 'player', yang lain ai1.. sesuai urutan giliran. */
  viewFor(viewer) {
    const n = this.seats.length;
    const at = this.seats.indexOf(viewer);
    const rename = new Map(this.seats.map((s, i) => [s.id, i === at ? "player" : `ai${(i - at + n) % n}`]));
    const id = (real) => rename.get(real);
    const keys = (r) => Object.fromEntries(Object.entries(r).map(([k, v]) => [id(k), v]));
    const rotate = (list) => [...list.slice(at), ...list.slice(0, at)];
    const g = this.game;
    const due = this.dueAt();
    const activeHuman = g?.status === "playing" && this.seats.find((s) => s.id === currentPlayer(g).id).kind === "human";
    const reveal = g?.status === "finished";
    const player = (p) => ({
      ...p,
      id: id(p.id),
      isHuman: p.id === viewer.id,
      hand: reveal || p.id === viewer.id ? p.hand : hide(p.hand.length, id(p.id))
    });
    return {
      code: this.code,
      phase: this.phase,
      isHost: viewer.id === this.hostId,
      options: this.options,
      seats: this.seats.map((s) => ({
        id: id(s.id),
        name: s.name,
        avatar: s.avatar,
        kind: s.kind,
        connected: s.listeners.size > 0,
        isHost: s.id === this.hostId
      })),
      game: g && {
        ...g,
        players: rotate(g.players).map(player),
        currentIndex: (g.currentIndex - at + n) % n,
        winnerIds: g.winnerIds.map(id),
        reserve: hide(g.reserve.length, "reserve"),
        combos: g.combos.map((k) => ({ ...k, ownerId: id(k.ownerId), additions: k.additions.map((a) => ({ ...a, playerId: id(a.playerId) })) })),
        history: g.history.map((h) => ({ ...h, playerId: h.playerId && id(h.playerId) }))
      },
      bank: g && {
        ...this.bank,
        chips: keys(this.bank.chips),
        record: keys(this.bank.record),
        lastChange: keys(this.bank.lastChange),
        lastWinnerId: this.bank.lastWinnerId && id(this.bank.lastWinnerId)
      },
      remainingMs: activeHuman && due !== null && this.options.turnLimit ? Math.max(0, due - Date.now()) : null
    };
  }
};
var hide = (count2, owner) => Array.from({ length: count2 }, (_, i) => ({ id: `tertutup-${owner}-${i}`, deck: 1, joker: true }));

// server/index.ts
var PORT = Number(process.env.PORT) || 3e3;
var MAX_ROOMS = 300;
var MAX_BODY = 4096;
var rooms = /* @__PURE__ */ new Map();
var page = readFileSync(fileURLToPath(new URL("./index.html", import.meta.url)), "utf8").replace(
  "<head>",
  '<head><meta name="song-online" content="1">'
);
var assetDir = fileURLToPath(new URL("./assets/", import.meta.url));
var assets = new Map(existsSync(assetDir) ? readdirSync(assetDir).map((f) => [`/assets/${f}`, readFileSync(assetDir + f)]) : []);
var MIME = { js: "text/javascript", css: "text/css", svg: "image/svg+xml", woff2: "font/woff2" };
var isObject = (v) => typeof v === "object" && v !== null && !Array.isArray(v);
function readProfile(v) {
  const o = isObject(v) ? v : {};
  const name = typeof o.name === "string" ? o.name.replace(/[\p{C}]/gu, "").trim().slice(0, 12) : "";
  return { name, avatar: Number.isInteger(o.avatar) && o.avatar >= 0 && o.avatar < 8 ? o.avatar : 0 };
}
function readOptions(v) {
  if (!isObject(v)) return null;
  const { playerCount, start, stakeIndex, difficulty, turnLimit } = v;
  if (playerCount !== 4 && playerCount !== 5) return null;
  if (!Number.isInteger(start) || start < START_MIN || start > START_MAX) return null;
  if (!Number.isInteger(stakeIndex) || stakeOptions(start)[stakeIndex] === void 0) return null;
  if (difficulty !== "easy" && difficulty !== "medium" && difficulty !== "hard") return null;
  if (turnLimit !== 15 && turnLimit !== 30 && turnLimit !== 60) return null;
  return { playerCount, start, stakeIndex, difficulty, turnLimit };
}
function readMove(v) {
  if (!isObject(v)) return null;
  const { kind, cardIds, comboId, layoutKey: layoutKey2 } = v;
  if (kind !== "seri" && kind !== "pok" && kind !== "sambung" && kind !== "buang") return null;
  if (!Array.isArray(cardIds) || cardIds.length > 14 || !cardIds.every((c) => typeof c === "string")) return null;
  if (comboId !== void 0 && typeof comboId !== "string") return null;
  if (layoutKey2 !== void 0 && typeof layoutKey2 !== "string") return null;
  return { kind, cardIds, comboId, layoutKey: kind === "buang" ? void 0 : layoutKey2 };
}
function readAction(v) {
  if (!isObject(v)) return null;
  if (v.type === "start" || v.type === "leave") return { type: v.type };
  if (v.type === "profile") return { type: "profile", profile: readProfile(v.profile) };
  const move = v.type === "move" ? readMove(v.move) : null;
  return move && { type: "move", move };
}
function send(res, status, body) {
  res.writeHead(status, { "content-type": "application/json; charset=utf-8", "cache-control": "no-store" });
  res.end(JSON.stringify(body));
}
async function readBody(req) {
  let text = "";
  for await (const chunk of req) {
    text += chunk;
    if (text.length > MAX_BODY) return null;
  }
  try {
    const parsed = JSON.parse(text);
    return isObject(parsed) ? parsed : null;
  } catch {
    return null;
  }
}
var newToken = () => randomBytes(24).toString("base64url");
function newCode() {
  for (; ; ) {
    const code = Array.from({ length: CODE_LENGTH }, () => CODE_ALPHABET[randomInt(CODE_ALPHABET.length)]).join("");
    if (!rooms.has(code)) return code;
  }
}
async function api(path, req, res) {
  const body = await readBody(req);
  if (!body) return send(res, 400, { error: "Permintaan tidak valid." });
  if (path === "/api/create") {
    const options = readOptions(body.options);
    if (!options) return send(res, 400, { error: "Pengaturan meja tidak valid." });
    if (rooms.size >= MAX_ROOMS) return send(res, 503, { error: "Server penuh, coba lagi nanti." });
    const room2 = new Room(newCode(), options);
    const token2 = newToken();
    room2.join(token2, readProfile(body.profile));
    rooms.set(room2.code, room2);
    return send(res, 200, { code: room2.code, token: token2 });
  }
  const room = rooms.get(typeof body.code === "string" ? cleanCode(body.code) : "");
  if (!room) return send(res, 404, { error: "Meja tidak ditemukan. Periksa kodenya, atau buat meja baru." });
  if (path === "/api/join") {
    const token2 = newToken();
    const reply = room.join(token2, readProfile(body.profile));
    return reply.ok ? send(res, 200, { code: room.code, token: token2 }) : send(res, 409, { error: reply.error });
  }
  const token = typeof body.token === "string" ? body.token : "";
  if (!room.has(token)) return send(res, 403, { error: "Kamu sudah tidak ada di meja ini." });
  if (path === "/api/act") {
    const action = readAction(body.action);
    if (!action) return send(res, 400, { error: "Aksi tidak valid." });
    const reply = room.act(token, action);
    if (room.closed) rooms.delete(room.code);
    return reply.ok ? send(res, 200, { ok: true }) : send(res, 409, { error: reply.error });
  }
  if (path === "/api/ping") return send(res, 200, { ok: true });
  if (path === "/api/stream") {
    res.writeHead(200, { "content-type": "text/event-stream; charset=utf-8", "cache-control": "no-cache, no-transform", "x-accel-buffering": "no" });
    const stop = room.listen(token, (view) => res.write(`data: ${JSON.stringify(view)}

`));
    const beat = setInterval(() => res.write(": hidup\n\n"), 15e3);
    res.on("close", () => {
      clearInterval(beat);
      stop?.();
    });
    return;
  }
  send(res, 404, { error: "Tidak ada." });
}
var server = createServer((req, res) => {
  const path = (req.url ?? "/").split("?")[0];
  if (req.method === "POST" && path.startsWith("/api/")) {
    api(path, req, res).catch((error) => {
      console.error(error);
      if (!res.headersSent) send(res, 500, { error: "Terjadi kesalahan di server." });
      else res.end();
    });
  } else if ((req.method === "GET" || req.method === "HEAD") && (path === "/" || path === "/index.html")) {
    res.writeHead(200, {
      "content-type": "text/html; charset=utf-8",
      "cache-control": "no-cache",
      "x-content-type-options": "nosniff",
      "referrer-policy": "same-origin"
    });
    res.end(req.method === "HEAD" ? void 0 : page);
  } else if (assets.has(path)) {
    res.writeHead(200, { "content-type": MIME[path.split(".").at(-1)] ?? "application/octet-stream", "cache-control": "public, max-age=31536000, immutable" });
    res.end(assets.get(path));
  } else if (path === "/health") {
    res.writeHead(200).end("ok");
  } else {
    res.writeHead(404).end("Tidak ada.");
  }
});
setInterval(() => {
  const now = Date.now();
  for (const [code, room] of rooms) {
    room.sweep(now);
    if (now - room.lastActive > ROOM_IDLE) room.close();
    if (room.closed) rooms.delete(code);
  }
}, 2e3).unref();
server.listen(PORT, "0.0.0.0", () => console.log(`Song Card Game online di port ${PORT}`));
