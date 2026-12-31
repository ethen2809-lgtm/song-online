// server/index.ts
import { randomBytes, randomInt } from "node:crypto";
import { existsSync, readdirSync as readdirSync2, readFileSync as readFileSync2 } from "node:fs";

// server/store.ts
import { mkdirSync, readdirSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";

// src/engine/rules.ts
var STANDARD_CARDS = 104;
var MAX_JOKERS = 5;
var MIN_JOKERS_SONG_TANGAN = 2;
var HAND_SIZE = { 4: 22, 5: 20 };
var DEFAULT_RULES = {
  jokerCount: 5,
  minComboSize: 3,
  maxNewCombo: 5,
  maxSambung: 2,
  minNaturalCards: 1,
  firstPlayer: "random"
};

// src/engine/deck.ts
var SUITS = ["S", "H", "C", "D"];
var RANKS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13];
function createDeck(jokerCount = MAX_JOKERS) {
  const cards = [];
  for (const deck of [1, 2]) {
    for (const suit of SUITS) {
      for (const rank of RANKS) {
        cards.push({ id: `D${deck}-${suit}-${rank}`, deck, joker: false, suit, rank });
      }
    }
    for (let i = 1; i <= (deck === 1 ? Math.floor : Math.ceil)(jokerCount / 2); i++) {
      cards.push({ id: `D${deck}-JOKER-${i}`, deck, joker: true });
    }
  }
  assertFullDeck(cards, jokerCount);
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
function dealCards(deck, playerCount, jokerCount = MAX_JOKERS) {
  assertFullDeck(deck, jokerCount);
  const dealt = HAND_SIZE[playerCount] * playerCount;
  const hands = Array.from({ length: playerCount }, () => []);
  for (let i = 0; i < dealt; i++) hands[i % playerCount].push(deck[i]);
  return { hands, reserve: deck.slice(dealt) };
}
function assertFullDeck(cards, jokerCount = MAX_JOKERS) {
  const total = STANDARD_CARDS + jokerCount;
  const ids = new Set(cards.map((c) => c.id));
  const jokers = cards.filter((c) => c.joker).length;
  if (cards.length !== total || ids.size !== total || jokers !== jokerCount) {
    throw new Error(`Deck tidak valid: ${cards.length} kartu, ${ids.size} ID unik, ${jokers} Joker.`);
  }
}

// src/engine/badges.ts
function earnedBadges(matches, id, songs) {
  const mine = matches.filter((m) => m.result !== "keluar").map((m) => ({ match: m, row: m.rows.find((r) => r.id === id) })).filter((x) => x.row !== void 0);
  const streak = (test) => mine.length >= 3 && mine.slice(0, 3).every(test);
  const [last] = mine;
  if (!last) return [];
  const out = [];
  if (streak((x) => x.row.korslet)) out.push("korslet3");
  if (streak((x) => x.match.winnerId === id)) out.push("menang3");
  if (streak((x) => x.match.winnerId !== null && x.row.place === 2 && !x.row.korslet)) out.push("nyaris3");
  if (songs >= 5) out.push("song5");
  if (last.match.winnerId === id && last.match.result === "songTangan") out.push("songTangan");
  if (last.row.delta >= 1e5) out.push("panen");
  if (last.row.delta <= -5e4) out.push("jebol");
  if (last.row.items.some((i) => i.text === "Dapat tabungan" && i.amount >= 5e4)) out.push("tabungan");
  return out;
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
var isKorslet = (player) => player.status === "dead" && !player.hasOpened;
function checkWinner(state, now = Date.now()) {
  if (state.status !== "playing") return state;
  const winner = state.players.find((p) => p.status === "playing" && p.hand.length === 0);
  return winner ? finish(state, [winner], "Song! Seluruh kartu habis", now, "song") : state;
}
function finish(state, winners, text, now, winKind) {
  const ids = winners.map((w) => w.id);
  let next = {
    ...state,
    status: "finished",
    winnerIds: ids,
    winKind,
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
  return finish(state, [winner], `Menang: ${tie ? `poin sama (${least}), tetapi mati belakangan` : `poin sisa kartu terkecil (${least})`}`, now, "poin");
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

// src/engine/bank.ts
var RB = 1e3;
var rb = (...n) => n.map((x) => x * RB);
var BETS = {
  standar: { name: "Standar", loss: { 4: rb(5, 10, 15), 5: rb(5, 10, 15, 20) }, song: 25 * RB },
  tinggi: { name: "Tinggi", loss: { 4: rb(10, 20, 30), 5: rb(5, 10, 20, 30) }, song: 25 * RB },
  santai: { name: "Santai", loss: { 4: rb(1, 2, 3), 5: rb(1, 2, 3, 4) }, song: 5 * RB },
  rata: { name: "Rata", loss: { 4: rb(10, 10, 10), 5: rb(10, 10, 10, 10) }, song: 25 * RB },
  sultan: { name: "Sultan", loss: { 4: rb(20, 40, 60), 5: rb(20, 40, 60, 80) }, song: 100 * RB }
};
var SPADE_FEES = [0, 5 * RB, 10 * RB];
var doubleSpade = (fee) => fee ? fee * 2 + 5 * RB : 0;
var JOKER_FEE = 5 * RB;
var SAVINGS_FEE = 5 * RB;
var DEFAULT_STAKES = { betId: "standar", spadeFee: 5 * RB, savings: false };
var START_OPTIONS = rb(100, 200, 500, 1e3);
var START_MIN = 10 * RB;
var START_MAX = 1e5 * RB;
var SAVINGS = "tabungan";
var MAX_MATCHES = 50;
var ALL_IDS = ["player", "ai1", "ai2", "ai3", "ai4"];
function createBank(start, ids = ALL_IDS) {
  return { start, chips: Object.fromEntries(ids.map((id) => [id, start])), record: {}, savings: 0, matches: [], matchCount: 0, nextStarterId: null };
}
function refill(bank, ids) {
  const chips = { ...bank.chips };
  for (const id of ids) if ((chips[id] ?? 0) <= 0) chips[id] = bank.start;
  return { ...bank, chips };
}
function standings(game) {
  const rank = (p) => game.winnerIds.includes(p.id) ? 0 : p.hasOpened ? 1 : 2;
  return [...game.players].sort(
    (a, b) => rank(a) - rank(b) || handPoints(a.hand) - handPoints(b.hand) || (b.deathOrder ?? 0) - (a.deathOrder ?? 0)
  );
}
function ledger(game, savingsBefore) {
  const { stakes } = game;
  const out = [];
  const othersPay = (kind, to, amount) => {
    for (const p of game.players) if (p.id !== to && amount) out.push({ kind, from: p.id, to, amount });
  };
  for (const h of game.history) {
    if (h.kind === "sambung") continue;
    const spades = h.slots.filter((s) => !s.card.joker && s.card.suit === "S" && s.card.rank === 1).length;
    if (h.playerId && spades) othersPay("as", h.playerId, spades === 2 ? doubleSpade(stakes.spadeFee) : stakes.spadeFee);
  }
  let savings = savingsBefore;
  if (stakes.savings) {
    for (const p of game.players) {
      if (p.deathOrder === void 0) continue;
      out.push({ kind: "nabung", from: p.id, to: SAVINGS, amount: SAVINGS_FEE });
      savings += SAVINGS_FEE;
    }
  }
  const winner = game.winnerIds[0];
  if (game.status !== "finished" || !winner) return out;
  const bet = BETS[stakes.betId];
  if (game.winKind === "poin") {
    standings(game).slice(1).forEach((p, i) => out.push({ kind: "kalah", from: p.id, to: winner, amount: bet.loss[game.playerCount][i], place: i + 2 }));
    return out;
  }
  othersPay("song", winner, bet.song);
  if (game.winKind === "song") {
    const last = game.history.findLast((h) => h.playerId === winner && (h.slots.length > 0 || h.discarded));
    const jokers = (last?.slots.filter((s) => s.card.joker).length ?? 0) + (last?.discarded?.length ?? 0);
    othersPay("jokerSong", winner, jokers * JOKER_FEE);
  }
  for (const p of game.players) {
    const held = p.hand.filter((c) => c.joker).length;
    if (p.id !== winner && held) out.push({ kind: "jokerTangan", from: p.id, to: winner, amount: held * JOKER_FEE });
  }
  if (savings) out.push({ kind: "tabungan", from: SAVINGS, to: winner, amount: savings });
  return out;
}
var deltaOf = (entries, id) => entries.reduce((sum, e) => sum + (e.to === id ? e.amount : 0) - (e.from === id ? e.amount : 0), 0);
function itemsFor(entries, id, nameOf) {
  const paid = {
    as: (e) => `As sekop ${nameOf(e.to)}`,
    nabung: () => "Masuk tabungan",
    tabungan: () => "Tabungan",
    kalah: (e) => `Kalah urutan ${e.place}`,
    song: (e) => `${nameOf(e.to)} song`,
    jokerSong: () => "Lawan song pakai Joker",
    jokerTangan: () => "Joker masih di tangan"
  };
  const received = {
    as: "Bonus As sekop",
    nabung: "",
    tabungan: "Dapat tabungan",
    kalah: "Bayaran bet",
    song: "Bayaran song",
    jokerSong: "Song pakai Joker",
    jokerTangan: "Joker di tangan lawan"
  };
  const sums = /* @__PURE__ */ new Map();
  for (const e of entries) {
    if (e.from !== id && e.to !== id) continue;
    const text = e.to === id ? received[e.kind] : paid[e.kind](e);
    sums.set(text, (sums.get(text) ?? 0) + (e.to === id ? e.amount : -e.amount));
  }
  return [...sums].map(([text, amount]) => ({ text, amount }));
}
function close(bank, game, entries, result, now) {
  const nameOf = (id) => game.players.find((p) => p.id === id)?.name ?? "";
  const winnerId = game.winnerIds[0] ?? null;
  const chips = { ...bank.chips };
  const record = { ...bank.record };
  const rows = standings(game).map((p, i) => {
    const delta = deltaOf(entries, p.id);
    chips[p.id] = (chips[p.id] ?? 0) + delta;
    const old = record[p.id] ?? { win: 0, loss: 0 };
    if (result !== "keluar") {
      const won = p.id === winnerId;
      record[p.id] = {
        win: old.win + (won ? 1 : 0),
        loss: old.loss + (winnerId && !won ? 1 : 0),
        song: (old.song ?? 0) + (won && result !== "poin" ? 1 : 0),
        korslet: (old.korslet ?? 0) + (isKorslet(p) ? 1 : 0)
      };
    }
    return { id: p.id, name: p.name, place: i + 1, points: handPoints(p.hand), korslet: isKorslet(p), delta, items: itemsFor(entries, p.id, nameOf) };
  });
  const savings = bank.savings + deltaOf(entries, SAVINGS);
  const match = { no: bank.matchCount + 1, gameId: game.startedAt, at: now, result, winnerId, rows, savings };
  const matches = [match, ...bank.matches].slice(0, MAX_MATCHES);
  const badges = { ...bank.badges };
  match.badges = [];
  for (const { id } of rows) {
    const own = matches.filter((m) => m.no > (bank.since?.[id] ?? 0));
    const fresh = earnedBadges(own, id, record[id]?.song ?? 0).filter((b) => !badges[id]?.includes(b));
    if (!fresh.length) continue;
    badges[id] = [...badges[id] ?? [], ...fresh];
    match.badges.push(...fresh.map((badge) => ({ id, badge })));
  }
  const at = game.players.findIndex((p) => p.id === winnerId);
  return {
    ...bank,
    chips,
    record,
    savings,
    badges,
    matches,
    matchCount: match.no,
    nextStarterId: at < 0 ? bank.nextStarterId : game.players[(at + 1) % game.players.length].id
  };
}
function settle(bank, game, now = Date.now()) {
  if (game.status !== "finished") return bank;
  return close(bank, game, ledger(game, bank.savings), game.winKind ?? "draw", now);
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
  const count = { S: 0, H: 0, C: 0, D: 0 };
  for (const s of existing) count[s.asSuit]++;
  const ordered = [...cards].sort((a, b) => Number(a.joker) - Number(b.joker));
  return ordered.map((card, i) => {
    const suit = card.joker ? SUITS.reduce((best, s) => count[s] < count[best] ? s : best) : card.suit;
    count[suit]++;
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
var validateBuang = (cards, hand) => cards.length > 0 && cards.every((c) => c.joker) && (cards.length === 1 || hand.every((c) => c.joker)) ? { ok: true, slots: [] } : fail("Joker dibuang satu per giliran, kecuali kartumu tinggal Joker semua.");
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
    return validateBuang(cards, player.hand);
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

// src/engine/gameEngine.ts
var HUMAN_ID = "player";
function createGame(playerCount, rules = {}, random = Math.random, now = Date.now(), extra = {}) {
  const config = { ...DEFAULT_RULES, ...rules };
  const { hands, reserve } = dealCards(shuffleDeck(createDeck(config.jokerCount), random), playerCount, config.jokerCount);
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
    stakes: extra.stakes ?? DEFAULT_STAKES,
    startedAt: now
  };
  const text = `${hands[0].length} kartu per pemain, ${reserve.length} kartu cadangan. ${players[currentIndex].name} mulai.`;
  return checkSongTangan(addHistory(state, { at: now, kind: "start", playerId: null, slots: [], text }), now);
}
function songTangan(hand, jokerCount) {
  if (jokerCount >= MIN_JOKERS_SONG_TANGAN && hand.filter((c) => c.joker).length === jokerCount) return `memegang semua ${jokerCount} Joker`;
  const rank = RANKS.find((r) => hand.filter((c) => !c.joker && c.rank === r).length === 8);
  return rank ? `memegang 8 kartu ${{ 1: "As", 11: "J", 12: "Q", 13: "K" }[rank] ?? rank}` : null;
}
function checkSongTangan(state, now = Date.now()) {
  const n = state.players.length;
  for (let step = 0; step < n; step++) {
    const player = state.players[(state.currentIndex + step) % n];
    const reason = songTangan(player.hand, state.rules.jokerCount);
    if (reason) return finish(state, [player], `Song tangan: ${reason}`, now, "songTangan");
  }
  return state;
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
    next2 = addHistory(next2, { at: now, kind: "buang", playerId, slots: [], discarded, text: discarded.length > 1 ? `Membuang ${discarded.length} Joker` : "Membuang Joker" });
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
  if (jokers.length) {
    const thrown = natural.length ? jokers.slice(0, 1) : jokers;
    moves.push({ kind: "buang", slots: [], cardIds: thrown.map((c) => c.id), layoutKey: "buang" });
  }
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
var jokersIn = (m) => m.kind === "buang" ? m.cardIds.length : m.slots.filter((s) => s.card.joker).length;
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
var ROOM_KEEP = 7 * 24 * 36e5;
var EMOTE_GAP = 1200;
var fail2 = (error) => ({ ok: false, error });
var Room = class _Room {
  constructor(code, options) {
    this.code = code;
    this.options = options;
    this.bank = createBank(options.start, Array.from({ length: options.playerCount }, (_, i) => `s${i}`));
    this.seats = Array.from({ length: options.playerCount }, (_, i) => ({
      id: `s${i}`,
      name: "",
      avatar: i,
      token: null,
      kind: "empty",
      listeners: /* @__PURE__ */ new Set(),
      awaySince: 0,
      voices: {}
    }));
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
  /** Dipanggil setiap ada perubahan yang perlu disimpan. */
  onChange = () => {
  };
  save() {
    const { code, options, hostId, game, bank, lastActive } = this;
    return { code, options, hostId, game, bank, lastActive, seats: this.seats.map(({ listeners: _live, voices: _voices, ...seat }) => seat) };
  }
  static restore(saved) {
    const room = new _Room(saved.code, saved.options);
    const now = Date.now();
    room.hostId = saved.hostId;
    room.game = saved.game;
    room.bank = saved.bank;
    room.lastActive = saved.lastActive;
    room.seats = saved.seats.map((seat) => ({ ...seat, listeners: /* @__PURE__ */ new Set(), awaySince: now, voices: {} }));
    return room;
  }
  get idle() {
    return !this.seats.some((s) => s.listeners.size);
  }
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
    const { [seat.id]: _badges, ...badges } = this.bank.badges ?? {};
    const since = { ...this.bank.since, [seat.id]: this.bank.matchCount };
    this.bank = { ...this.bank, record, badges, since, chips: { ...this.bank.chips, [seat.id]: this.bank.start } };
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
      case "emote":
        return this.emote(seat, action.index);
      case "leave":
        this.leave(seat);
        break;
    }
    this.changed();
    return { ok: true };
  }
  /** Besar semua rekaman di meja ini, dalam karakter. */
  get voiceSize() {
    return this.seats.reduce((sum, s) => sum + Object.values(s.voices).reduce((n, v) => n + v.clip.length, 0), 0);
  }
  setVoice(token, kind, clip) {
    const seat = this.seatOf(token);
    if (!seat) return;
    if (clip) seat.voices[kind] = { id: `${seat.id}-${kind}-${Date.now().toString(36)}`, clip };
    else delete seat.voices[kind];
    this.changed();
  }
  voice(id) {
    for (const seat of this.seats) for (const v of Object.values(seat.voices)) if (v.id === id) return v.clip;
    return null;
  }
  emote(seat, index) {
    const now = Date.now();
    if (now - (seat.lastEmote ?? 0) < EMOTE_GAP) return fail2("Pelan-pelan, tunggu sebentar.");
    seat.lastEmote = now;
    for (const viewer of this.seats) for (const send2 of viewer.listeners) send2({ emote: { from: this.idFor(viewer, seat.id), index } });
    return { ok: true };
  }
  /** ID kursi dari sudut pandang seorang pemain. */
  idFor(viewer, real) {
    const n = this.seats.length;
    const step = (this.seats.findIndex((s) => s.id === real) - this.seats.indexOf(viewer) + n) % n;
    return step ? `ai${step}` : "player";
  }
  start() {
    for (const seat of this.seats) if (seat.kind === "empty") this.toAI(seat);
    this.bank = refill(this.bank, this.seats.map((s) => s.id));
    const { playerCount, jokerCount, stakes } = this.options;
    this.game = createGame(playerCount, { jokerCount }, Math.random, Date.now(), {
      seats: this.seats.map((s) => ({ id: s.id, name: s.name, isHuman: s.kind === "human" })),
      starterId: this.bank.nextStarterId,
      stakes
    });
    this.bank = settle(this.bank, this.game);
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
    seat.voices = {};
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
    this.onChange();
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
    if (this.idle && now - this.lastActive > LOBBY_AWAY) for (const seat of this.seats) seat.voices = {};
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
    this.onChange();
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
    const id = (real) => this.idFor(viewer, real);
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
        isHost: s.id === this.hostId,
        voices: Object.fromEntries(Object.entries(s.voices).map(([kind, v]) => [kind, v.id]))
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
        badges: keys(this.bank.badges ?? {}),
        since: void 0,
        nextStarterId: this.bank.nextStarterId && id(this.bank.nextStarterId),
        matches: this.bank.matches.map((m) => ({ ...m, winnerId: m.winnerId && id(m.winnerId), badges: m.badges?.map((b) => ({ ...b, id: id(b.id) })), rows: m.rows.map((r) => ({ ...r, id: id(r.id) })) }))
      },
      remainingMs: activeHuman && due !== null && this.options.turnLimit ? Math.max(0, due - Date.now()) : null
    };
  }
};
var hide = (count, owner) => Array.from({ length: count }, (_, i) => ({ id: `tertutup-${owner}-${i}`, deck: 1, joker: true }));

// server/store.ts
var SAVE_DELAY = 1e3;
var Store = class {
  dir = null;
  dirty = /* @__PURE__ */ new Map();
  timer = null;
  constructor(base) {
    if (!base) return;
    try {
      this.dir = join(base, "meja");
      mkdirSync(this.dir, { recursive: true });
    } catch (error) {
      console.error("Folder data tidak bisa dipakai, meja tidak disimpan:", error);
      this.dir = null;
    }
  }
  load() {
    const rooms2 = /* @__PURE__ */ new Map();
    if (!this.dir) return rooms2;
    for (const file of readdirSync(this.dir).filter((f) => f.endsWith(".json"))) {
      const path = join(this.dir, file);
      try {
        const saved = JSON.parse(readFileSync(path, "utf8"));
        if (Date.now() - saved.lastActive > ROOM_KEEP) {
          rmSync(path);
          continue;
        }
        const room = Room.restore(saved);
        rooms2.set(room.code, room);
        this.watch(room);
      } catch (error) {
        console.error(`Simpanan ${file} rusak, dilewati:`, error);
      }
    }
    console.log(`${rooms2.size} meja dipulihkan dari simpanan`);
    return rooms2;
  }
  watch(room) {
    if (!this.dir) return;
    room.onChange = () => {
      this.dirty.set(room.code, room);
      this.timer ??= setTimeout(() => this.flush(), SAVE_DELAY);
    };
    room.onChange();
  }
  /** Ditulis ke berkas sementara dulu, supaya simpanan tidak pernah setengah jadi. */
  flush() {
    if (this.timer) clearTimeout(this.timer);
    this.timer = null;
    if (!this.dir) return;
    for (const [code, room] of this.dirty) {
      const path = join(this.dir, `${code}.json`);
      try {
        if (room.closed) rmSync(path, { force: true });
        else {
          writeFileSync(`${path}.tmp`, JSON.stringify(room.save()));
          renameSync(`${path}.tmp`, path);
        }
      } catch (error) {
        console.error(`Gagal menyimpan meja ${code}:`, error);
      }
    }
    this.dirty.clear();
  }
};

// server/index.ts
import { createServer } from "node:http";
import { fileURLToPath } from "node:url";

// src/online/protocol.ts
var EMOTES = ["\u{1F602}", "\u{1F62D}", "\u{1F525}", "\u{1F44F}", "\u{1F631}", "\u{1F64F}", "Cepetan!", "Hoki kali!", "Wah, korslet!", "Mantap!", "Sabar, mikir", "Lagi dong!"];
var CODE_ALPHABET = "ABCDEFGHJKMNPQRSTUVWXYZ23456789";
var CODE_LENGTH = 5;
var cleanCode = (text) => [...text.toUpperCase()].filter((c) => CODE_ALPHABET.includes(c)).join("").slice(0, CODE_LENGTH);

// src/utils/voice.ts
var VOICE_KINDS = [
  { kind: "seri", text: "Seri" },
  { kind: "pok", text: "Pok" },
  { kind: "song", text: "Song" },
  { kind: "mati", text: "Mati" }
];

// server/index.ts
var PORT = Number(process.env.PORT) || 3e3;
var MAX_ROOMS = 300;
var MAX_BODY = 4096;
var MAX_CLIP = 9e4;
var MAX_ALL_CLIPS = 6e7;
var store = new Store(process.env.DATA_DIR ?? process.env.RAILWAY_VOLUME_MOUNT_PATH);
var rooms = store.load();
var page = readFileSync2(fileURLToPath(new URL("./index.html", import.meta.url)), "utf8").replace(
  "<head>",
  [
    '<head><meta name="song-online" content="1">',
    '<link rel="manifest" href="/assets/manifest-v1.webmanifest">',
    '<link rel="icon" type="image/png" href="/assets/ikon-v1-192.png">',
    '<link rel="apple-touch-icon" href="/assets/ikon-v1-180.png">',
    '<meta name="mobile-web-app-capable" content="yes"><meta name="apple-mobile-web-app-capable" content="yes">',
    '<meta name="apple-mobile-web-app-title" content="Song"><meta name="theme-color" content="#062c22">'
  ].join("")
);
var assetDir = fileURLToPath(new URL("./assets/", import.meta.url));
var assets = new Map(existsSync(assetDir) ? readdirSync2(assetDir).map((f) => [`/assets/${f}`, readFileSync2(assetDir + f)]) : []);
var MIME = { js: "text/javascript", css: "text/css", svg: "image/svg+xml", woff2: "font/woff2", png: "image/png", webmanifest: "application/manifest+json" };
var isObject = (v) => typeof v === "object" && v !== null && !Array.isArray(v);
function readProfile(v) {
  const o = isObject(v) ? v : {};
  const name = typeof o.name === "string" ? o.name.replace(/[\p{C}]/gu, "").trim().slice(0, 12) : "";
  return { name, avatar: Number.isInteger(o.avatar) && o.avatar >= 0 && o.avatar < 8 ? o.avatar : 0 };
}
function readStakes(v) {
  if (!isObject(v)) return null;
  const { betId, spadeFee, savings } = v;
  if (typeof betId !== "string" || !Object.hasOwn(BETS, betId)) return null;
  if (!SPADE_FEES.some((f) => f === spadeFee) || typeof savings !== "boolean") return null;
  return { betId, spadeFee, savings };
}
function readOptions(v) {
  if (!isObject(v)) return null;
  const { playerCount, start, jokerCount, difficulty, turnLimit } = v;
  const stakes = readStakes(v.stakes);
  if (playerCount !== 4 && playerCount !== 5) return null;
  if (!Number.isInteger(start) || start < START_MIN || start > START_MAX) return null;
  if (!Number.isInteger(jokerCount) || jokerCount < 0 || jokerCount > MAX_JOKERS || !stakes) return null;
  if (difficulty !== "easy" && difficulty !== "medium" && difficulty !== "hard") return null;
  if (turnLimit !== 15 && turnLimit !== 30 && turnLimit !== 60) return null;
  return { playerCount, start, jokerCount, stakes, difficulty, turnLimit };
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
  if (v.type === "emote") return Number.isInteger(v.index) && EMOTES[v.index] ? { type: "emote", index: v.index } : null;
  const move = v.type === "move" ? readMove(v.move) : null;
  return move && { type: "move", move };
}
function send(res, status, body) {
  res.writeHead(status, { "content-type": "application/json; charset=utf-8", "cache-control": "no-store" });
  res.end(JSON.stringify(body));
}
async function readBody(req, limit) {
  let text = "";
  for await (const chunk of req) {
    text += chunk;
    if (text.length > limit) return null;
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
function dropOldestIdle() {
  const idle = [...rooms.values()].filter((r) => r.idle).sort((a, b) => a.lastActive - b.lastActive)[0];
  if (!idle) return;
  idle.close();
  rooms.delete(idle.code);
}
async function api(path, req, res) {
  const body = await readBody(req, path === "/api/voice" ? MAX_CLIP + MAX_BODY : MAX_BODY);
  if (!body) return send(res, 400, { error: "Permintaan tidak valid." });
  if (path === "/api/create") {
    const options = readOptions(body.options);
    if (!options) return send(res, 400, { error: "Pengaturan meja tidak valid." });
    if (rooms.size >= MAX_ROOMS) dropOldestIdle();
    if (rooms.size >= MAX_ROOMS) return send(res, 503, { error: "Server penuh, coba lagi nanti." });
    const room2 = new Room(newCode(), options);
    const token2 = newToken();
    room2.join(token2, readProfile(body.profile));
    rooms.set(room2.code, room2);
    store.watch(room2);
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
  if (path === "/api/voice") {
    const kind = VOICE_KINDS.find((v) => v.kind === body.kind)?.kind;
    const { clip } = body;
    const valid = clip === null || typeof clip === "string" && clip.length <= MAX_CLIP && /^UklGR[A-Za-z0-9+/]+=*$/.test(clip);
    if (!kind || !valid) return send(res, 400, { error: "Rekaman tidak valid." });
    if (clip && [...rooms.values()].reduce((n, r) => n + r.voiceSize, 0) > MAX_ALL_CLIPS) return send(res, 503, { error: "Server penuh." });
    room.setVoice(token, kind, clip);
    return send(res, 200, { ok: true });
  }
  if (path === "/api/voice-get") {
    const clip = typeof body.id === "string" ? room.voice(body.id) : null;
    return clip ? send(res, 200, { clip }) : send(res, 404, { error: "Rekaman tidak ada." });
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
    if (now - room.lastActive > ROOM_KEEP) room.close();
    if (room.closed) rooms.delete(code);
  }
}, 2e3).unref();
for (const signal of ["SIGTERM", "SIGINT"]) {
  process.on(signal, () => {
    store.flush();
    process.exit(0);
  });
}
server.listen(PORT, "0.0.0.0", () => console.log(`Song Card Game online di port ${PORT}`));
