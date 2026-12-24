// spend.h: the relation of Assumption P. It joins the value and signature statements of the tower design's specification (its Section 10)
// for a bundle of one group with three positions, two lookups and two seats. Labels in brackets are those of the specification.
#pragma once
#include "circuit.h"

enum : u8 { H_KEY = T_LEDGER, H_BLIND, H_OUTPUT, H_SPEND /* differs from H_OUTPUT in bit 0 */, H_AK, H_NK, H_PK, H_OWN, H_CM, H_MK, H_NF, H_PAD, H_FEE, H_RK, H_ACTS, H_LINK,
  H_CELL, H_RHO, H_STATE, H_NODE, H_GAP, H_HIST, H_POLICY, H_MEMBER, H_KEYLEAF, H_HV, H_TXID, H_LANE, H_MINT, H_DERIVE, H_RANGE, H_PAYEE };
constexpr int POSITIONS = 3, READS = 2, SEATS = 2, SPEND_CALLS = 304;
constexpr int LEAF_BITS = 16, HEIGHT_BITS = 32, EPOCH_LG = 12, NOTE_STEPS = LEAF_BITS + HEIGHT_BITS;      // dI, dH, lgE
constexpr int EPOCH_BITS = HEIGHT_BITS - EPOCH_LG, GAP_BITS = 30, READ_STEPS = GAP_BITS + EPOCH_BITS, KEY_STEPS = 3, VALUE_BITS = 51;
constexpr u64 MAX_VALUE = (1ULL << VALUE_BITS) - 1;

// ---------------------------------------------------------------- the ledger's hash: words of 64 bytes, two to a call, and a number of 40 bits beside the tag
inline Word hash_whole(int tag, std::initializer_list<Word> words, u64 number = 0) {
  State s = {}; size_t i = 0, n = words.size();
  for (const Word& w : words) { for (int k = 0; k < 8; k++) s.lane[8 * (i & 1) + k] ^= ((const u64*)w.data())[k]; i++; if (!(i & 1) && i < n) kp(s.lane); }
  s.lane[16] ^= pad_lane(tag) ^ number << 8; kp(s.lane); Word o; memcpy(o.data(), s.lane, 64); return o;
}
inline Word H(int tag, std::initializer_list<Word> words, u64 number = 0) { Word o = hash_whole(tag, words, number); o[62] = o[63] = 0; return o; }
inline u64 low(u64 x, int bits) { return x & ((1ULL << bits) - 1); }
inline Word limbs(u64 a, u64 b = 0) { Word o{}; memcpy(o.data(), &a, 8); memcpy(o.data() + 8, &b, 8); return o; }
inline bool less(const Word& a, const Word& b) { for (int i = 62; i--;) if (a[i] != b[i]) return a[i] < b[i]; return false; }      // on 62 bytes, little-endian
// The low 40 bits of a value are the number, and the others fill the last two bytes of the first word
inline Word commitment(Word kappa, const Word& psi, u64 v) { kappa[62] = v >> 40; kappa[63] = v >> 48; return H(H_CM, {kappa, psi}, v & 0xffffffffffULL); }
inline Word climb(int tag, Word x, int steps, u64 position, const Word* path) { for (int i = 0; i < steps; i++) x = position >> i & 1 ? H(tag, {path[i], x}) : H(tag, {x, path[i]}); return x; }
inline Word policy(int t, const Word& root, const Word& vr) { return H(H_POLICY, {root, H(H_HV, {vr})}, t | 1 << 8 | KEY_STEPS << 16); }
inline Word anchor_of(const Word& state, const Word& span) { Word a = hash_whole(T_ANCHOR, {state, span}); mark(a.data()); return a; }
inline Word state_of(const Word& rt, const Word& hist, u64 epoch) { return hash_whole(H_STATE, {rt, hist}, epoch); }

// ---------------------------------------------------------------- statement and witness
struct SpendStatement {
  int n = 0; u32 epoch = 0; int64_t vbal = 0; u64 fee = 0; bool has_u = false;
  Word u{}, descriptor{}, change{}, pair[POSITIONS][2] = {};
  enum { P_BITS, P_E, P_E_NEXT, P_STEP1, P_STEP2, P_READ0, P_READ_STEP, P_OUT, P_IN, P_FEE, P_U, P_A = P_U + 8, P_CHANGE = P_A + 8, P_PAIRS = P_CHANGE + 8, P_COUNT = P_PAIRS + 48 };
  // What validators test before they use a statement
  bool sane() const { u64 v = vbal < 0 ? -(u64)vbal : vbal; return n >= 1 && n <= POSITIONS && epoch < (1u << EPOCH_BITS) - 1 && v <= MAX_VALUE && fee <= MAX_VALUE; }
  void public_words(u64* p) const {
    u64 e = epoch, e1 = e ? e - 1 : 0, e2 = e1 ? e1 - 1 : 0, m = (1 << EPOCH_BITS) - 1;
    p[P_BITS] = ((1 << n) - 1) | has_u << 3; p[P_E] = e; p[P_E_NEXT] = e + 1; p[P_STEP1] = e ^ e1; p[P_STEP2] = e1 ^ e2;
    p[P_READ0] = (e - 1) & m; p[P_READ_STEP] = ((e - 1) ^ (e - 2)) & m; p[P_OUT] = vbal > 0 ? vbal : 0; p[P_IN] = vbal < 0 ? -(u64)vbal : 0; p[P_FEE] = fee;
    memcpy(p + P_U, u.data(), 64); memcpy(p + P_A, descriptor.data(), 64); memcpy(p + P_CHANGE, change.data(), 64); memcpy(p + P_PAIRS, pair, sizeof pair);
  }
};
struct SpendWitness {
  struct Position { bool spend = false, ground = false; u64 v = 0, index = 0; Word beta{}, nk{}, rcm{}, kappa{}, psi{}, s{}, theta{}, path[NOTE_STEPS] = {}; } pos[POSITIONS];
  // Read 0 is in epoch e - 1, and read 1 too unless deep is set, when it is in e - 2. serves: the positions whose nullifier it shows absent
  struct Read { bool live = false; u8 serves = 0; u64 index = 0; Word mk{}, lo{}, hi{}, path[READ_STEPS] = {}; } read[READS];
  bool deep = false, by_u = false;
  struct Seat { u64 index = 0; Word alpha{}, key{}, uw{}, path[KEY_STEPS] = {}; } seat[SEATS];
  bool two = false;                    // the threshold is 2
  Word root{}, vr{}, gamma{}, tau{}, g{}, kappa_change{}, rt{}, hist{}, span{};
  u64 w = 0, fee_cap = 0, left = 0 /* w - fee */, last_epoch = 0;
};

// The relation in plain terms. Returns the label of the first check that fails, or null; writes the ports
inline const char* spend_holds(const SpendStatement& x, const SpendWitness& w, u8 (*ports)[64]) {
  const char* bad = 0; auto need = [&](bool ok, const char* label) { if (!ok && !bad) bad = label; };
  Word avk = policy(1 + w.two, w.root, w.vr), rho = H(H_RHO, {w.tau, w.g}), ak[POSITIONS], alpha[POSITIONS], mk[POSITIONS];
  int grounds = w.by_u; int64_t net = 0;
  need(!w.by_u || (x.has_u && w.g == x.u), "clrU");
  for (int i = 0; i < POSITIONS; i++) { auto& p = w.pos[i]; bool on = i < x.n;
    ak[i] = H(H_AK, {avk, p.beta}); mk[i] = H(H_MK, {p.nk, ak[i], p.rcm, p.psi}); Word cm = commitment(p.kappa, p.psi, p.v);
    need(p.v <= MAX_VALUE, "rng"); need(on || !p.spend, "on");
    if (p.spend) { need(p.kappa == H(H_OWN, {p.rcm, H(H_PK, {ak[i], H(H_NK, {p.nk})})}), "own"); need(climb(H_NODE, cm, NOTE_STEPS, p.index, p.path) == w.rt, "path"); }
    else need(p.psi == H(H_PAD, {rho, p.s}), "pad");
    need(x.pair[i][0] == (!on ? Word{} : p.spend ? H(H_NF, {mk[i]}, x.epoch) : cm), "g0");
    need(x.pair[i][1] == (!on ? Word{} : p.spend ? H(H_NF, {mk[i]}, x.epoch + 1) : p.psi), "g1");
    alpha[i] = on ? H(p.spend ? H_SPEND : H_OUTPUT, {p.theta, cm}) : Word{};
    if (p.ground) grounds++, need(p.spend && w.g == cm, "clr");
    if (on) net += p.spend ? (int64_t)p.v : -(int64_t)p.v;
    bool a = w.read[0].serves >> i & 1, b = w.read[1].serves >> i & 1; int covered = a && b && w.deep ? 2 : a || (b && !w.deep);
    need(!p.spend || low(p.index >> (LEAF_BITS + EPOCH_LG), EPOCH_BITS) + covered >= x.epoch, "cover");
  }
  need(grounds & 1, "rho");
  for (int r = 0; r < READS; r++) { auto& q = w.read[r]; u64 f = (x.epoch - 1 - (r && w.deep)) & ((1 << EPOCH_BITS) - 1);
    for (int i = 0; i < POSITIONS; i++) if (q.serves >> i & 1) need(q.live && q.mk == mk[i], "gapMk");
    Word nf = H(H_NF, {q.mk}, f); need(less(q.lo, nf), "gapLo"); need(less(nf, q.hi), "gapHi"); need(low(q.index >> GAP_BITS, EPOCH_BITS) == f, "gapAt");
    need(!q.live || climb(H_HIST, H(H_GAP, {q.lo, q.hi}), READ_STEPS, q.index, q.path) == w.hist, "gapIn");
  }
  need(w.w <= MAX_VALUE && w.fee_cap <= MAX_VALUE && w.left <= MAX_VALUE, "wmax"); need(x.fee <= w.fee_cap, "fee"); need(w.fee_cap <= w.w, "capw");
  need(net - (int64_t)w.w == x.vbal, "balance"); need(w.last_epoch < 1 << 24 && x.epoch <= w.last_epoch, "x1");
  Word fee = H(H_FEE, {w.kappa_change, limbs(w.w, w.fee_cap)});
  Word a = H(H_CELL, {H(H_RK, {w.gamma, ak[0], ak[1], ak[2]}), H(H_LINK, {H(H_ACTS, {alpha[0], alpha[1], alpha[2], fee}), rho}, w.last_epoch)});
  need(a == x.descriptor, "cell"); need(w.left + x.fee == w.w && commitment(w.kappa_change, a, w.left) == x.change, "cmF");
  for (int k = 0; k < SEATS; k++) { auto& s = w.seat[k];
    if (!k || w.two) need(climb(H_MEMBER, H(H_KEYLEAF, {s.key, s.uw}), KEY_STEPS, s.index, s.path) == w.root, "58");
    memcpy(ports[1 + k], hash_whole(H_BLIND, {s.alpha, s.key}).data(), 64); }
  need(!w.two || low(w.seat[0].index, KEY_STEPS) < low(w.seat[1].index, KEY_STEPS), "59");
  memcpy(ports[0], anchor_of(state_of(w.rt, w.hist, x.epoch), w.span).data(), 64);
  return bad;
}

// ---------------------------------------------------------------- the same as calls, products and glue
struct SpendCircuit {
  typedef Builder B; typedef SpendStatement S;
  static Expr pub(int word, int n, int lo = 0) { return source(Term::PUBLIC, 0, 64 * word + lo, n); }
  // A commitment whose value and, if kappa is not given, first word are free. Returns the call and the value
  static std::pair<B::Call, Expr> commit(B& b, const Expr* kappa, Word& free_kappa, const B::Half& psi, u64& v) {
    Word k = free_kappa; k[62] = v >> 40; k[63] = v >> 48; u64 low = v;
    B::Call c = b.call({{}, 496 + VALUE_BITS - 40, 512, k.data()}, psi, B::pad(H_CM), false, 40, &low);
    if (b.given) { v = low | (u64)k[62] << 40 | (u64)k[63] << 48; k[62] = k[63] = 0; if (!kappa) free_kappa = k; }
    if (kappa) b.equal(c.value(0), *kappa);
    return {c, c.number(40) + c.block(496, VALUE_BITS - 40).shifted(40)};
  }
  static void describe(B& b, SpendWitness& w) {
    const Expr none{{}, 512};
    // the account and the anchor
    Expr two = b.free_bits(1, w.two);
    auto hv = b.hash(H_HV, B::free_word(w.vr), B::tied(none));
    auto pol = b.call(B::free_value(w.root), B::tied(hv.digest()), B::pad(H_POLICY, constant(1 | 1 << 8 | KEY_STEPS << 16, 24) + two.spread(2)));
    auto state = b.call(B::free_value(w.rt), B::free_value(w.hist), B::pad(H_STATE, pub(S::P_E, EPOCH_BITS)));
    auto anchor = b.hash(T_ANCHOR, B::tied(state.whole()), B::free_word(w.span));
    if (b.as) { memcpy(b.ports[0], b.out[anchor.c].lane, 64); mark(b.ports[0]); }
    b.equal(source(Term::PORT, 0, 0, 512), anchor.digest() + constant(1, 1).shifted(496));                                   // [anc], [xe]
    auto rho = b.hash(H_RHO, B::free_word(w.tau), B::free_value(w.g)); Expr g = rho.value(1);
    Expr by_u = b.free_bits(1, w.by_u), grounds = by_u;
    b.implies(by_u, pub(S::P_BITS, 1, 3)); b.equal_if(by_u, g, pub(S::P_U, 496));                                              // [hasU], [clrU]
    // the positions
    Expr ak[POSITIONS], alpha[POSITIONS], mk[POSITIONS], spend[POSITIONS], birth[POSITIONS], income = pub(S::P_IN, 64), outlay = pub(S::P_OUT, 64);
    for (int i = 0, first = b.site; i < POSITIONS; i++) { auto& p = w.pos[i]; b.site = first;
      Expr on = pub(S::P_BITS, 1, i), sp = spend[i] = b.free_bits(1, p.spend), ground = b.free_bits(1, p.ground);
      b.implies(sp, on); b.implies(ground, sp); grounds = grounds + ground;
      ak[i] = b.hash(H_AK, B::tied(pol.digest()), B::free_word(p.beta)).digest();
      auto nk = b.hash(H_NK, B::free_word(p.nk), B::tied(none));
      auto pk = b.hash(H_PK, B::tied(ak[i]), B::tied(nk.digest()));
      auto own = b.hash(H_OWN, B::free_word(p.rcm), B::tied(pk.digest()));
      auto [cmc, v] = commit(b, 0, p.kappa, B::free_value(p.psi), p.v); Expr cm = cmc.digest(), psi = cmc.value(1);      // [rng]
      b.equal_if(sp, cmc.value(0), own.digest());
      b.equal_if(negate(sp), psi, b.hash(H_PAD, B::tied(rho.digest()), B::free_word(p.s)).digest());
      mk[i] = b.hash4(H_MK, B::tied(nk.half(0)), B::tied(ak[i]), B::tied(own.half(0)), B::tied(psi)).second.digest();
      for (int d = 0; d < 2; d++) { Expr shown = d ? psi : cm;                                                              // [g0], [g1]
        auto nf = b.call(B::tied(mk[i]), B::tied(none), B::pad(H_NF, pub(d ? S::P_E_NEXT : S::P_E, EPOCH_BITS)));
        Expr plain = b.times(on, shown); b.equal(b.times(sp, nf.digest() + shown) + plain, pub(S::P_PAIRS + 16 * i + 8 * d, 496)); }
      alpha[i] = b.times(on, b.call(B::free_word(p.theta), B::tied(cm), B::pad(H_OUTPUT) + sp).digest());
      auto [top, where] = b.climb(H_NODE, cm, NOTE_STEPS, p.index, p.path);
      b.equal_if(sp, top, state.value(0)); birth[i] = where.slice(LEAF_BITS + EPOCH_LG, EPOCH_BITS);                        // [path]
      b.equal_if(ground, g, cm);                                                                                            // [clr]
      income = b.add(income, b.times(sp, v), 64).first; outlay = b.add(outlay, b.times(on + sp, v), 64).first;
    }
    b.equal(grounds, ones(1));                                                                                              // [rho]
    // the history
    Expr deep = b.free_bits(1, w.deep), serves[READS];
    for (int r = 0, first = b.site + 2; r < READS; r++) { auto& q = w.read[r]; b.site = first - 2;
      Expr flags = b.free_bits(POSITIONS, q.serves), live = b.free_bits(1, q.live), f = pub(S::P_READ0, EPOCH_BITS); serves[r] = flags;
      if (r) f = f + b.times(deep, pub(S::P_READ_STEP, EPOCH_BITS));
      b.site = first;
      auto nf = b.call(B::free_value(q.mk), B::tied(none), B::pad(H_NF, f));
      b.zero(b.times(negate(live), flags));
      for (int i = 0, at = b.site; i < POSITIONS; i++) b.site = at, b.equal_if(flags.bit(i), nf.value(0), mk[i]);                                     // [gapMk]
      auto gap = b.hash(H_GAP, B::free_value(q.lo), B::free_value(q.hi));
      b.equal(b.greater(nf.digest(), gap.value(0), 496), ones(1)); b.equal(b.greater(gap.value(1), nf.digest(), 496), ones(1));      // [gapLo], [gapHi]
      auto [top, where] = b.climb(H_HIST, gap.digest(), READ_STEPS, q.index, q.path);
      b.equal(where.slice(GAP_BITS, EPOCH_BITS), f); b.equal_if(live, top, state.value(1));                                 // [gapAt], [gapIn]
    }
    for (int i = 0, first = b.site; i < POSITIONS; i++) { b.site = first;                                                   // [cover]
      Expr a = serves[0].bit(i), far = b.times(deep, serves[1].bit(i)), near = serves[1].bit(i) + far;
      Expr one = a + near + b.times(a, near), both = b.times(a, far);
      Expr second = b.times(both, pub(S::P_STEP2, EPOCH_BITS)), earliest = pub(S::P_E, EPOCH_BITS) + b.times(one, pub(S::P_STEP1, EPOCH_BITS)) + second;
      b.zero(b.times(spend[i], b.greater(earliest, birth[i], EPOCH_BITS)));
    }
    // the fee note and the descriptor
    Word amounts = limbs(w.w, w.fee_cap);
    auto fee = b.hash(H_FEE, B::free_value(w.kappa_change), {{}, 128, 512, amounts.data()});
    if (b.given) memcpy(&w.w, amounts.data(), 8), memcpy(&w.fee_cap, amounts.data() + 8, 8);
    Expr total = fee.block(512, 64), cap = fee.block(576, 64);
    b.zero(total.slice(VALUE_BITS, 64 - VALUE_BITS) + cap.slice(VALUE_BITS, 64 - VALUE_BITS).shifted(16));                  // [wmax]
    b.zero(b.greater(pub(S::P_FEE, 64), cap, 64)); b.zero(b.greater(cap, total, 64));                                        // [fee], [capw]
    b.equal(income, b.add(outlay, total, 64).first);                                                                        // the balance
    auto rk = b.hash4(H_RK, B::free_word(w.gamma), B::tied(ak[0]), B::tied(ak[1]), B::tied(ak[2])).second;
    auto acts = b.hash4(H_ACTS, B::tied(alpha[0]), B::tied(alpha[1]), B::tied(alpha[2]), B::tied(fee.digest())).second;
    auto rest = b.call(B::tied(acts.digest()), B::tied(rho.digest()), B::pad(H_LINK), false, 24, &w.last_epoch);
    b.zero(b.greater(pub(S::P_E, 24), rest.number(24), 24));                                                                // [x1]
    auto cell = b.hash(H_CELL, B::tied(rk.digest()), B::tied(rest.digest())); b.equal(cell.digest(), pub(S::P_A, 496));     // [cell], [sOpen]
    Expr kappa = fee.value(0); auto [change, left] = commit(b, &kappa, w.kappa_change, B::tied(cell.digest()), w.left);
    b.equal(change.digest(), pub(S::P_CHANGE, 496)); b.equal(b.add(left, pub(S::P_FEE, 64), 64).first, total);              // [cmF]
    // the seats
    Expr seat[SEATS];
    for (int k = 0; k < SEATS; k++) { auto& s = w.seat[k];
      auto blind = b.hash(H_BLIND, B::free_word(s.alpha), B::free_word(s.key));
      if (b.as) memcpy(b.ports[1 + k], b.out[blind.c].lane, 64);
      b.equal(source(Term::PORT, 1 + k, 0, 512), blind.whole());
      auto [top, where] = b.climb(H_MEMBER, b.hash(H_KEYLEAF, B::tied(blind.half(1)), B::free_word(s.uw)).digest(), KEY_STEPS, s.index, s.path); seat[k] = where;
      if (k) b.equal_if(two, top, pol.value(0)); else b.equal(top, pol.value(0));                                           // (58)
    }
    b.implies(two, b.greater(seat[1], seat[0], KEY_STEPS));                                                                 // (59)
    assert(b.calls == SPEND_CALLS);
  }
  // The calls that are not steps of a path
  static const std::vector<int>& room() {
    static std::vector<int> v; if (!v.empty()) return v;
    int c = 0; auto plain = [&](int n) { while (n--) v.push_back(c++); };
    plain(5); for (int i = 0; i < POSITIONS; i++) plain(11), c += NOTE_STEPS;
    for (int r = 0; r < READS; r++) plain(2), c += READ_STEPS;
    plain(8); for (int k = 0; k < SEATS; k++) plain(2), c += KEY_STEPS;
    assert(c == SPEND_CALLS); return v;
  }
};
inline const Relation& spend_relation() {
  static Relation r; if (r.calls) return r;
  r.calls = SPEND_CALLS; r.ports = 3; r.public_words = SpendStatement::P_COUNT;
  static SpendWitness none; Builder b(SPEND_CALLS, SpendCircuit::room()); b.rel = &r; SpendCircuit::describe(b, none); return r;
}
// The bits for a witness, valid or not, and the ports: anchor and blinded keys
// Returns the number of places that spoiled can name
inline int spend_assign(const SpendStatement& x, const SpendWitness& w, Assignment& a, u8 (*ports)[64], int spoiled = -1, int how = 0) {
  u64 pub[SpendStatement::P_COUNT]; x.public_words(pub);
  a.in.assign(SPEND_CALLS, State{}); a.spare.assign(SPEND_CALLS, {});
  Builder b(SPEND_CALLS, SpendCircuit::room()); b.as = &a; b.pub = pub; b.ports = ports; b.out.resize(SPEND_CALLS);
  b.spoiled = spoiled; b.how = how; SpendWitness copy = w; SpendCircuit::describe(b, copy); return b.places;
}
// The witness that bits spell out
inline SpendWitness spend_read(const SpendStatement& x, const Assignment& a) {
  u64 pub[SpendStatement::P_COUNT]; x.public_words(pub); SpendWitness w;
  Builder b(SPEND_CALLS, SpendCircuit::room()); b.given = &a; b.pub = pub; b.out = a.in; for (auto& s : b.out) kp(s.lane);
  SpendCircuit::describe(b, w); return w;
}
