// cell.h: the cell relation of the ledger with an end-to-end theorem (its Appendices A and E), in 84 calls, and its row proof.
#pragma once
#include "circuit.h"
#include "key_proof.h"
#include "spend_proof.h"

enum { C_KEY = 1, C_MEMBER, C_POLICY, C_OWNER, C_ADDRESS, C_NOTE, C_MIX, C_LEAF /* and C_LEAF + 1 for a mint */, C_WIDE = 10, C_NULLIFIER, C_BLIND, C_LINK_, C_NODE };
enum { PORT_NF = 0, PORT_RK = 2, PORT_IN = 4, PORT_OUT, CELL_PORTS, CELL_CALLS = 84, STEPS = 29, ROOTS = 512 };
// A call reads four slots of 32 bytes, a word of 51 bits and a tag
constexpr u64 lane16(int tag, u64 word = 0) { return word | (u64)tag << 51 | 0x9fULL << 56; }
typedef std::array<u8, 32> Slot32;
inline Word join(const void* a, const void* b) { Word w; memcpy(w.data(), a, 32); memcpy(w.data() + 32, b, 32); return w; }
inline State call_h(int tag, const Word& l, const Word& r, u64 word = 0) { State s = {}; memcpy(s.lane, l.data(), 64); memcpy(s.lane + 8, r.data(), 64); s.lane[16] = lane16(tag, word); kp(s.lane); return s; }
inline Word cell_h(int tag, const Word& l, const Word& r, u64 word = 0) { State s = call_h(tag, l, r, word); Word o; memcpy(o.data(), s.lane, 64); return o; }
inline Word climb_h(int tag, int top, u64 word, Word x, int n, u64 at, const Word* path) { for (int i = 0; i < n; i++) { int g = i < n - 1 ? tag : top; u64 w = i < n - 1 ? 0 : word; x = at >> i & 1 ? cell_h(g, path[i], x, w) : cell_h(g, x, path[i], w); } return x; }

struct Scope { u64 lo = 0, hi = 0, deadline = 0, cap = 0;      // 12, 12, 32 and 51 bits
  u128 bits() const { return lo | hi << 12 | (u128)deadline << 24 | (u128)cap << 56; } };
// The state in a link: u in bits 0-62 of the second slot, the scope from 64, open at 171, need from 172, last from 180
struct LinkState { Slot32 salt{}; u64 u = 0; Scope sc; bool open = false; u8 need = 0, last = 0; Word pol{};
  Word left() const { u64 w[4] = {u}; u128 s = sc.bits() | (u128)open << 107 | (u128)need << 108 | (u128)last << 116; memcpy(w + 1, &s, 16); return join(salt.data(), w); }
  Word hash() const { return cell_h(C_LINK_, left(), pol); } };
struct CellStatement { u32 index, cells, height, pad = 0; u64 fee; int64_t pv; Slot32 table, sighash, nf[2]; Word cm[2];
  enum { P_A, P_FIRST = 2, P_EARLY, P_LATE, P_FEE, P_NF, P_CM = P_NF + 8, P_COUNT = P_CM + 16 };
  bool sane() const { return index < cells && cells <= 2048 && height < 0xffffffc0u && !pad && fee >> 51 == 0 && pv > -(1LL << 51) && pv < 1LL << 51; }
  void words(u64* p) const { p[P_A] = 2 * index; p[P_A + 1] = 2 * index + 1; p[P_FIRST] = !index; p[P_EARLY] = height + 64ULL; p[P_LATE] = height + 1216ULL; p[P_FEE] = fee; memcpy(p + P_NF, nf, 64); memcpy(p + P_CM, cm, 128); }
  Word end(bool start) const { LinkState s; s.u = (1ULL << 62) - (start ? pv : 0); return s.hash(); } };
struct Action { bool side = 0, mint = 0, sw = 0, act = 0; int t = 1, idx = 0, root = -1 /* entry of the table, or none */; u64 v = 0, amt = 0, at = 0, v_out = 0; Scope sc;
  Slot32 nk{}, rand{}, beside{}, rand_out{}, alpha{}; Word blind{}, other{}, address_out{}, key{}, member{} /* leaf idx of the policy */, policy_path[4] = {}, path[STEPS] = {};
  Word policy() const { return climb_h(C_MEMBER, C_POLICY, t | 1 << 4, member, 4, idx, policy_path); }
  State note() const { Slot32 z{}; return call_h(C_NOTE, join(rand.data(), beside.data()), cell_h(C_ADDRESS, blind, cell_h(C_OWNER, join(nk.data(), z.data()), policy())), v); }
  Word leaf() const { Word cm; memcpy(cm.data(), note().lane, 64); return side ? cell_h(C_LEAF + mint, other, cm, amt) : cell_h(C_LEAF + mint, cm, other, amt); }
  Word wide() const { Slot32 z{}; return cell_h(C_WIDE, join(nk.data(), cell_h(C_MIX, blind, join(note().lane + 8, z.data())).data()), leaf(), side); }
  Word secret() const { u128 s[2] = {sc.bits()}; return join(alpha.data(), s); } };
inline Slot32 nullifier(const Word& wide) { Slot32 o; memcpy(o.data(), cell_h(C_NULLIFIER, wide, Word{}).data(), 32); return o; }
struct CellWitness { LinkState in; Slot32 salt_out{}; Action a[2]; const Word* table = 0; };

struct CellCircuit { typedef Builder B; typedef CellStatement S;
  struct Row { int call, equation; };      // where the unary index lies, and the equation that reads the table
  static Expr pub(int w, int n) { return source(Term::PUBLIC, 0, 64 * w, n); }
  static Expr port(int p) { return source(Term::PORT, p, 0, 512); }
  static B::Half any(const Word& w) { return {{}, 0, 0, (u8*)w.data()}; }
  static Expr bits(B& b, int n, u64 v) { return b.free_bits(n, v); }
  static B::Half low(const Word& w) { return {{}, 256, 512, (u8*)w.data()}; }      // a free slot, then zeros
  // word: tied, but for its first free bits, whose value is v
  static B::Call call(B& b, int tag, const B::Half& l, const B::Half& r, const Expr& word = {{}, 51}, int free = 0, u64 v = 0, const Expr& tag_bit = {{}, 1}) {
    B::Call k{b.calls++, false}; Expr last = constant(lane16(tag), 64) + word + tag_bit.shifted(51);
    if (b.as) { State& s = b.as->in[k.c]; s = {};
      for (int h = 0; h < 2; h++) { auto& x = h ? r : l; Bits512 y = b.value(x.tied); if (x.free) for (int i = 0; i < 512; i++) if (i < x.lo || i >= x.hi) y.flip(i, (x.free[i >> 3] >> (i & 7) & 1) ^ y.bit(i)); memcpy(s.lane + 8 * h, y.w, 64); }
      s.lane[16] = b.value(last).w[0] ^ v; b.out[k.c] = s; kp(b.out[k.c].lane); }
    for (int h = 0; h < 2; h++) { auto& x = h ? r : l; if (x.lo < x.hi) b.zero((k.half(h) + x.tied).slice(x.lo, x.hi - x.lo)); }
    // glue reads whole lanes of an input, so the free bits are copied to a spare word
    if (free) { Expr c = bits(b, free, v); b.zero(k.block(1024, 64) + last + c); free_word = c; } else b.zero(k.block(1024, 64) + last);
    b.zero(k.block(1088, 512)); return k; }
  static inline Expr free_word;
  static Expr copy(B& b, const Expr& lane) { Expr c = bits(b, 64, b.as ? b.value(lane).w[0] : 0); b.equal(c, lane); return c; }
  struct Path { Expr bottom, top, at, word; };
  static Path climb(B& b, int tag, int top, int free, u64 v, const Expr& word, Word cur, int n, u64 at, const Word* path) { Path p; p.at = {{}, n};
    for (int i = 0; i < n; i++) { bool s = at >> i & 1, e = i == n - 1; B::Call k = call(b, e ? top : tag, any(s ? path[i] : cur), any(s ? cur : path[i]), e ? word : Expr{{}, 51}, e ? free : 0, e ? v : 0);
      B::Slot t{k.c, 0}; Expr bit = t.part(SPARE_A, 1); if (b.as) b.as->spare[k.c][0][SPARE_A] = s, memcpy(cur.data(), b.out[k.c].lane, 64);
      Expr x = b.product(t, bit.spread(512), k.half(0) + k.half(1), 512) + k.half(0); if (i) b.equal(x, p.top); else p.bottom = x;
      p.at = p.at + bit.shifted(i); p.top = k.whole(); }
    p.word = free_word; return p; }
  static void describe(B& b, const CellWitness& w, Row* rows) { auto val = [&](const Expr& x) { return b.as ? b.value(x).w[0] : 0; };
    auto put_port = [&](int p, const B::Call& k) { if (b.as) memcpy(b.ports[p], b.out[k.c].lane, 64); b.equal(port(p), k.whole()); };
    Word left = w.in.left(); auto in = call(b, C_LINK_, any(left), any(w.in.pol)); put_port(PORT_IN, in);
    Expr u = copy(b, in.block(256, 64)), s1 = copy(b, in.block(320, 64)), s2 = copy(b, in.block(384, 64)); b.zero(in.block(448, 64)); b.zero(u.bit(63) + s2.slice(60, 4).shifted(1)); u = u.slice(0, 63);
    Expr sc = s1 + s2.slice(0, 43).shifted(64), open = s2.bit(43), need = s2.slice(44, 8), last = s2.slice(52, 8), pol = in.half(1);
    for (int j = 0; j < 2; j++) { const Action& a = w.a[j]; Expr f = bits(b, 4, a.side | a.mint << 1 | a.sw << 2 | a.act << 3), side = f.bit(0), mint = f.bit(1), sw = f.bit(2), act = f.bit(3), at = pub(S::P_A + j, 12);
      // 1. the note
      Path p = climb(b, C_MEMBER, C_POLICY, 4, a.t, constant(1 << 4, 51), a.member, 4, a.idx, a.policy_path); Expr t = p.word; b.equal(b.greater(t, {{}, 4}, 4), ones(1));
      Word nk = join(a.nk.data(), a.nk.data()), r = join(a.rand.data(), a.beside.data());
      auto owner = call(b, C_OWNER, low(nk), B::tied(p.top)); auto address = call(b, C_ADDRESS, any(a.blind), B::tied(owner.whole()));
      auto note = call(b, C_NOTE, any(r), B::tied(address.whole()), {{}, 51}, 51, a.v); Expr v = free_word; Word cm{}; if (b.as) memcpy(cm.data(), b.out[note.c].lane, 64);
      auto leaf = call(b, C_LEAF, any(a.side ? a.other : cm), any(a.side ? cm : a.other), {{}, 51}, 51, a.amt, mint); Expr amt = free_word;
      b.equal(b.times(side, leaf.half(0) + leaf.half(1)) + leaf.half(0), note.whole());
      auto mix = call(b, C_MIX, B::tied(address.half(0)), B::tied(source(Term::OUT, note.c, 512, 256)));
      put_port(PORT_NF + j, call(b, C_WIDE, B::tied(owner.block(0, 256) + mix.whole().slice(0, 256).shifted(256)), B::tied(leaf.whole()), side));
      b.zero(b.times(mint, v + side.shifted(51))); Expr minted = b.times(mint, amt), off = b.times(negate(side), amt + minted), worth = bits(b, 51, (val(v + minted) - val(off)) & ((1ULL << 51) - 1));
      b.equal(b.add(worth, off, 52).first, v + minted);
      // 2. the path and the table
      Word lf{}; if (b.as) memcpy(lf.data(), b.out[leaf.c].lane, 64); Path q = climb(b, C_NODE, C_NODE, 0, 0, {{}, 51}, lf, STEPS, a.at, a.path); b.equal(q.bottom, leaf.whole());
      B::Slot ys = b.slot(512); Expr y = ys.part(SPARE_A, 512); if (b.as) { Bits512 o; for (int e = 0; e <= a.root; e++) o.flip(e, 1); b.put(ys, SPARE_A, o, 512); for (u64& x : o.w) x = 0; b.put(ys, SPARE_PRODUCT, o, 512); }
      Expr before = negate(y.slice(0, 511)).shifted(1); b.equal(ys.part(SPARE_B, 512), before); if (b.as) { Bits512 o = b.value(before), z = b.value(y); b.put(ys, SPARE_B, o, 512); for (int i = 0; i < 8; i++) o.w[i] &= z.w[i]; b.put(ys, SPARE_PRODUCT, o, 512); }
      b.zero(ys.part(SPARE_PRODUCT, 512)); Expr chosen = b.times(y.bit(0), q.top); if (b.rel) rows[j] = {ys.call, (int)b.rel->glue.size()}; b.zero(chosen);      // plus the table's terms
      b.zero(b.times(negate(y.bit(0)), worth));
      // 3. the output
      Word ro = join(a.rand_out.data(), a.rand_out.data()); auto out = call(b, C_NOTE, {pub(S::P_NF + 4 * j, 256).shifted(256), 256, 512, ro.data()}, any(a.address_out), {{}, 51}, 51, a.v_out); Expr v_out = free_word;
      b.equal(out.whole(), pub(S::P_CM + 8 * j, 512));
      // 4. the scope
      Word secret = a.secret(); auto blind = call(b, C_BLIND, {{}, 384, 512, secret.data()}, any(a.key)); put_port(PORT_RK + j, blind);
      Expr c1 = copy(b, blind.block(256, 64)), c2 = copy(b, blind.block(320, 64)), mine = c1 + c2.slice(0, 43).shifted(64), hi = mine.slice(12, 12), due = mine.slice(24, 32), cap = mine.slice(56, 51); b.zero(c2.slice(43, 21));
      b.equal_if(open, mine, sc); b.zero(b.times(negate(open), mine.slice(0, 12) + at + negate(sw).shifted(12))); b.zero(b.greater(at, hi, 12));
      b.zero(b.greater(pub(S::P_EARLY, 33), due, 33)); b.zero(b.greater(due, pub(S::P_LATE, 33), 33));
      if (!j) b.zero(b.times(pub(S::P_FIRST, 1), b.greater(pub(S::P_FEE, 51), cap, 51) + b.greater(cap, v_out, 51).shifted(1)));
      // 5. switch, 6. count, 7. close
      b.zero(b.times(sw, need)); need = need + b.times(sw, t); last = b.times(negate(sw), last); b.equal_if(negate(sw), p.top, pol);
      Expr next = b.add(p.at, constant(1, 5), 5).first; b.equal_if(act, p.bottom, blind.half(1)); b.zero(b.times(act, next.bit(4) + negate(b.greater(next, last, 8)).shifted(1)));
      Expr owed = bits(b, 8, (val(need) - a.act) & 255); auto sum = b.add(owed, act, 8); b.equal(sum.first, need); b.zero(sum.second); last = last + b.times(act, last + next);
      open = b.greater(hi, at, 12); b.zero(b.times(negate(open), owed)); need = owed; sc = b.times(open, mine); pol = b.times(open, p.top); last = b.times(open, last);
      Expr more = b.add(u, worth, 64).first; u = bits(b, 63, (val(more) - a.v_out) & ~0ULL >> 1); b.equal(b.add(u, v_out, 64).first, more); }
    Word salt = join(w.salt_out.data(), w.salt_out.data());
    put_port(PORT_OUT, call(b, C_LINK_, {(u + sc.shifted(64) + open.shifted(171) + need.shifted(172) + last.shifted(180)).shifted(256), 256, 512, salt.data()}, B::tied(pol)));
    assert(b.calls == CELL_CALLS); }
  static std::vector<int> room() { std::vector<int> v = {0, 83}; for (int j = 0; j < 2; j++) { int c = 1 + 41 * j; for (int i : {4, 5, 6, 7, 8, 9, 39, 40}) v.push_back(c + i); } return v; }
};
struct CellProof : SpendProof { CellCircuit::Row rows[2]; const Word* table = 0; std::vector<u64> delta;      // delta[8 e + k]: word k of the difference e
  static Relation& relation(CellCircuit::Row* rows) { static Relation r; r.calls = CELL_CALLS; r.ports = CELL_PORTS; r.public_words = CellStatement::P_COUNT; static CellWitness none; Builder b(CELL_CALLS, CellCircuit::room()); b.rel = &r; CellCircuit::describe(b, none, rows); return r; }
  static void words(const Bytes& x, u64* p) { CellStatement s; memcpy(&s, x.data(), sizeof s); s.words(p); }
  CellProof() : SpendProof(relation(rows), words) {}
  CellProof(const Relation& r, void (*w)(const Bytes&, u64*)) : SpendProof(r, w) {}      // another relation that reads the table; the caller sets rows
  void set_table(const Word* t) { table = t; delta.resize(8 * ROOTS); for (int e = 0; e < ROOTS; e++) for (int k = 0; k < 8; k++) delta[8 * e + k] = ((const u64*)t[e].data())[k] ^ (e ? ((const u64*)t[e - 1].data())[k] : 0);
    for (int v = 0; v < 8; v++) for (int b = 0; b < 64; b++) for (int e = 0; e < 64; e++) ((u8*)&bytes[v][b])[e] = ((u8*)&delta[8 * (64 * v + e)])[b]; }
  V bytes[8][64];
  // d[k][z] = sum over the bits i of difference 64 k + z of v_4^i
  void table_weights(const LeafRecord& r, KV* d) const { KV p[8]; powers(r.v[4], K1, 8, p); alignas(64) static thread_local u64 m[16][64]; for (int q = 0; q < 16; q++) for (int k = 0; k < 8; k++) VS(m[q] + 8 * k, LinearMap::matrices(p[k].p[q]));
    for (int v = 0; v < 8; v++) for (int q = 0; q < 16; q++) { V a = ZV; for (int b = 0; b < 64; b += 2) a = vx3(a, af(bytes[v][b], m[q][b]), af(bytes[v][b + 1], m[q][b + 1])); d[v].p[q] = a; } }
  K equation(const LeafRecord& r, int e) const { return mul(mul(kpow(r.v[0], 1 + (e & 7)), kpow(r.v[1], e >> 3 & 7)), mul(kpow(r.v[2], e >> 6 & 7), kpow(r.v[3], e >> 9))); }
  void weigh(LeafRecord& r) const override { SpendProof::weigh(r); KV d[8], xp; table_weights(r, d); powers(r.xi, K1, 1, &xp); K s[8], x64 = mul(kget(&xp, 63), r.xi); for (int k = 0; k < 8; k++) s[k] = kdot(d + k, &xp, 1);
    K g[192] = {}; for (auto& w : rows) { K c = mul(equation(r, w.equation), kpow(x64, w.call & 3)); for (int k = 0; k < 8; k++) g[groups * k + w.call / 4] ^= mul(c, s[k]); }
    KV* v = r.weights.take(3); to_kv(g, 192, v); r.weights.parts.push_back({0, 8 * groups, false, {comp(25 + SPARE_A)}, v, 0}); }
  void linear_part(const Rows& w, const LeafRecord& r, const KV (*own)[4], std::vector<Pair>& pairs, Correlation& loose) const override { SpendProof::linear_part(w, r, own, pairs, loose); KV d[8], t; table_weights(r, d);
    for (auto& q : rows) for (int k = 0; k < 8; k++) { kms(d + k, equation(r, q.equation), &t); loose.add(q.call & 3, &t, w.at(groups * k + q.call / 4, comp(25 + SPARE_A))); } }
  void assign(const CellStatement& x, const CellWitness& w, Assignment& a, u8 (*ports)[64]) const { u64 pub[CellStatement::P_COUNT + 1]; x.words(pub); a.in.assign(CELL_CALLS, State{}); a.spare.assign(CELL_CALLS, {});
    Builder b(CELL_CALLS, CellCircuit::room()); b.as = &a; b.pub = pub; b.ports = ports; b.out.resize(CELL_CALLS); CellCircuit::describe(b, w, 0); }
  // The number of broken equations and products
  int broken(const CellStatement& x, const Assignment& a, const u8 (*ports)[64]) const { u64 pub[CellStatement::P_COUNT + 1]; x.words(pub); std::vector<State> out(a.in); for (auto& s : out) kp(s.lane); int n = 0;
    for (size_t e = 0; e < rel.glue.size(); e++) { Bits512 s = evaluate(rel.glue[e], a, out.data(), ports, pub);
      for (auto& q : rows) if (q.equation == e) for (int i = 0; i < ROOTS; i++) if (a.spare[q.call][i / 64][SPARE_A] >> i % 64 & 1) for (int k = 0; k < 8; k++) s.w[k] ^= delta[8 * i + k];
      n += !s.zero(); }
    for (auto& c : a.spare) for (auto& w : c) n += (w[SPARE_A] & w[SPARE_B]) != w[SPARE_PRODUCT]; return n; }
};
// The two proofs at one of the ledger's parameter sets
struct Systems { typedef CellStatement Statement; typedef LeafRecord Record; CellProof cell; KeyProof* key; int stub[3], record, body;
  static const int* parameters(int set) { static const int T[4][20] = {{14, 16, 16, 16, 20, 47, 47, 47, 46, 23, 18, 0, 0, 0, 8, 51, 51, 51, 49}, {16, 16, 16, 16, 20, 53, 53, 53, 52, 25, 19, 6, 6, 9, 10, 55, 55, 55, 54},
      {17, 16, 16, 16, 20, 57, 57, 57, 56, 26, 19, 6, 6, 8, 10, 59, 59, 59, 58}, {18, 19, 17, 17, 21, 59, 59, 59, 59, 27, 19, 13, 13, 13, 13, 60, 60, 60, 60}};
    return T[(set > 100) + (set > 112) + (set > 120)]; }
  static void cell_shape(RowShape& c, int set) { const int* p = parameters(set); c.r = 93; c.t = p[0]; c.heap = true; memcpy(c.grind, p + 1, 16); memcpy(c.digest, p + 5, 16); }
  explicit Systems(int set) { const int* p = parameters(set); KeyProof::PADS[0] = lane16(C_KEY); KeyProof::PADS[1] = lane16(C_BLIND); static KeyProof once; key = &once;
    RowShape &c = cell.s, &k = key->s; cell_shape(c, set); k.t = p[9]; k.r = p[10]; k.columns = 256 * k.t; memcpy(k.grind, p + 11, 16); memcpy(k.digest, p + 15, 16);
    Head h = cell.id; cell.init("end-to-end ledger: cell proof", h.b, 32); key->init("end-to-end ledger: key proof", KeyProof::PADS, 16);
    record = sizeof(CellStatement); for (int i = 0; i < 3; i++) { stub[i] = record; for (int d : of(i).s.digest) record += d; } body = leaf_wire_size(c, true) + 2 * leaf_wire_size(k, false); }
  const RowSystem& of(int i) const { return i ? (const RowSystem&)*key : cell; }
  bool read(const u8* rec, LeafRecord& r) const { r.x.assign(rec, rec + sizeof(CellStatement)); return true; }
};
