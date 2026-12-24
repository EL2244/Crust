// value.h: the value proof P of Appendix K.3, in 79 calls of h, and its layout in the row proof.
#pragma once
#include <set>
#include <string>
#include "cell.h"
#include "oracle.h"

enum { V_OWNER = 1, V_ADDRESS, V_NOTE, V_SECRET, V_WIDE, V_NULLIFIER, V_LINK, V_GATE, V_GATES, V_BRIDGE, V_NODE, V_EMPTY,
       V_LEAF = 14 /* and 15 for a mint */ };
enum { PORT_GATE = 2, LEVELS = 30, VALUE_CALLS = 2 * (7 + LEVELS) + 5, PAD_WORDS = 15 };      // the other ports are numbered as in cell.h
constexpr u64 OFFSET = 1ULL << 62, GATES_WORD = 1;

// ---- GF(2^192) = GF(2^64)[y] / (y^3 + y + 1), with GF(2^64) modulo x^64 + x^4 + x^3 + x + 1
typedef std::array<u64, 3> Big;
inline u64 times_x(u64 a) { return a << 1 ^ (a >> 63 ? 27 : 0); }
inline Big times_y(const Big& a) { return {a[2], a[0] ^ a[2], a[1]}; }
inline Big big_mul(Big a, const u64* b) {
  Big s = {};
  for (int u = 0; u < 3; u++, a = times_y(a)) {
    Big t = a;
    for (int i = 0; i < 64; i++) for (int k = 0; k < 3; k++) s[k] ^= b[u] >> i & 1 ? t[k] : 0, t[k] = times_x(t[k]);
  }
  return s;
}

// ---- values
inline Slot32 first_half(const Word& w) { Slot32 s; memcpy(s.data(), w.data(), 32); return s; }
inline Word salted(int tag, const Slot32& salt, u64 amount) { u64 w[4] = {amount}; return cell_h(tag, join(salt.data(), w), Word{}); }
inline Word link(const Slot32& salt, u64 u) { return salted(V_LINK, salt, u); }
inline Word gate(const Slot32& salt, u64 a) { return salted(V_GATE, salt, a); }
inline Slot32 gate_digest(const Word& g1, const Word& g2) { return first_half(cell_h(V_GATES, g1, g2, GATES_WORD)); }
inline Slot32 narrow(const Word& wide) { return first_half(cell_h(V_NULLIFIER, wide, Word{})); }
inline Slot32 gate_salt(const Slot32& seed) { Slot32 s; oracle_g("gate", seed.data(), 32, s.data(), 32); return s; }
inline Slot32 table_name(const Word* table, const Slot32& anchor) {
  Bytes x((const u8*)table, (const u8*)(table + ROOTS)); x.insert(x.end(), anchor.begin(), anchor.end());
  Slot32 s; oracle_g("tab", x.data(), x.size(), s.data(), 32); return s;
}

struct Omega {      // G(om; rk)
  Slot32 k; Big w[7];
  Omega() {}
  explicit Omega(const Slot32& rk) { u8 o[200]; oracle_g("om", rk.data(), 32, o, 200); memcpy(k.data(), o, 32); memcpy(w, o + 32, 168); }
  // The Hankel matrix of omega times z = (pol_0, pol_1, 0)
  void apply(const u64* policies, u64* out) const {
    u64 z[9] = {}; memcpy(z, policies, 64);
    for (int l = 0; l < 5; l++) for (int c = 0; c < 3; c++) { Big p = big_mul(w[l + c], z + 3 * c); for (int i = 0; i < 3; i++) out[3 * l + i] ^= p[i]; }
  }
};
inline void bridge_pad(const Slot32& alpha, u64* pad) { Slot32 z{}; memcpy(pad, call_h(V_BRIDGE, join(alpha.data(), z.data()), Word{}).lane, 8 * PAD_WORDS); }

struct ValueStatement {
  u32 id = 1, index = 0, cells = 1, zero = 0; int64_t out = 0; Slot32 nf[2]; Word cm[2]; Slot32 table, fg, k; u64 y[PAD_WORDS];
  enum { P_NF, P_CM = P_NF + 8, P_Y = P_CM + 16, P_COUNT = P_Y + PAD_WORDS };
  static Slot32 no_gates() { static const Slot32 s = gate_digest(gate({}, 0), gate({}, 0)); return s; }
  bool sane() const { return id == 1 && index < cells && cells <= 32 && !zero && out > -(1LL << 52) && out < 1LL << 52 && (!index || fg == no_gates()); }
  void words(u64* p) const { memcpy(p + P_NF, nf, 64); memcpy(p + P_CM, cm, 128); memcpy(p + P_Y, y, sizeof y); }
  Word end(bool start) const { return link({}, OFFSET - (start ? out : 0)); }      // the public links of TL
};

struct Spend {      // one action
  bool mint = false; int root = -1 /* entry of the table, or none */; u64 v = 0, amt = 0, w2 = 0, w3 = 0, at = 0, v_out = 0;
  Slot32 nk{}, pol{}, bl{}, rcm{}, rho{}, rcm_out{}, rho_out{} /* read only if its check is deleted */; Word pk_out{}, path[LEVELS] = {};
  State note() const {
    Slot32 z{}; Word ow = cell_h(V_OWNER, join(nk.data(), z.data()), join(pol.data(), z.data()));
    return call_h(V_NOTE, join(rcm.data(), rho.data()), cell_h(V_ADDRESS, join(bl.data(), z.data()), ow), v);
  }
  Word place() const { u64 w[8] = {w2, w3}; Word o; memcpy(o.data(), w, 64); return o; }
  Word leaf() const { Word cm; memcpy(cm.data(), note().lane, 64); return cell_h(V_LEAF + mint, cm, place(), amt); }
  Word wide() const { return cell_h(V_WIDE, join(nk.data(), cell_h(V_SECRET, join(bl.data(), note().lane + 8), Word{}).data()), leaf()); }
  u64 worth() const { return mint ? amt : v - amt; }
  Word output(const Slot32& nf) const { return cell_h(V_NOTE, join(rcm_out.data(), nf.data()), pk_out, v_out); }
};
struct ValueWitness { u64 u = 0, amount[2] = {}, slip = 0 /* added to the last sum, for the tests */; Slot32 salt_in{}, salt_out{}, sg[2] = {}, alpha{}; Spend a[2]; };

// ---- the layout. A named group of equations can be deleted, for the tests
struct ValueCircuit : CellCircuit {
  typedef ValueStatement S;
  struct Places { Row rows[2]; int bridge_call, bridge_equation; std::vector<std::string> names; };      // names: one for each equation
  static inline std::set<std::string> deleted;
  static void describe(B& b, const ValueWitness& w, Places* at) {
    auto val = [&](const Expr& x) { return b.as ? b.value(x).w[0] : 0; };
    auto name = [&](const char* s) { if (b.rel) at->names.resize(b.rel->glue.size(), s); };      // all equations since the last name
    auto check = [&](const char* s, const Expr& x) { name("wiring"); b.zero(deleted.count(s) ? Expr{{}, 1} : x); name(s); };
    auto output = [&](const B::Call& k) { Word o{}; if (b.as) memcpy(o.data(), b.out[k.c].lane, 64); return o; };
    auto put_port = [&](const char* s, int p, const B::Call& k) { if (b.as) memcpy(b.ports[p], b.out[k.c].lane, 64); check(s, port(p) + k.whole()); };
    auto zeros = B::tied({{}, 512});
    // A salt and a word, then zeros
    auto opened = [&](const char* s, int tag, int p, const Slot32& salt, u64 amount) {
      u64 x[4] = {amount}; Word l = join(salt.data(), x); auto k = call(b, tag, {{}, 320, 512, l.data()}, zeros); put_port(s, p, k); return copy(b, k.block(256, 64)); };
    Expr u = opened("link.in", V_LINK, PORT_IN, w.salt_in, w.u), policy[2];
    check("link.in.range", u.bit(63)); u = u.slice(0, 63);
    Expr amount[2] = {opened("gate.port", V_GATE, PORT_GATE, w.sg[0], w.amount[0]), opened("gate.port", V_GATE, PORT_GATE + 1, w.sg[1], w.amount[1])};
    for (int j = 0; j < 2; j++) {
      const Spend& a = w.a[j]; Expr mint = bits(b, 1, a.mint);
      // S1
      Word nk = join(a.nk.data(), a.nk.data()), pol = join(a.pol.data(), a.pol.data()), bl = join(a.bl.data(), a.bl.data()), r = join(a.rcm.data(), a.rho.data()), place = a.place();
      auto owner = call(b, V_OWNER, low(nk), low(pol)); policy[j] = owner.block(512, 256);
      auto address = call(b, V_ADDRESS, low(bl), B::tied(owner.whole()));
      auto note = call(b, V_NOTE, any(r), B::tied(address.whole()), {{}, 51}, 51, a.v); Expr v = free_word;
      auto leaf = call(b, V_LEAF, B::tied(note.whole()), {{}, 128, 512, place.data()}, {{}, 51}, 51, a.amt, mint); Expr amt = free_word;
      auto secret = call(b, V_SECRET, B::tied(address.block(0, 256) + source(Term::OUT, note.c, 512, 256).shifted(256)), zeros);
      put_port("nullifier.port", PORT_NF + j, call(b, V_WIDE, B::tied(owner.block(0, 256) + secret.whole().slice(0, 256).shifted(256)), B::tied(leaf.whole())));
      check("mint.value", b.times(mint, v));
      Expr minted = b.times(mint, amt), worth = bits(b, 51, (val(v + minted) - val(amt + minted)) & ((1ULL << 51) - 1));
      check("worth", b.add(worth, amt + minted, 52).first + v + minted);
      // S2
      Path q = climb(b, V_NODE, V_NODE, 0, 0, {{}, 51}, output(leaf), LEVELS, a.at, a.path);
      check("path.leaf", q.bottom + leaf.whole());
      B::Slot ys = b.slot(512); Expr y = ys.part(SPARE_A, 512), before = negate(y.slice(0, 511)).shifted(1);
      if (b.as) {
        Bits512 o, z; for (int e = 0; e <= a.root; e++) o.flip(e, 1);
        b.put(ys, SPARE_A, o, 512); z = b.value(before); b.put(ys, SPARE_B, z, 512);
        for (int i = 0; i < 8; i++) z.w[i] &= o.w[i];
        b.put(ys, SPARE_PRODUCT, z, 512);
      }
      b.equal(ys.part(SPARE_B, 512), before); check("table.unary", ys.part(SPARE_PRODUCT, 512));
      Expr chosen = b.times(y.bit(0), q.top); name("wiring");
      if (b.rel) at->rows[j] = {ys.call, (int)b.rel->glue.size()};
      b.zero(chosen); name("table.row");      // plus the table's terms
      check("path.needed", b.times(negate(y.bit(0)), worth));
      // O
      Word ro = join(a.rcm_out.data(), a.rho_out.data());
      auto out = call(b, V_NOTE, {pub(S::P_NF + 4 * j, 256).shifted(256), deleted.count("output.rho") ? 512 : 256, 512, ro.data()}, any(a.pk_out), {{}, 51}, 51, a.v_out); Expr v_out = free_word;
      check("output.commitment", out.whole() + pub(S::P_CM + 8 * j, 512));
      if (!j) for (auto& x : amount) check("gate.amount", b.greater(x, v_out, 64));
      // B
      Expr more = b.add(u, worth, 64).first; u = bits(b, 63, (val(more) - a.v_out + j * w.slip) & ~0ULL >> 1);
      check("balance", b.add(u, v_out, 64).first + more);
    }
    Word salt = join(w.salt_out.data(), w.salt_out.data()), alpha = join(w.alpha.data(), w.alpha.data());
    put_port("link.out", PORT_OUT, call(b, V_LINK, {u.shifted(256), 256, 512, salt.data()}, zeros));
    // The bridge: the policies are copied to spare bits, on which omega gives the coefficients
    auto pad = call(b, V_BRIDGE, low(alpha), zeros); B::Slot zs{pad.c, 0}; Expr both = policy[0] + policy[1].shifted(256);
    if (b.as) b.put(zs, SPARE_X, b.value(both), 512);
    check("bridge.policies", zs.part(SPARE_X, 512) + both);
    if (b.rel) at->bridge_call = pad.c, at->bridge_equation = b.rel->glue.size();
    for (int l = 0; l < 5; l++) b.zero(source(Term::OUT, pad.c, 192 * l, 192) + pub(S::P_Y + 3 * l, 192));      // plus omega's terms
    name("bridge"); assert(b.calls == VALUE_CALLS);
  }
  static std::vector<int> room() { std::vector<int> v; for (int c = 0; c < 9; c++) v.push_back(c); return v; }      // calls before the first path
};

struct ValueRecord : LeafRecord { Omega omega; };
struct ValueProof : CellProof {
  static inline ValueCircuit::Places at;
  static Relation& layout() {
    Relation& r = *new Relation; r.calls = VALUE_CALLS; r.ports = CELL_PORTS; r.public_words = ValueStatement::P_COUNT; at = {};
    static ValueWitness none; Builder b(VALUE_CALLS, ValueCircuit::room()); b.rel = &r; ValueCircuit::describe(b, none, &at); return r;
  }
  static void words(const Bytes& x, u64* p) { ValueStatement s; memcpy(&s, x.data(), sizeof s); s.words(p); }
  ValueProof() : CellProof(layout(), words) { memcpy(rows, at.rows, sizeof rows); }

  // d[k][i]: the weight of bit i of word k of z. Bit b of equation l weighs E_l v_4^b, and reads bit b of omega_(l+c) x^i y^u, for k = 3c + u
  void bridge_weights(const LeafRecord& r, KV* d) const {
    const Omega& om = static_cast<const ValueRecord&>(r).omega;
    KV p[3], s[7][3], t; powers(r.v[4], K1, 3, p); alignas(64) u64 m[16][24];
    for (int q = 0; q < 16; q++) for (int k = 0; k < 3; k++) VS(m[q] + 8 * k, LinearMap::matrices(p[k].p[q]));
    for (int j = 0; j < 7; j++) {
      alignas(64) u8 planes[3][8][64]; V x[24];
      for (int k = 0; k < 3; k++) { u64 a = om.w[j][k]; for (int i = 0; i < 64; i++, a = times_x(a)) for (int b = 0; b < 8; b++) planes[k][b][i] = a >> 8 * b; }
      for (int b = 0; b < 24; b++) x[b] = VL(planes[b / 8][b % 8]);
      for (int u = 0; u < 3; u++) {
        for (int q = 0; q < 16; q++) { V a = ZV; for (int b = 0; b < 24; b += 2) a = vx3(a, af(x[b], m[q][b]), af(x[b + 1], m[q][b + 1])); s[j][u].p[q] = a; }
        for (int b = 0; b < 8; b++) { V a0 = x[b], a1 = x[8 + b], a2 = x[16 + b]; x[b] = a2; x[8 + b] = vx(a0, a2); x[16 + b] = a1; }      // times y
      }
    }
    for (int k = 0; k < 8; k++) k0(d + k);
    for (int l = 0; l < 5; l++) { SE e; sex(equation(r, at.bridge_equation + l), &e); for (int k = 0; k < 8; k++) kse(&s[l + k / 3][k % 3], &e, &t), ka(d + k, &t); }
  }
  void weigh(LeafRecord& r) const override {
    CellProof::weigh(r); KV d[8], xp; bridge_weights(r, d); powers(r.xi, K1, 1, &xp);
    K c = kpow(mul(kget(&xp, 63), r.xi), at.bridge_call & 3);
    for (int k = 0; k < 8; k++) { KV* v = r.weights.take(1); k0(v); kset(v, 0, mul(c, kdot(d + k, &xp, 1))); r.weights.parts.push_back({groups * k + at.bridge_call / 4, 1, false, {comp(25 + SPARE_X)}, v, 0}); }
  }
  void linear_part(const Rows& w, const LeafRecord& r, const KV (*own)[4], std::vector<Pair>& pairs, Correlation& loose) const override {
    CellProof::linear_part(w, r, own, pairs, loose); KV d[8]; bridge_weights(r, d);
    for (int k = 0; k < 8; k++) loose.add(at.bridge_call & 3, d + k, w.at(groups * k + at.bridge_call / 4, comp(25 + SPARE_X)));
  }
  void assign(const ValueStatement& x, const ValueWitness& w, Assignment& a, u8 (*ports)[64]) const {
    u64 pub[ValueStatement::P_COUNT + 1]; x.words(pub); a.in.assign(VALUE_CALLS, State{}); a.spare.assign(VALUE_CALLS, {});
    Builder b(VALUE_CALLS, ValueCircuit::room()); b.as = &a; b.pub = pub; b.ports = ports; b.out.resize(VALUE_CALLS); ValueCircuit::describe(b, w, 0);
  }
  // The names of the broken equations
  std::set<std::string> broken(const ValueStatement& x, const Omega& om, const Assignment& a, const u8 (*ports)[64]) const {
    u64 pub[ValueStatement::P_COUNT + 1], z[8], hz[PAD_WORDS] = {}; x.words(pub); std::set<std::string> o;
    std::vector<State> out(a.in); for (auto& s : out) kp(s.lane);
    for (int k = 0; k < 8; k++) z[k] = a.spare[at.bridge_call][k][SPARE_X];
    om.apply(z, hz);
    for (int e = 0; e < (int)rel.glue.size(); e++) {
      Bits512 s = evaluate(rel.glue[e], a, out.data(), ports, pub); int l = e - at.bridge_equation;
      for (auto& q : rows) if (q.equation == e) for (int i = 0; i < ROOTS; i++) if (a.spare[q.call][i / 64][SPARE_A] >> i % 64 & 1) for (int k = 0; k < 8; k++) s.w[k] ^= delta[8 * i + k];
      if (l >= 0 && l < 5) for (int k = 0; k < 3; k++) s.w[k] ^= hz[3 * l + k];
      if (!s.zero()) o.insert(at.names[e]);
    }
    for (auto& c : a.spare) for (auto& w : c) if ((w[SPARE_A] & w[SPARE_B]) != w[SPARE_PRODUCT]) o.insert("product");
    return o;
  }
};

// P at one parameter set. A record is the statement, rk and the stub
struct ValueSystem {
  typedef ValueStatement Statement; typedef ValueRecord Record;
  ValueProof cell; int stub[1], record, body; enum { RK = sizeof(ValueStatement) };
  explicit ValueSystem(int set) {
    RowShape& s = cell.s; Systems::cell_shape(s, set); s.r = HR == 24 ? 95 : 93;
    Head h = cell.id; cell.init("sealed cells: value proof", h.b, 32);
    record = stub[0] = RK + 32; for (int d : s.digest) record += d;
    body = leaf_wire_size(s, true);
  }
  const RowSystem& of(int) const { return cell; }
  // What a validator does before deriving the challenges: omega from rk, and the test of k
  bool read(const u8* rec, ValueRecord& r) const {
    Slot32 rk; memcpy(rk.data(), rec + RK, 32); r.omega = Omega(rk); r.x.assign(rec, rec + RK);
    return !memcmp(r.omega.k.data(), rec + offsetof(ValueStatement, k), 32);
  }
};
