// slots.h: the record of a merge proof, and what all slot types share in the value of a slot.
#pragma once
#include "merge.h"
namespace pv {
struct Record { B name = B(32, 0); virtual ~Record() {} };
struct GroupRecord : Record { const Stmt* x; B co, ac; };
/// The second challenge: weights of places, groups and equations.
struct Weights {
  F wa[64], wb[64], uz[64], a1[64], UF[2][64], lq[64], s[320], lf[64], wg[38];
  enum { UJ = 0, UC = 39, UM = 43, UL = 44, US = 48, LP = 54, LW = 62, L4 = 63, LA = 64, LX = 832, LT = 852 };
  F operator()(int i) const { return i < 320 ? s[i] : lf[i - LX]; }
  explicit Weights(const GB& c) {
    B b = kilobytes(c, 0, 12288), e = kilobytes(c, 20, 1024); F* v[7] = {wa, wb, uz, a1, UF[0], UF[1], lq};
    for (int i = 0; i < 7; i++) planes(&b[1024 * i], v[i]);
    for (int i = 0; i < 320; i++) s[i] = phi(F::at(&b[7168 + 16 * i]));
    for (int i = 0; i < 64; i++) lf[i] = phi(F::at(&e[16 * i]));
    for (int j = 0; j < 38; j++) wg[j] = wb[j < 32 ? j : j + 26];
  }
};
struct MergeRecord : Record {
  const MergeType& T; B root[8], om, rawA[4], raw[6]; u32 place[8], depth, pos[64] = {}; GB first{1, "", "", 0}, second = first;   // raw: r1 nv r2 t r3 th, as drawn
  F y, a[4], r1, nv, r2, t, r3, th; V LA, LB, a1, uu, uh, ud, u13;
  explicit MergeRecord(const MergeType& T) : T(T) {}
  /// The weights U on the wide row, but for the packed entries.
  F U(int i) const { return i < 1600 ? uu[i % 64] * uh[i / 64] : ud[i - 1600]; }
  /// The seeds of the first challenge as bytes; coefficients 64 k .. 64 k + 63 of a row; and all, coefficient j of row r at rho r + j.
  B seedBytes() const { return kilobytes(first, 0, (T.cb + 68) * T.jc * 128 * T.ps); }
  void seedChunk(const B& s, int row, int k, F* o) const {
    const u8* b = U8(s) + (row * T.jc + k) * 128 * T.ps;
    for (int z = 0; z < 64; z++) { F x; for (int p = 0; p < 2 * T.ps; p++) x += phi.t[p][b[64 * p + z]]; o[z] = x; }
  }
  V seeds() const {
    B s = seedBytes(); V o((T.cb + 68) * T.rho + 64);
    for (int r = 0; r < T.cb + 68; r++) for (int k = 0; k < T.jc; k++) seedChunk(s, r, k, &o[r * T.rho + 64 * k]);
    return o;
  }
  static const u8* U8(const B& s) { return (const u8*)s.data(); }
  /// Row g of the word weighs LA_a b0 + ZE_(64 h + a) b1 at place a.
  void row(int g, const V& slot, F& b0, F& b1, int& h) const { int c = g / T.gps, b = g % T.gps; b0 = LB[b] * slot[c]; h = (b - 4 * T.G) & 1; b1 = b >= 4 * T.G ? LB[T.gps] * slot[c] : ZERO; }
  V slotWeights() const { static const Lagrange four(4); return T.one ? V{ONE} : four.at(r3); }
};

/// A merge proof's weights on the cells of a slot that holds type y: mu on the input of a cell's call, lo on its output. A and Y collect the value.
struct Frame {
  const MergeRecord& r; const Weights& c; const Layout& L; V TP, mu, lo; const F* TB; F p8[8], thm, t0, t1, part[68], rest[68], kY, kW, hw[64], A, Y;
  Frame(const MergeRecord& r, const Weights& c, const Layout& L) : r(r), c(c), L(L), TP(400), mu(64 * r.T.G), lo(mu.size()) {
    int G = r.T.G, ms = r.T.ms; F x = ONE; for (int i = ms; i--; x *= r.t) TP[i] = x;
    TB = &TP[72]; F t72 = pow(r.t, 72), tj[3], tc, along = dot(c.wa, r.LA.data(), 64), u;
    for (int p = 0; p < 68; p++) for (int i = 0; i < 8; i++) (p + i < 68 ? part : rest)[p] += KA(i) * TB[(p + i) % 68];
    for (int k = 0; k < 8; k++) p8[k] = part[8 * k];
    thm = part[64];
    for (int k = 0; k < 4; k++) tc += TB[68 + k] * c(c.UC + k), t0 += p8[k] * c(c.UL + k), t1 += p8[4 + k] * c(c.UL + k), u += c(c.US + k) * ZE[k];
    for (int n = 0; n < 3; n++) for (int k = 0; k < 13; k++) tj[n] += c(c.UJ + 13 * n + k) * (k < 8 ? p8[k] : k == 8 ? thm : TB[59 + k]);
    F fixedMid = tc + thm * c(c.UM), pads[17];
    for (int j = 0; j < G; j++) { F e = r.LB[4 * j + 3] * t72; for (int a = 0; a < 64; a++) lo[64 * j + a] = r.LA[a] * e; }
    for (int j = 0; j < G; j++) {
      Acc free, fixed;
      for (int a = 0; a < 64; a++) {
        int i = 64 * j + a; mu[i] = r.LA[a] * r.LB[4 * j]; if (L.prev[i] >= 0) mu[i] += lo[L.prev[i]];
        (L.mark[i] ? fixed : free).add(mu[i], c.wa[a]);
      }
      F s = free.get() * tc + fixed.get() * fixedMid, by[17];
      for (int n = 0; n < 3; n++) s += (r.LB[4 * j + n] * t72 + r.LB[4 * j + n + 1]) * tj[n] * along;
      for (int a = 0; a < 64; a++) by[L.mark[64 * j + a]] += c.wa[a];
      for (int k = 2; k < 17; k++) if (!by[k].zero()) pads[k] += by[k] * c.wg[j];
      A += s * c.wg[j];
    }
    Y = total(c.wg, G) * u * total(c.wa, 64);
    for (int k = 2; k < 17; k++) Y += pads[k] * c(c.UM) * tower(marked(k));
    for (size_t i = 0; i < mu.size(); i++) if (L.dst[i] >= 0) A += RH(i) * (lo[i] * t0 + mu[L.dst[i]] * (L.half[i] ? t1 : t0));
    kY = r.LB[0] * TP[ONE_GATE] * r.LA[0]; kW = r.LB[4 * G + 2] * r.LA[0];
    F h = c(c.LT) * c.wb[57]; for (int z = 0; z < 64; z++) hw[z] = c.uz[z] * h;
    if (!r.T.one) A += ONE;
  }
  Frame(const Frame&) = delete;
  F value(F a, F y) const { return A + a + (Y + y) * kY; }
  F RH(int cell) const { return c.wa[cell & 63] * c.wg[cell >> 6]; }
  // Below, arguments number calls, not cells.
  F rh(int i) const { return RH(L.m[i]); }
  F in(int i) const { return mu[L.m[i]]; }
  F out(int i) const { return lo[L.m[i]]; }
  /// A link whose side the record chooses: its part on the output goes to A, and the factor of t0 or t1 is given.
  F link(int from, int to) { F h = rh(from); A += h * out(from) * t0; return h * in(to); }
  /// Symbols p0 .. p1 - 1 of a block are constants: it gives their weights in Y.
  V fix(int i, int o, int p0, int p1) { V w; Acc s; F h = rh(i); for (int z = p0; z < p1; z++) { w.push_back(c.UF[o][z] * h); s.add(w.back(), TB[z]); } A += s.get() * (o ? out(i) : in(i)); return w; }
  static F symbols(const V& w, const void* b) { Acc s; for (size_t z = 0; z < w.size(); z++) s.add(w[z], sy(LE((const u8*)b + 2 * z, 2))); return s.get(); }
  void mid(int i, int p, u64 v) { F a = rh(i) * c(c.UM), s; for (int k = p; k < 4; k++) s += KA(k) * TB[64 + k]; A += a * s * in(i); Y += a * tower(v >> 16 * p << 16 * p); }
  void zero(int i, int a, int e) { if (a < 64) fix(i, 0, a, min(e, 64)); if (e > 64) mid(i, max(a - 64, 0), 0); }
  void packs(int i, int o, F s, int u) { F x; for (int k = 0; k < 4; k++) x += c(u + k) * p8[k]; A += s * x * (o ? out(i) : in(i)); }
  /// In a string of 17 lanes a call from call c0 on: the weight of symbol n, and of the word of eight symbols from n on.
  F symbol(int c0, int n) const { return in(c0 + n / 68) * TB[n % 68]; }
  F word(int c0, int n) const { F x = in(c0 + n / 68) * part[n % 68]; return n % 68 > 60 ? x + in(c0 + n / 68 + 1) * rest[n % 68] : x; }
  V words(int c0, int n, int count, F k = ONE) const { V o(count); for (int i = 0; i < count; i++) o[i] = word(c0, n + 8 * i) * k; return o; }
  /// x maps to the sum of hw_i k x^(2^-(i mod 16)) over i = 4 .. 19.
  void hints(F k, Lin& map) const {
    static const vector<V> roots = [] { vector<V> r(16); for (int j = 0; j < 16; j++) for (int b = 0; b < 128; b++) r[j].push_back(frob(monomial(b), 128 - j)); return r; }();
    F im[128], h[16]; for (int i = 4; i < 20; i++) h[i & 15] = hw[i] * k;
    for (int b = 0; b < 128; b++) { Acc s; for (int j = 0; j < 16; j++) s.add(h[j], roots[j][b]); im[b] = s.get(); }
    map.set(im);
  }
};
struct Slot { virtual F value(const Record&) = 0; virtual ~Slot() {} };
struct VoidSlot : Slot { Frame f; VoidSlot(const MergeRecord& r, const Weights& c, const Layout& L) : f(r, c, L) {} F value(const Record&) override { return f.value(ZERO, ZERO); } };

struct GroupSlot : Slot {
  Frame f; const GroupType& y; const Tables& T; const ApprovalTable* table; V links, digest[7], nx, strata, ends, z; F special[2]; unique_ptr<GroupFold> fold; Lin hint;
  // the approval
  V nu, aLinks, aDigest[3], txid, aStrata, aEnds, m2, ports; unique_ptr<ApprovalFold> aFold; F group;
  GroupSlot(const MergeRecord& parent, const Weights& w, const Layout& L, const GroupType& y, const ApprovalTable* table) : f(parent, w, L), y(y), T(y.T), table(table), nx(16), strata(64) {
    auto& c = f.c; const int *c0 = y.c0, cb = y.cb, ng = T.g.size(), a = 72 + ng, DL = T.DL(); F l0 = c(c.LA), l1 = c(c.LA + 1), l2 = c(c.LA + 2), l3 = c(c.LA + 3), l4 = c(c.L4);
    for (int q = 0; q < 40; q++) {
      f.zero(q * cb + 1, 3, 4); if (a / 68 < cb - 1) f.zero(q * cb + cb - 2, a % 68, 68); f.zero(q * cb + cb - 1, a / 68 < cb - 1 ? 0 : a % 68, 64);
      for (int d = 0; d < 10; d++) links.push_back(f.link(d ? y.cp + 10 * q + d - 1 : q * cb + cb - 1, y.cp + 10 * q + d));
      int e = y.cp + 10 * q + 9; ends.push_back(f.rh(e)); f.packs(e, 1, ends[q], c.UL);
      f.A += c.lq[q] * f.in(c0[8] + q / 8) * (f.p8[q & 7] + f.TB[8 * (q & 7)]);
    }
    for (int i = 0; i < 21; i++) links.push_back(f.link(y.up(i / 3, i % 3), y.up(i / 3, i % 3 + 1)));
    for (int i = 0; i < 8; i++) {
      for (int h = y.lowest(i); h < (i < 7 ? 4 : 1); h++) f.mid(y.up(i, h), h > 2 ? 2 : 0, y.pad(i, h));
      if (i % 7) { int x = y.up(i, 0); f.packs(x, 0, f.rh(x), c.LX); f.packs(y.up(i - 1, 0), 1, f.rh(x), c.LX); }
      f.zero(c0[i + 1] - 1, y.nl[i] % 17 * 4, 64);
      if (i < 7) { digest[i] = f.fix(y.up(i, 3), 1, 0, 30); V w = f.fix(c0[i], 0, i ? 0 : 16, i ? 16 : 32); for (int k = 0; k < 16; k++) nx[k] += w[k]; }
    }
    F rt = f.rh(c0[8] - 1); f.packs(c0[8] - 1, 1, rt, c.UL);
    for (int k = 0; k < 4; k++) { f.A += f.word(c0[0], 8 * (4 + y.np + k)) * rt * c(c.UL + k); for (int i = 0; i < 64; i++) strata[i] += c(c.UL + k) * f.word(c0[7], 8 * (7 + 4 * i + k)); }
    V al(T.PC()), be(7648), aq(40), bj(64 * T.NB), lq(c.lq, c.lq + 40);
    auto put = [&](int at, const V& w, F k) { for (size_t i = 0; i < w.size(); i++) al[at + i] = w[i] * k; };
    al[33] = l0 * f.kY; put(1447, f.words(c0[0], 32, y.np), l0); put(1447 + y.np, f.words(c0[7], 0, 7), l0);
    V o2 = f.words(c0[2], 16, 316), o3 = f.words(c0[3], 16, 156), o4 = f.words(c0[4], 16, T.NP3()), o5 = f.words(c0[5], 16, 1624 + DL);
    put(1560, o2, l1); put(1876, o3, l2); put(2032, o4, l3); f.A += o2[63] * l0 + o3[31] * l1 + l2 * dot(o4.data(), MergeType::sumOver(T.m3(), 1, 64).data(), min<size_t>(64, o4.size()));
    for (int i = 0; i < 1664; i++) if (i < 21 || i > 60) al[T.PAL() + i] = l3 * o5[i < 1624 ? i : i - 1603];   // 40 entries of the row take the places of dropped ones
    for (int i = 0; i < 1624; i++) al[T.PT() + i] = l4 * o5[i];
    for (int i = 0; i < DL; i++) al[T.PS() + i] = l3 * o5[1624 + i], al[T.PU() + i] = l4 * o5[1624 + i];
    for (int l = 1; l < 26; l++) f.A += c(c.LT) * c.wb[31 + l] * (dot(c.uz, &o5[64 * l], l < 25 ? 64 : 24) + (l < 25 ? ZERO : dot(c.uz + 24, &o5[21], 40)));
    f.A += f.hw[20] * o5[63] + f.hw[21] * o5[62];
    static const int gate[24] = {0, 1, 2, 3, 15, 16, 17, 18, 19, 20, 21, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 22, 26, 27};   // the group proof's symbol behind four gates
    for (int i = 0; i < 96; i++) al[T.PW() + 4 * gate[i / 4] + i % 4] = l3 * f.kW * f.TP[EXTRA + i + 2 * (i >= 88)];
    special[0] = l3 * f.kW * f.TP[EXTRA + 88]; special[1] = special[0] + l3 * (sy(4) * o5[63] + sy(2) * o5[62]);
    for (int k = 0; k < 7008; k++) be[k] = f.symbol(c0[6], 16 + k);
    for (int k = 0; k < 640; k++) be[7008 + k] = f.word(c0[1], 16 + 8 * k);
    for (int i = 0; i < 1752; i++) z.push_back(be[4 * i + 3]);
    f.hints(DUt[0], hint);
    V d(cb + T.NB + 2), Bw(8 * T.NB + 1); F t72 = pow(f.r.t, 72), u[17], v[17];
    for (int k = 0; k < cb; k++) d[k] = f.r.LB[4 * k] + (k ? f.r.LB[4 * k - 1] * t72 : ZERO);
    for (int q = 0; q < 40; q++) aq[q] = lq[q] * f.r.LA[q];
    for (int j = 0; j < 64 + ng; j++) bj[j] = d[(8 + j) / 68] * f.TB[(8 + j) % 68];
    for (int j = 16; j < 64 + ng; j++) Bw[j / 8 + 1] += bj[j] * KA(j % 8);
    for (int r = 0; r < 9; r++) u[r] = f.part[8 * r], v[8 + r] = r ? f.part[8 * r - 4] : f.rest[64];
    fold = make_unique<GroupFold>(T, lq, al, be, &aq, &bj); Rows17 rows(Bw, u, v, d); fold->modulus = [rows](const V& x) { return rows.at(x.data(), x.size()); };
    if (y.pair) approval(t72);
  }
  void approval(F t72) {
    auto& c = f.c; const int *a0 = y.a0, n0 = y.n0, oq = y.oq; F cv = c(c.LA + 12), a3 = c(c.LA + 13); V al(1404), be(11520), D(177); aStrata.resize(64);
    for (int i = 0; i < 177; i++) { int k = (16 + i) / 68, j = y.cb + k; D[i] = (f.r.LB[4 * j] + (k ? f.r.LB[4 * j - 1] * t72 : ZERO)) * f.TB[(16 + i) % 68]; }
    F fixed, wide; for (int i = 0; i < 8; i++) fixed += cv * KA(i) * D[143 + i], wide += cv * KA(i) * D[135 + i];
    for (int e = 0; e < 26; e++) fixed += c(c.LA + 8 + e / 8) * KA(e % 8) * D[151 + e];
    for (int q = 0; q < 37; q++) {
      f.zero(n0 + 3 * q + 2, 57, 64);
      for (int d = 0; d < 4; d++) aLinks.push_back(f.link(d ? y.ap + 4 * q + d - 1 : n0 + 3 * q + 2, y.ap + 4 * q + d));
      int e = y.ap + 4 * q + 3; aEnds.push_back(f.rh(e)); f.packs(e, 1, aEnds[q], c.UL);
      for (int e = 0; e < 5; e++) nu.push_back(c.lq[q] * c(c.LA + 8 + e));
      F a = f.r.LA[q], b = a * c.lq[q]; f.A += b * fixed; al[1364 + q] = b * wide;
      for (int r = 0; r < 151; r++) be[256 * q + r] = a * D[r];
    }
    f.zero(a0[1] + 26, 42, 48); txid.resize(16);
    for (int i = 0; i < 3; i++) {
      int e = a0[i + 2] - 1; f.zero(e, y.alen[i + 1] % 136 / 2, 64); f.mid(e, 0, y.pad(i < 2 ? i + 1 : 7, -1)); f.mid(y.chain(i), 0, y.pad(i, 0));
      aDigest[i] = f.fix(y.chain(i), 1, 0, 30); V w = f.fix(a0[i], 0, 16 * !i, 16 + 16 * !i); for (int k = 0; k < 16; k++) txid[k] += w[k];
    }
    ports = f.words(a0[3], 0, 7);
    for (int k = 0; k < 7; k++) f.A += c(c.LA + 16 + k) * (ports[k] + f.word(y.c0[7], 8 * k));
    for (int k = 0; k < 4; k++) for (int i = 0; i < 64; i++) aStrata[i] += c(c.UL + k) * f.word(a0[3], 56 + 32 * i + 8 * k);
    for (int i = 0; i < 69; i++) for (int e = 0; e < 4; e++) { int n = 16 + 26 * i + 8 * e; be[256 * (40 + e) + i] = e < 3 ? f.word(a0[1], n) : f.symbol(a0[1], n) + KA(1) * f.symbol(a0[1], n + 1); }
    for (int i = 0; i < 101; i++) be[256 * 44 + i] = f.word(a0[2], 16 + 8 * i);
    f.A += a3 * be[256 * 44 + 31] + c(c.LA + 14) * f.kW * f.TP[EXTRA + 89];
    m2 = f.words(a0[1], oq, 151); al[15] = a3 * f.kY; for (int i = 0; i < 136; i++) al[1228 + i] = a3 * m2[i];
    group = f.rh(a0[0]) * c(c.UM); aFold = make_unique<ApprovalFold>(nu.data(), al, be, true);
  }
  F value(const Record& r_) override {
    auto& r = (const GroupRecord&)r_; const Stmt& x = *r.x; Group G(T, x, r.co); auto& c = f.c; F side[2], A = (*fold)(G), Y;
    Acc s; V X = Xt(G.th, ONE, 1752);
    for (int i = 0; i < 1752; i++) s.add(z[i], hint(X[i]));
    for (int q = 0; q < 40; q++) { for (int d = 0; d < 10; d++) side[G.place[q] >> d & 1] += links[10 * q + d]; s.add(ends[q], strata[G.place[q] >> 10]); }
    for (int i = 0; i < 21; i++) side[x.g() >> i % 3 & 1] += links[400 + i];
    F g = total(&G.c[64], 4) * phi(F(0x0101010101010101, 0x0101010101010101)); A += g * (G.WE[14] * special[0] + G.WE[24] * special[1]);
    for (int i = 0; i < 7; i++) Y += f.symbols(digest[i], &x.stub[60 * i]);
    Y += f.symbols(nx, x.at(Stmt::NX)) + dot(f.hw, G.rw, 4);
    if (y.pair) {
      Approval a(*table, x, r.ac); A += (*aFold)(a); const F* ze = &a.th[38]; F lp;
      for (int q = 0; q < 37; q++) { for (int d = 0; d < 4; d++) side[a.J[q] >> d & 1] += aLinks[4 * q + d]; s.add(aEnds[q], aStrata[a.J[q] >> 4]); }
      for (int i = 0; i < 3; i++) Y += f.symbols(aDigest[i], &x.approval[60 * i]);
      Y += f.symbols(txid, x.at(Stmt::TXID)) + group * tower(u64(x.g()) << 36);
      static const Lagrange four(4), seven(7); V l4 = four.at(a.th[50]), l7 = seven.at(a.th[50]);
      for (int k = 0; k < 4; k++) {
        for (int q = 0; q < 34; q++) { int j = conjugateOf(q); s.add(f.hw[24 + ((j - 8) & 15)] * m2[34 * k + q], table->fi[j](ze[3 * k + (q + 14) / 16])); }
        lp += ze[3 * k] * m2[136 + k] + ze[3 * k + 1] * m2[140 + k] + ze[3 * k + 2] * (m2[144 + k] + dot(&a.rho[7 * k], ports.data(), 7));
        s.add(l4[k], f.hw[22] * m2[136 + k] + f.hw[23] * m2[140 + k]);
      }
      s.add(lp, c(c.LP)); s.add(c(c.LA + 14), dot(l7.data(), &m2[144], 7));
    }
    s.add(side[0], f.t0); s.add(side[1], f.t1);
    return f.value(A + s.get(), Y);
  }
};
}
