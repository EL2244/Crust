// approval.h: Check of an approval proof as a program, its table, words and calls (ApprovalReference.lean, ApprovalTable.lean, Appr.lean).
#pragma once
#include "group_words.h"
namespace seal {
/// Calls from the first on: column q at 7q (three calls, four nodes), then the roots, the chain and the two messages.
enum : u32 { A_ROOTS = 259, A_C1 = 290, A_M2 = 291, A_C2 = 336, A_M3 = 337, A_C3 = 350, A_CALLS = 351 };
enum : u32 { V_M = 12, V_G = 14, V_CONST = 15, V_PATH = 16, V_TOP = 164, V_RHO = 1200, V_DE = 1228, V_POINT = 1364, V_WORDS = 1404, V_LATE = 11520, A_WIRE = 30298 };

/// Appends the rows of an approval proof whose calls start at c. The group's roots start at call g. Late word (q, r) has place base + 256 q + r.
inline void approvalProgram(Rows& R, u32 c, u32 g, u32 base) {
  Program& P = R.P; P.fw = P.W.size(); R.fresh(); using Ps = std::vector<std::pair<u32, u32>>;
  auto pack = [&](u32 s, u32 r, u32 n) { std::vector<std::pair<u32, F>> ls; for (u32 j = 0; j < n; j++) ls.push_back({R.sym(s, r + j), KA[j]}); return P.sum(0, {}, ls); };
  auto m2 = [&](u32 i, u32 m = NOL) { return R.data(m == NOL ? R.tower : m, c + A_M2, 2 + i); };
  for (u32 q = 0; q < 37; q++) {
    u32 s = c + 7 * q; for (u32 e = 0; e < 4; e++) P.row(pack(s, 151 + 8 * e, e < 3 ? 8 : 2));
    u32 a = pack(s, 143, 8), b = pack(s, 135, 8); P.row(P.sum(0, {a}, {}, {{R.word(V_POINT + q), b}}));
  }
  for (u32 q = 0; q < 37; q++) {
    P.row(R.view(R.mask([](int b) { return b >= 16 && b < 64; }), laneOf(c + 7 * q, 48), {}));
    for (u32 l = 0; l < 4; l++) R.step(c + 7 * q + 2 + l, V_PATH + 4 * q + l);
  }
  for (u32 q = 0; q < 37; q++) R.root(c + 7 * q + 6, c + A_ROOTS, q, V_TOP + 28 * q, 28);
  R.equal({R.view(R.identity, {inLane(c + A_C1, 16)}, {}), R.word(V_G)}, frameLane(30, 1ULL << 32));
  for (u32 k = 0; k < 2; k++) R.equal({R.data(R.identity, c + A_C1, 2 + k), R.word(V_M + k)});
  R.digest(c + A_C1, 0); R.digest(c + A_C2, 4); R.digest(c + A_C3, 8);
  P.row(R.data(R.map([](int b) { return b >= 32 ? F::x(b - 32) : F(); }), c + A_M2, 226));
  u32 conj[16]; for (int j = 0; j < 16; j++) conj[j] = R.map([&](int b) { return frob(ZE[b], j); });
  for (u32 s = 0; s < 4; s++) {
    u32 o = 225 + 34 * s; R.equal({m2(361 + s), m2(o), m2(o + 1, conj[8])});
    std::vector<u32> a{m2(365 + s)}, b{m2(369 + s)}; for (u32 j = 0; j < 16; j++) a.push_back(m2(o + 2 + j, conj[j])), b.push_back(m2(o + 18 + j, conj[j]));
    R.equal(a); Ps ps; for (u32 i = 0; i < 7; i++) ps.push_back({R.data(R.tower, c + A_ROOTS, i), R.word(V_RHO + 7 * s + i)});
    P.row(P.sum(0, b, {}, ps));
  }
  { Ps ps; for (u32 i = 0; i < 136; i++) ps.push_back({R.word(V_DE + i), m2(225 + i)});
    P.row(P.sum(0, {R.data(R.tower, c + A_M3, 33), R.word(V_CONST)}, {}, ps)); }
  for (u32 z = 0; z < 7; z++) {   // the product of two interpolated values, with the four values of the first as pivots
    Vec L = lagrange(lagrangeDen(4), wt(z)); std::vector<std::pair<u32, F>> f; Ps ps;
    for (u32 i = 0; i < 4; i++) if (!L[i].zero()) { f.clear(); for (u32 j = 0; j < 4; j++) if (!L[j].zero()) f.push_back({m2(365 + j), L[i] * L[j]}); ps.push_back({m2(361 + i), P.sum(0, {}, f)}); }
    P.row(P.sum(0, {m2(369 + z)}, {}, ps));
  }
  { Ps ps;
    for (u32 q = 0; q < 37; q++) for (u32 r = 0; r < 151; r++) { u32 w = R.word(256 * q + r, LATE); ps.push_back({w, R.sym(c + 7 * q, r)}); P.places.push_back({w, base + 256 * q + r}); }
    for (u32 e = 0; e < 5; e++) for (u32 i = 0; i < (e < 4 ? 69u : 101u); i++)
      ps.push_back({R.word(256 * (40 + e) + i, LATE), e < 4 ? pack(c + A_M2, 26 * i + 8 * e, e < 3 ? 8 : 2) : R.data(R.tower, c + A_M3, 2 + i)});
    P.row(P.sum(0, {}, {}, ps)); }
  for (u32 q = 0; q < 37; q++) { R.framed(c + 7 * q, 49, 28, 0); for (u32 l = 1; l <= 4; l++) R.framed(c + 7 * q + 2 + l, 16, 29, l); }
  R.framed(c + A_ROOTS, 526, 31, ROOTS); R.capacities(c + A_C1, 0); R.chained(c + A_C1, 8, c + A_ROOTS + 30); R.copied(g, c + A_ROOTS, 0, 14);
  for (u32 i = 0; i < 2; i++) {
    u32 s = c + (i ? A_M3 : A_M2), e = c + (i ? A_C3 : A_C2);
    R.framed(s, i ? 206 : 756, 31, MESSAGE + i + 2); R.copied(s, c + A_C1, 4, 4); R.framed(e, 16, 30, u64(i + 2) << 32); R.chained(e, 0, s - 1); R.chained(e, 8, e - 1);
  }
  P.ncall = c + A_CALLS;
}

/// The relation as forms over GF(256): three AES blocks under one key and seven under another. Variables: 2,112 boxes, 64 key bytes, the constant.
struct ApprovalTable {
  using Form = std::vector<std::pair<u32, u8>>;
  std::vector<Form> forms;   // the inputs of the boxes, then 16 output bytes for each of 28 groups
  static Form add(const Form& a, const Form& b) {
    std::map<u32, u8> m(a.begin(), a.end()); for (auto t : b) m[t.first] ^= t.second;
    Form r; for (auto t : m) if (t.second) r.push_back(t); return r;
  }
  static Form twice(Form a) { for (auto& t : a) t.second = t.second << 1 ^ (t.second >> 7) * 0x1b; return a; }
  ApprovalTable() : forms(2112) {
    std::map<Form, u32> shared;
    auto box = [&](const Form& x, int g) -> Form {   // gate g, or the next by first use; the last such box takes the place of the dropped box 571
      if (g == 571) return {};
      u32 u = g >= 0 ? g : shared.emplace(x, 1920 + shared.size()).first->second; if (u == 2112) u = 571;
      forms[u] = x; return {{u, 1}, {2176, 0x63}};
    };
    std::vector<Form> keys[2], out[10];
    for (int k = 0; k < 2; k++) for (u32 i = 0; i < 240; i++) {
      auto& w = keys[k]; if (i < 32) { w.push_back({{2112 + 32 * k + i, 1}}); continue; }
      Form t = w[i % 32 < 4 ? i - i % 4 - 4 + (i + 1) % 4 : i - 4]; if (i % 16 < 4) t = box(t, -1);
      if (i % 32 == 0) t = add(t, {{2176, u8(1 << (i / 32 - 1))}});
      w.push_back(add(t, w[i - 32]));
    }
    for (int q = 0; q < 10; q++) {
      auto& w = keys[q >= 3]; int j = q < 3 ? q : q - 3; auto& s = out[q];
      for (int i = 0; i < 16; i++) s.push_back(i % 4 == 0 && j >> (i / 4) & 1 ? add(w[i], {{2176, 1}}) : w[i]);
      for (int r = 1; r < 15; r++) {
        Form b[16]; for (int i = 0; i < 16; i++) b[i] = box(s[i], r < 3 ? -1 : 192 * q + 16 * (r - 3) + i);
        for (int i = 0; i < 16; i++) {
          auto t = [&](int e) { return b[5 * (i - i % 4 + (i + e) % 4) % 16]; };
          s[i] = add(w[16 * r + i], r == 14 ? t(0) : add(twice(add(t(0), t(1))), add(t(1), add(t(2), t(3)))));
        }
      }
    }
    for (int n = 0; n < 448; n++) { int i = n / 16; forms.push_back(n % 64 == 63 ? Form{} : out[i % 4 ? i % 4 - 1 : 3 + i / 4][n % 16]); }
  }
  /// Group i belongs to word i / 4 of rk, and is multiplied by this word of the matrix.
  static u32 matrixWord(u32 i) { return i % 4 ? i % 4 - 1 + i / 4 : NOL; }
  Bytes bytes() const {
    std::vector<u32> w(10); w[7] = 2112; w[8] = 2176;
    for (auto& f : forms) { w.push_back(f.size()); for (auto t : f) w.push_back(256 * t.first + t.second); }
    for (u32 i = 0; i < 28; i++) w.push_back(i / 4);
    for (u32 i = 0; i < 28; i++) w.push_back(matrixWord(i));
    return Bytes((u8*)w.data(), (u8*)(w.data() + w.size()));
  }
};
struct ApprovalConstants {
  ApprovalTable T; F mu[9], CC, Y1, Y41, AL[16], GA[16]; Vec d67, fixed; std::vector<Lin> root;   // root[j] undoes j squarings
  F unit[128][16], ze[16], ze8[16]; std::vector<u32> start, term;   // variable v stands in the forms term[start[v] ..), as 2560 (coefficient - 1) + form
  explicit ApprovalConstants(const u8* hm) : CC(inverse(sy(0x21))), Y1(ZE[8]), Y41(ZE[64] * inverse(ZE[8])), d67(lagrangeDen(67)) {
    for (int i = 0; i < 9; i++) mu[i] = phi(F::load(hm + 16 * i));
    for (int j = 0; j < 16; j++) root.push_back(frobMap(128 - j));
    F la[8]; auto r = [](u32 v, int k) { return (v << k | v >> (8 - k)) & 255; };
    for (int j = 0; j < 8; j++) for (u32 v = 1; v < 256; v++) la[j] += sy(r(v, 1) ^ r(v, 3) ^ r(v, 6)) * frob(inverse(sy(v)), j);
    for (int j = 0; j < 16; j++) { F c = frob(CC, j % 8); AL[j] = root[j](c * (frob(la[(j + 1) % 8], 7) + Y1 * square(la[(j + 7) % 8]))); GA[j] = root[j](c * Y1 * la[j % 8]); }
    for (int i = 0; i < 128; i++) for (int j = 0; j < 16; j++) unit[i][j] = root[j](F::x(i));
    for (int p = 0; p < 16; p++) ze[p] = ZE[8 * p], ze8[p] = root[8](ze[p]);
    std::vector<std::vector<u32>> by(2176); fixed.resize(2560);
    for (u32 f = 0; f < 2560; f++) for (auto t : T.forms[f]) if (t.first == 2176) fixed[f] = sy(t.second); else need(t.second < 4), by[t.first].push_back(2560 * (t.second - 1) + f);
    for (auto& l : by) start.push_back(term.size()), term.insert(term.end(), l.begin(), l.end());
    start.push_back(term.size());
  }
};
inline int conjugate(int q) { return q < 2 ? 8 * q : (q - 2) % 16; }
/// From weights on blocks of 32 points to weights on the points, at x.
inline Vec spreadBlocks(F x, Vec v) {
  static const Vec even = [] { Vec t(1076); for (u32 j = 0; j < 1076; j++) t[j] = WT[2 * j]; return t; }();
  F s[5]; for (int k = 0; k < 5; k++, x = square(x) + x) s[k] = x;
  size_t n = v.size(); Vec o(32 * n + 8); v.resize(32 * n + 8);
  for (int k = 5; k--; n *= 2, v.swap(o)) for (size_t j = 0; j < n; j += 4) {
    F4 a = load4(&v[j]), c = mul4(a, add4(spread4(s[k]), load4(&even[j]))); a = add4(a, c);
    store4(&o[2 * j], _mm512_permutex2var_epi64(a, _mm512_setr_epi64(0, 1, 8, 9, 2, 3, 10, 11), c));
    store4(&o[2 * j + 4], _mm512_permutex2var_epi64(a, _mm512_setr_epi64(4, 5, 12, 13, 6, 7, 14, 15), c));
  }
  v.resize(n); return v;
}
/// What the words of an approval are made of: the weights of 68 rows of cells, of 67 quotient rows by point, and the places.
struct ApprovalCoins {
  u32 J[37]; F rho[28], de[136], constant, cell[2176], qw[268], Nr[4][32], gw[604];
  ApprovalCoins(const ApprovalConstants& K, const u8* ac, bool symbolWords = true) {
    F th[51], r[4], Z[4], *ep = th + 4; for (int i = 0; i < 51; i++) th[i] = phi(F::load(ac + 416 + 16 * i));
    u8 a[64]; for (int i = 0; i < 64; i++) a[i] = i;
    for (int i = 0; i < 37; i++) swaps(a, i, le32(ac + 1232 + 6 * i)), J[i] = 16 * a[i] + ac[1236 + 6 * i] % 16;
    std::sort(J, J + 37); Vec La(2144);
    for (int i = 0; i < 136; i++) de[i] = ep[i % 34] * K.root[conjugate(i % 34)](th[i / 34]);
    for (int s = 0; s < 4; s++) {
      F x = phi(F::load(ac + 352 + 16 * s)), t = trB(x); r[s] = x + sy((phiInv(t + frob(t, 16)).lo() ^ (s + 1)) % 8) * K.Y41;
      F y = sb(r[s], 5); Z[s] = 1; for (int b = 0; b < 67; b++) Z[s] *= y + points(b);
      Vec l = lagrange(K.d67, y); scale(l.data(), l.data(), th[s], 67); l = spreadBlocks(r[s], l); for (int i = 0; i < 2144; i++) La[i] += l[i];
      F p = square(Z[s]); for (int i = 0; i < 7; i++, p *= r[s]) rho[7 * s + i] = p;
      Vec u = lagrange(K.d67, y + points(128)); F k = Z[s] * de[34 * s + 18]; for (int i = 0; i < 67; i++) qw[4 * i + s] = u[i] * k;
      Vec n = Xt(r[s], 1, 5); std::copy(n.begin(), n.end(), Nr[s]);
    }
    F im1[128], im2[128], k[16]; for (int j = 0; j < 16; j++) k[j] = ep[2 + j] * K.AL[j] + ep[18 + j] * K.GA[j];
    F e2[4] = {K.CC * ep[0], K.CC * ep[1], K.CC * ep[25], K.CC * ep[33]};
    for (int i = 0; i < 128; i++) { const F* v = K.unit[i]; F t[4] = {v[0], v[8], v[7], v[15]}; im1[i] = dot(k, v, 16); im2[i] = dot(e2, t, 4); }
    Vec g(2176), y(3 * 2560);   // the weights of variables; of forms, times 1, 2 and 3
    Map{im1}(La.data(), g.data(), 2112); Map{im2}(La.data(), y.data(), 2112);
    for (u32 i = 0; i < 28; i++) {
      F z; for (int s = 0; s < 4; s++) z += th[s] * rho[7 * s + i / 4];
      z *= K.CC; if (i % 4) z *= K.mu[ApprovalTable::matrixWord(i)];
      F4 a = spread4(ep[18] * z), b = spread4(ep[26] * K.root[8](z));
      for (int p = 0; p < 16; p += 4) { Sum4 t; t.add(a, load4(K.ze + p)); t.add(b, load4(K.ze8 + p)); store4(&y[2112 + 16 * i + p], t.lanes()); }
    }
    scale(&y[2560], &y[0], ZE[1], 2560); for (int i = 0; i < 2560; i += 4) store4(&y[5120 + i], add4(load4(&y[i]), load4(&y[2560 + i])));
    for (u32 v = 0; v < 2176; v++) { F t = g[v]; for (u32 i = K.start[v]; i < K.start[v + 1]; i++) t += y[K.term[i]]; g[v] = t; }
    constant = K.Y1 * dot(y.data(), K.fixed.data(), 2560);
    for (int i = 0; i < 1088; i++) cell[i] = g[2 * i];
    scale(cell, cell, K.Y1 + sy(0x21), 1088); for (int i = 0; i < 1088; i++) cell[i] += g[2 * i + 1];
    for (int c = 0; c < 32; c++) { F v[16]; for (int j = 0; j < 16; j++) v[j] = K.root[j](La[2112 + c]); for (int q = 0; q < 34; q++) cell[1088 + 32 * q + c] = ep[q] * v[conjugate(q)]; }
    if (!symbolWords) return;
    u8 ga[400] = {}; memcpy(ga, ac, 352);   // eight symbols in a row are one word of the tower basis
    for (int i = 0; i < 604; i++) gw[i] = i % 4 < 3 ? phi(F::load(ga + 2 * (8 * (i % 4) + i / 4))) : phi(F(u64(le32(ga + 2 * (24 + i / 4)))));
  }
  F point(u32 q) const { return points(J[q] + 32); }
  /// The words that do not read the weights of rows: the first 16, and all.
  void head(const u8* stub, const u8* m, u32 g, F* w) const {
    for (int i = 0; i < 3; i++) { u8 d[64] = {}; memcpy(d, stub + 60 * i, 60); memcpy((void*)(w + 4 * i), d, 64); }
    memcpy((void*)(w + V_M), m, 32); w[V_G] = u64(g) << 36; w[V_CONST] = constant;
  }
  void words(const u8* stub, const u8* m, u32 g, F* w) const {
    head(stub, m, g, w);
    for (u32 q = 0; q < 37; q++) { for (int l = 0; l < 4; l++) w[V_PATH + 4 * q + l] = u64(J[q] >> l & 1); for (u32 j = 0; j < 28; j++) w[V_TOP + 28 * q + j] = u64(J[q] / 16 == q + j); w[V_POINT + q] = points((J[q] + 32) / 32); }
    std::copy(rho, rho + 28, w + V_RHO); std::copy(de, de + 136, w + V_DE);
  }
  /// The weights of the 135 rows of column q.
  void rows(u32 q, F* o) const {
    Vec z = spreadBlocks(point(q), {F(1)}); F n[4]; for (int s = 0; s < 4; s++) n[s] = dot(z.data(), Nr[s], 32);
    for (int r = 0; r < 68; r++) o[r] = dot(cell + 32 * r, z.data(), 32);
    for (int r = 0; r < 67; r++) o[68 + r] = dot(qw + 4 * r, n, 4);
  }
  /// nu_j weighs the approval's row j.
  void late(const F* nu, F* w) const {
    F y[37], c[37];
    for (u32 q = 0; q < 37; q++) { F* o = w + 256 * q; y[q] = point(q); rows(q, o); for (int r = 0; r < 151; r++) o[r] = o[r] * nu[5 * q + 4] + dot(nu + 5 * q, gw + 4 * r, 4); }
    for (int e = 0; e < 5; e++) { for (int q = 0; q < 37; q++) c[q] = nu[5 * q + e]; pointSums(y, c, 37, 101, w + 256 * (40 + e)); }
  }
  /// The calls of a packed body (less rk): what the wire leaves out is filled in from the tests that fix it.
  void calls(const u8* w, const u8* rk, const u8* m, u32 g, State* In) const {
    alignas(16) u8 m2[6016] = {}, m3[1616], roots[4096], key[64]; bool open[64] = {};
    auto take = [&](void* o, size_t n) { memcpy(o, w, n); w += n; };
    take(key, 32); memcpy(key + 32, m, 32); take(m2, 3588); F *part = (F*)m2 + 225, e[4], f[4], h[7], sum = constant;
    for (int s = 0; s < 4; s++) {
      F* p = part + 34 * s; take(p, 288); take(p + 19, 240); F v[3];
      for (int q = 0; q < 34; q++) v[(q + 14) / 16] += frob(phi(p[q]), conjugate(q));
      FORGE(forge::value(v[0]), forge::value(v[1])); e[s] = v[0]; f[s] = v[1]; h[s] = e[s] * f[s]; FORGE(forge::value(h[s]));
      v[2] += h[s]; for (int i = 0; i < 7; i++) v[2] += rho[7 * s + i] * phi(F::load(rk + 16 * i));
      FORGE(forge::value(v[2])); p[18] = phiInv(v[2]); for (int q = 0; q < 34; q++) sum += de[34 * s + q] * phi(p[q]);
    }
    static const Vec d4 = lagrangeDen(4);
    for (int z = 4; z < 7; z++) { Vec L = lagrange(d4, wt(z)); h[z] = dot(L.data(), e, 4) * dot(L.data(), f, 4); }
    for (int z = 0; z < 7; z++) { part[144 + z] = phiInv(h[z]); if (z < 4) part[136 + z] = phiInv(e[z]), part[140 + z] = phiInv(f[z]); }
    FORGE(forge::value(sum)); take(m3, 496); phiInv(sum).store(m3 + 496); take(m3 + 512, 1104);
    F V[101], Rm[4][69]; for (int i = 0; i < 101; i++) V[i] = phi(F::load(m3 + 16 * i));
    for (int i = 0; i < 69; i++) for (int k = 0; k < 4; k++) Rm[k][i] = phi(k < 3 ? F::load(m2 + 52 * i + 16 * k) : F(u64(le32(m2 + 52 * i + 48))));
    for (u32 q = 0; q < 37; q++) {
      u8 col[400] = {}; take(col, 318); F s[151], wr[135]; Vec N = Xt(point(q), 1, 7); rows(q, wr);
      for (int r = 0; r < 143; r++) s[r] = symbols(le16(col + 32 + 2 * r));
      F mask = dot(s, wr, 135) + N[32] * phi(F::load(col + 302)) + dot(V, N.data(), 101); FORGE(forge::value(mask)); phiInv(mask).store(col + 318);
      for (int r = 143; r < 151; r++) s[r] = symbols(le16(col + 32 + 2 * r));
      for (int k = 0; k < 4; k++) { F t = dot(Rm[k], N.data(), 69); for (int r = 0; r < 151; r++) t += s[r] * gw[4 * r + k]; t = phiInv(t); memcpy(col + 334 + 16 * k, &t, k < 3 ? 16 : 4); }
      Hash y = climbCalls(In + 7 * q + 3, hashCalls(In + 7 * q, 28, 0, col, 386), J[q], w, 4); w += 256;
      memcpy(roots + 64 * (J[q] / 16), y.data(), 64); open[J[q] / 16] = true;
    }
    for (int s = 0; s < 64; s++) if (!open[s]) take(roots + 64 * s, 64);
    Hash c = hashCalls(In + A_ROOTS, 31, ROOTS, rk, 112, roots, 4096);
    c = hashCalls(In + A_C1, 30, (u64(g) << 36) + (1ULL << 32), key, 64, c.data(), 64);
    Hash y = hashCalls(In + A_M2, 31, MESSAGE + 2, m, 32, m2, 6016); c = hashCalls(In + A_C2, 30, 2ULL << 32, c.data(), 64, y.data(), 64);
    y = hashCalls(In + A_M3, 31, MESSAGE + 3, m, 32, m3, 1616); hashCalls(In + A_C3, 30, 3ULL << 32, c.data(), 64, y.data(), 64);
  }
};
}
