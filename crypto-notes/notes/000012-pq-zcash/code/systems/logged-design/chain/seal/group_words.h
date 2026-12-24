// group_words.h: the public words of a group proof (Words.lean).
#pragma once
#include "bit_forms.h"
#include "group.h"
namespace seal {
/// The sum of c_a over the bits a of a 16-bit number.
struct Span16 {
  F t[2][256];
  explicit Span16(const F* c) { for (int h = 0; h < 2; h++) for (int b = 0; b < 8; b++) for (int i = 0; i < 1 << b; i++) t[h][(1 << b) + i] = t[h][i] + c[8 * h + b]; }
  F operator()(u32 n) const { return t[0][n & 255] + t[1][n >> 8]; }
};
inline const Span16 symbols(ZE.data()), points(WC.data());
inline bool trace(F a) { F t; for (int i = 0; i < 128; i++, a = square(a)) t += a; return t.bit(0); }
/// traces(z) has bit s equal to Tr(x^s z).
inline const Lin traces = [] { F im[128]; for (int i = 0; i < 128; i++) for (int s = 0; s < 128; s++) if (trace(F::x(i) * F::x(s))) im[i] += F::x(s); return Lin(im); }();
inline const Map tracesMany = [] { F im[128]; for (int i = 0; i < 128; i++) im[i] = traces(F::x(i)); return Map(im); }();
inline const BitForm duals(DUa.data(), 16), transposer = [] { F e[128]; for (int i = 0; i < 128; i++) e[i] = F::x(i); return BitForm(e, 128); }();
inline const Vec KA = [] { Vec k; for (int i = 0; i < 8; i++) k.push_back(ZE[16 * i]); return k; }();
/// The exponents of s^m are the powers 2^i with i inside m, bit by bit.
template <class Fn> void exponents(int m, Fn f) { for (int i = 0; i <= m; i++) if ((i & m) == i) f(1u << i); }
/// From coordinates on the X_j, j < 2^n, to coefficients, in place.
inline void toMonomial(F* a, int n) {
  Vec t(size_t(1) << n);
  for (int m = 0; m < n; m++) for (u32 o = 0, h = 1u << m; o < 1u << n; o += 2 * h) {
    memcpy((void*)t.data(), a + o + h, 16 * h); memset((void*)(a + o + h), 0, 16 * h);
    exponents(m, [&](u32 e) { for (u32 k = 0; k < h; k++) a[o + k + e] += t[k]; });
  }
}
/// Slot j < 64 holds, in its bit c, bit wide(j, c) of the seventeen wide rows; -1 if none.
inline int wide(int j, int c) { if (j == 62) return c == 48 ? 0 : -1; int i = 48 * (j - 16) + c - 16; return j >= 16 && j < 62 && c >= 16 && i > 0 && i < 2176 ? i : -1; }

struct GroupConstants {   // what depends on the tables only
  const Tables& T; Vec d0, d1, d2; Four empty, padded;
  explicit GroupConstants(const Tables& T) : T(T), d0(lagrangeDen(64)), d1(lagrangeDen(32)), d2(lagrangeDen(T.m3())), empty(fourOf(T.e0)), padded(empty) {
    u8 ones[128]; memset(ones, 255, 128); State s; Hash d = hashCalls(&s, 24, 0, ones, 128);   // the root of a subtree of pads
    for (int h = 1; h <= 19; h++) d = hashCalls(&s, 25, h, d.data(), 64, d.data(), 64);
    padded += fourOf(d.data());
  }
};
/// The first six coins in F, the places, and what all words read of them.
struct GroupCoins {
  const Tables& T; Vec M, a, c, S, aa, La, Lb, Lc; F r[3], xi, th, y[40]; u32 place[40];
  GroupCoins(const GroupConstants& K, const u8* co) : T(K.T), aa(T.nO) {
    auto words = [&](size_t n) { Vec v(n); phiMany(co, v.data(), n / 8 * 8); for (size_t i = n / 8 * 8; i < n; i++) v[i] = phi(F::load(co + 16 * i)); co += 16 * n; return v; };
    M = words(640); M.push_back(1); a = words(640); c = words(T.nv()); Vec u = words(5); r[0] = u[0], r[1] = u[1], r[2] = u[2], xi = u[3], th = u[4];
    for (auto& x : aa) x = symbols(le16(co)), co += 2;
    S = words(640); memcpy(place, co, 160); for (int q = 0; q < 40; q++) y[q] = points(place[q] & 65535);
    La = lagrange(K.d0, r[0]); Lb = lagrange(K.d1, r[1]); Lc = lagrange(K.d2, r[2]);
  }
  const F* gz() const { return &c[64]; }
  F dk(u32 q) const { return c[224 + q / 16] * c[68 + q % 16]; }
  F lam(u32 e) const { return c[128 + e % 64] * c[480 + e / 64]; }
  /// The weights of the wide rows.
  Vec wideWeights() const { Vec w{Lc[4 * T.be], xi}; for (int i = 0; i < 3; i++) { F p = xi; for (int e = 0; e < 5; e++) w.push_back(p *= r[i]); } return w; }
  Vec psi() const {
    Vec o; F z[3] = {Lb[0] * Lc[0], Lc[0] * La[0], La[0] * Lb[0]}; u32 n[3] = {63, 31, T.m3() + 1};
    for (int i = 0; i < 3; i++) { F p = power(r[i], 5); for (u32 k = 0; k < n[i]; k++, z[i] *= p) o.push_back(z[i]); }
    return o;
  }
};
/// a_i = a_i b_i
inline void times(Vec& a, const Vec& b) { size_t i = 0, n = a.size(); for (; i + 4 <= n; i += 4) store4(&a[i], mul4(load4(&a[i]), load4(&b[i]))); for (; i < n; i++) a[i] *= b[i]; }
/// The products f_1(z) .. f_k(z) over a list.
template <class L, class Fn, class... More> Vec products(const L& l, Fn f, More... more) {
  Vec a(l.size()); for (size_t i = 0; i < a.size(); i++) a[i] = f(l[i]);
  if constexpr (sizeof...(more) > 0) times(a, products(l, more...));
  return a;
}
/// The weights of equations, summed by what they multiply (Tables.aw).
struct Equations {
  F y0, word; Vec port, WE, local, cross, file;   // by port word, symbol, local pattern, cross pattern, closed epoch; word: on entry 1,620
  Equations(const GroupCoins& n, const Head& h) : port(113), WE(28), local(n.T.local.size()), cross(n.T.cross.size()), file(n.T.K) {
    const Tables& T = n.T; const Vec& c = n.c; F A0[8], A1[32], pu[33]; Vec aL(c.begin(), c.begin() + 64), L2(128 * T.be); times(aL, n.La);
    for (u32 k = 0; k < T.be; k++) {
      F s0[8], s1[8]; for (int a = 0; a < 64; a++) s0[T.cl[64 * k + a]] += c[a], s1[T.cl[64 * k + a]] += aL[a];
      scale(s0, s0, c[192 + k], 8); scale(s1, s1, c[192 + k], 8);
      for (int j = 0; j < 8; j++) { A0[j] += s0[j]; store4(A1 + 4 * j, add4(load4(A1 + 4 * j), mul4(spread4(s1[j]), load4(&n.Lc[4 * k])))); }
    }
    for (u32 k = 0; k < 4 * T.be; k++) scale(&L2[32 * k], n.Lb.data(), n.Lc[k], 32);
    h.pubs(pu);
    auto place = [&](auto& z) { return c[224 + z.q / 16]; }; auto plane = [&](auto& z) { return c[68 + z.q % 16]; };
    auto strip = [&](auto& z) { return A1[4 * (z.q / 512) + z.s]; }; auto row = [&](auto& z) { return n.Lb[z.i]; };
    auto low = [&](auto& z) { return c[128 + z.e % 64]; }; auto high = [&](auto& z) { return c[480 + z.e / 64]; };
    for (auto& z : T.C) y0 += A0[z.first / 512] * n.dk(z.first) * at(z.second, n.gz());
    for (F v : products(T.pub, low, high, [&](auto& z) { return pu[z.k]; })) y0 += v;
    for (F v : products(T.konst, low, high, [&](auto& z) { return z.k; })) y0 += v;
    Vec v = products(T.port, low, high); for (size_t i = 0; i < v.size(); i++) port[T.port[i].k] += v[i];
    v = products(T.T, place, plane, strip, row, [](auto& z) { return ZE[z.sh]; }); for (size_t i = 0; i < v.size(); i++) WE[T.T[i].y] += v[i];
    v = products(T.L, place, plane, strip, row); for (size_t i = 0; i < v.size(); i++) local[T.L[i].pat] += v[i];
    v = products(T.pairs, [&](auto& z) { return c[128 + z.first]; }, [&](auto& z) { return n.La[z.second]; });
    Vec profile(T.profiles.size() - 1); for (size_t k = 0; k < profile.size(); k++) for (u32 i = T.profiles[k]; i < T.profiles[k + 1]; i++) profile[k] += v[i];
    v = products(T.E, [&](auto& z) { return c[480 + z.block]; }, [&](auto& z) { return L2[z.row]; }, [&](auto& z) { return profile[z.profile]; });
    for (size_t i = 0; i < v.size(); i++) if (!T.E[i].byp || h.p() == 1) cross[T.E[i].pat] += v[i];
    F part[8]; for (int q = 0; q < 8; q++) part[q] = dot(n.La.data(), &ZE[16 * q], 16);
    for (F x : products(T.O, low, high, [&](auto& z) { return L2[z.row]; }, [&](auto& z) { return part[z.q]; })) word += x;
    v = products(T.runs, place, plane, [&](auto& z) { return c[192 + z.row / 128]; }, [&](auto& z) { return L2[z.row]; });
    v = products(T.P, [&](auto& z) { return v[z.run]; }, [&](auto& z) { return aL[z.a]; }); for (size_t i = 0; i < v.size(); i++) file[T.P[i].f] += v[i];
  }
};
/// The tops of closed epochs as forms on the four coins gz, less the top of the empty file: entry i of file f at start[f] + i.
struct FoldedTops {
  std::vector<Four> top; std::vector<u32> start;
  FoldedTops(const GroupConstants& K, const Records& R) {
    static const std::vector<Four> bytes = [] { std::vector<Four> t(64 * 256); for (int k = 0; k < 64; k++) for (int b = 0; b < 8; b++) for (int i = 0; i < 1 << b; i++) { Four f = t[256 * k + i]; f.add(8 * k + b); t[256 * k + (1 << b) + i] = f; } return t; }();
    for (u32 f = 0; f < R.e(); f++) {
      start.push_back(top.size());
      for (u32 i = 0; i < R.tops(f) && i < K.T.TN; i++) {
        F4 s = load4(K.empty.c); const u8* t = R.top(f, i); for (int k = 0; k < 64; k++) s = add4(s, load4(bytes[256 * k + t[k]].c));
        top.emplace_back(); store4(top.back().c, s);
      }
    }
    start.push_back(top.size());
  }
};
/// Words 0 .. 46 but 33, and all up to 1,446.
inline void rawHead(const Head& h, const u8* stub, F* w) {
  for (int i = 0; i < 7; i++) { u8 d[64] = {}; memcpy(d, stub + 60 * i, 60); memcpy((void*)(w + 4 * i), d, 64); }
  memcpy((void*)(w + W_NAME), h.b + Head::A, 32); memcpy((void*)(w + W_NX), h.b + Head::NX, 32); w[W_P] = w[W_Y0] = u64(h.p());
  memcpy((void*)(w + W_NF), h.b + Head::NF, 128); memcpy((void*)(w + W_PREV), h.b + Head::AP, 32);
  for (int k = 0; k < 3; k++) w[W_G + k] = u64(h.g() >> k & 1);
}
inline void rawWords(const Head& h, const u8* stub, const u32* place, F* w) {
  rawHead(h, stub, w);
  for (u32 q = 0; q < 40; q++) { for (int l = 0; l < 10; l++) w[W_PATH + 10 * q + l] = u64(place[q] >> l & 1); for (u32 j = 0; j < 25; j++) w[W_TOP + 25 * q + j] = u64(q + j == place[q] / 1024); }
}
/// Word 33 and the words from 1,447 up to the columns'.
inline void sumWords(const GroupConstants& K, const GroupCoins& n, const Head& h, const FoldedTops& tops, F* w) {
  const Tables& T = K.T; Equations q(n, h); const F* gz = n.gz();
  auto put = [&](u32 at, const Vec& v, u32 k) { std::copy(v.begin(), v.begin() + k, w + at); };
  w[W_Y0] = q.y0; put(W_PORT, q.port, 113); put(W_X1, Xt(n.r[0], 1, 9), 316); put(W_X2, Xt(n.r[1], 1, 8), 156); put(W_X3, Xt(n.r[2], 1, 10), T.NP3());
  for (u32 k = 0; k < 112; k++) w[T.PW() + k] = q.WE[k / 4] * gz[k % 4];
  Vec AL(1664); AL[1620] = q.word;
  for (size_t k = 0; k < T.local.size(); k++) { F g[4]; scale(g, gz, q.local[k], 4); for (auto& z : T.local[k]) AL[z.first] += at(z.second, g); }
  for (size_t k = 0; k < T.cross.size(); k++) if (!q.cross[k].zero()) for (auto& z : T.cross[k]) AL[z.first] += q.cross[k] * z.second;
  { Vec from(T.TN + 1); std::vector<Sum4> live(T.TN);   // from[i]: the weight of files whose pads start at i
    for (u32 f = 0; f < T.K; f++) {
      u32 k = f < h.e() ? tops.start[f + 1] - tops.start[f] : 1; from[std::min(k, T.TN)] += q.file[f];
      if (f < h.e()) { F4 v = spread4(q.file[f]); for (u32 i = 0; i < k; i++) live[i].add(v, load4(tops.top[tops.start[f] + i].c)); }
    }
    F pad = at(K.padded, gz), s; F4 g = load4(gz);
    for (u32 i = 0; i < T.TN; i++) { s += from[i]; Sum4 t; t.add(live[i].lanes(), g); AL[64 + i] += s * pad + t.total(); } }
  for (u32 k = 0; k < 1664; k++) w[T.PAL() + k] = AL[(k + 1600) % 1664];
  F rw[4]; for (u32 k = 0; k < 4 * T.be; k++) rw[k % 4] += n.Lc[k];
  for (u32 i = 0; i < 192; i++) { F t; for (int s = 0; s < 4; s++) if (RC[3 * s + i / 64] >> i % 64 & 1) t += rw[s]; w[T.PRC() + i] = t; }
  Vec X = Xt(n.th, 1, 11); put(T.PT(), X, 1792); put(T.PS(), n.psi(), T.DL()); scale(w + T.PU(), X.data(), n.xi, T.DL());
}
/// What the tests of all columns share. Bit i of coord[s] is coordinate i, on the basis X_i(theta), of the element whose traces are x^s.
struct ColumnCoins {
  F coord[128], top; Vec4 pick; F4 sequence[256]; bool ok;   // top: the coordinates of X_128(theta); sequence[n], lane t: the sum over a of du_a Tr(x^n La_(16 t + a))
  explicit ColumnCoins(const GroupCoins& n) {
    F rows[128], turned[128]; tracesMany(Xt(n.th, 1, 7).data(), rows, 128); if (!(ok = invertRows(rows, coord))) return;
    F t = traces(sb(n.th, 7)); for (int s = 0; s < 128; s++) if (t.bit(s)) top += coord[s];
    transposer.apply(BitForm::bits(coord, 128), turned); pick = BitForm::bits(turned, 128);
    for (int k = 0; k < 8; k++) {
      F z[16], o[128]; for (int i = 0; i < 16; i++) z[i] = traces(k & 1 ? n.La[16 * (k / 2) + i] * F(0x87) : n.La[16 * (k / 2) + i]);
      duals.apply(BitForm::bits(z, 16), o); for (int i = 0; i < 128; i++) ((F*)&sequence[128 * (k & 1) + i])[k / 2] = o[i];
    }
  }
  /// From the images of the basis X_i(theta) to those of the elements whose traces are x^s.
  void images(const F* onBasis, F* o) const { BitForm(onBasis, 128).apply(pick, o); }
};
/// The four sums of X_0 .. X_3 that weigh the quarters of a slot.
inline void quarters(const F* X, F* b) { b[0] = X[0] + X[1] + X[2] + X[3]; b[1] = X[0] + X[2]; b[2] = X[0] + X[1]; b[3] = X[0]; }

/// The words of the 40 columns, packed: word j of column q is symbols(small) + octet[j / 8] KA[j mod 8].
struct ColumnWords {
  u32 N; std::vector<u16> small; Vec octet; F mb[40]; bool ok = true;
  F word(u32 q, u32 j) const { return symbols(small[N * q + j]) + octet[N / 8 * q + j / 8] * KA[j % 8]; }
  void write(F* w) const { F4 lo = load4(&KA[0]), hi = load4(&KA[4]); for (u32 e = 0; e < 5 * N; e++) { F4 o = spread4(octet[e]); store4(w + 8 * e, mul4(o, lo)); store4(w + 8 * e + 4, mul4(o, hi)); } for (u32 k = 0; k < 40 * N; k++) w[k] += symbols(small[k]); }
  ColumnWords(const GroupCoins& n) : N(64 * n.T.NB), small(40 * N), octet(5 * N) {
    const Tables& T = n.T; ColumnCoins c(n); if (!(ok = c.ok)) return;
    // wideForm[3 (j - 16) + t - 1][s] = the sum over a of du_a Tr(x^s z), where bit 16 t + a of slot j holds z
    Vec sw = n.wideWeights(), held(141 * 16), wideForm(141 * 128);
    for (int j = 16; j < 63; j++) for (int b = 16; b < 64; b++) { int i = wide(j, b); if (i >= 0) held[48 * (j - 16) + b - 16] = sw[i / 128] * ZE[i % 128]; }
    tracesMany(held.data(), held.data(), held.size()); for (int k = 0; k < 141; k++) duals.apply(BitForm::bits(&held[16 * k], 16), &wideForm[128 * k]);
    // byte k of the weights of 64 groups, in the order in which unpacking returns them
    u32 blocks = (T.g.size() + 63) / 64; Vec cs = products(T.g, [&](u32 g) { return n.Lb[g % 32]; }, [&](u32 g) { return n.Lc[g / 32]; }); cs.resize(64 * blocks);
    Vec4 planes(16 * blocks); for (u32 i = 0; i < 64 * blocks; i++) for (int k = 0; k < 16; k++) ((u8*)&planes[16 * (i / 64) + k])[16 * (i / 8 % 4) + 8 * (i / 32 % 2) + i % 8] = ((u8*)&cs[i])[k];
    u32 E = (8 + T.ns() + 7) / 8 + 1 & ~1; Vec pw(640 * E), ph(640 * E);   // row e holds the powers e + 1 of the coins a
    for (u32 j = 0; j < 640; j += 4) { F4 a = load4(&n.a[j]), p = mul4(a, a); for (u32 e = 2; e < E; e++) p = mul4(p, a), store4(&pw[640 * e + j], p), store4(&ph[640 * e + j], halfSum(p)); }
    Vec sh(1024); std::copy(n.S.begin(), n.S.end(), sh.begin() + 384); toMonomial(sh.data(), 10);
    Vec4 quo(1024), tmp(1024), X(1024); auto lane = [](F4& v, u32 l) -> F& { return ((F*)&v)[l]; };
    for (u32 q0 = 0; q0 < 40; q0 += 4) {   // four columns side by side
      auto level = [&](int k) { F t[4]; for (int l = 0; l < 4; l++) t[l] = WT[n.place[q0 + l] >> k]; return load4(t); };
      X[0] = spread4(1); for (int k = 0; k < 10; k++) { F4 s = level(k); for (u32 i = 0; i < 1u << k && i + (1u << k) <= 640; i++) X[i + (1u << k)] = mul4(s, X[i]); }
      // the form P -> shift((P - P(y)) / (X - y)) on the powers of X, then on the X_j
      F4 y = X[1]; quo[0] = _mm512_setzero_si512(); Times4 by(y, mul4(y, spread4(F::x(64))));
      for (u32 k = 0; k < 640; k++) quo[k + 1] = add4(by(quo[k]), spread4(sh[1023 - k]));
      for (u32 k = 641; k < 1024; k++) quo[k] = _mm512_setzero_si512();
      for (int m = 9; m >= 0; m--) for (u32 o = 0, h = 1u << m; o + h <= 640; o += 2 * h) {
        u32 e[16], ne = 0, len = std::min(h, 641 - o - h); exponents(m, [&](u32 x) { e[ne++] = x; });
        for (u32 k = 0; k < len; k++) { F4 t = quo[o + k + e[0]]; for (u32 i = 1; i < ne; i++) t = add4(t, quo[o + k + e[i]]); tmp[k] = t; }
        std::copy(tmp.begin(), tmp.begin() + len, quo.begin() + o + h);
      }
      Sum4 a, b; for (u32 j = 0; j <= 640; j++) a.add(spread4(n.M[j]), X[j]), b.add(spread4(n.M[j]), quo[j]);
      F4 m = X[512], Mx = a.lanes(), Mq = b.lanes(); for (int i = 0; i < 128; i++) if (c.top.bit(i)) m = add4(m, X[4 * i]);
      for (u32 l = 0; l < 4; l++) { if (lane(Mx, l).zero()) { ok = false; return; } mb[q0 + l] = octet[N / 8 * (q0 + l) + 1] = lane(m, l) * lane(Mq, l) * inverse(lane(Mx, l)); }
      F4 factor = load4(mb + q0); for (u32 j = 0; j < 640; j++) { Sum4 t; t.add(factor, X[j]); t.add(m, quo[j]); quo[j] = t.lanes(); tmp[j] = halfSum(quo[j]); }
      for (u32 e = 2; e < E; e += 2) {
        Sum3 s, t; const F *p = &pw[640 * e], *h = &ph[640 * e];
        for (u32 j = 0; j < 640; j++) s.add(spread4(p[j]), spread4(h[j]), quo[j], tmp[j]), t.add(spread4(p[640 + j]), spread4(h[640 + j]), quo[j], tmp[j]);
        F4 u = s.lanes(), v = t.lanes(); for (u32 l = 0; l < 4; l++) octet[N / 8 * (q0 + l) + e] = lane(u, l), octet[N / 8 * (q0 + l) + e + 1] = lane(v, l);
      }
      F4 part[4] = {add4(add4(X[0], X[1]), add4(X[2], X[3])), add4(X[0], X[2]), add4(X[0], X[1]), X[0]}, C[128], h[256], z[128], w[48];
      for (u32 l = 0; l < 4; l++) { F x[128], o[128]; for (int i = 0; i < 128; i++) x[i] = lane(X[4 * i], l); c.images(x, o); for (int i = 0; i < 128; i++) lane(C[i], l) = o[i]; }
      for (int i = 0; i < 256; i++) { Sum4 t; for (int k = 0; k < 4; k++) t.add(part[k], spread4(lane(c.sequence[i], k))); h[i] = t.lanes(); }
      hankel(h, C, 128, z); phiInvMany(z, (F*)z, 512);
      for (int j = 0; j < 47; j++) {
        Sum4 t; for (int k = 0; k < 3; k++) { Sum4 s; const F* f = &wideForm[128 * (3 * j + k)]; for (int i = 0; i < 128; i++) s.add(spread4(f[i]), C[i]); t.add(part[k + 1], s.lanes()); }
        w[j] = t.lanes();
      }
      w[47] = m; phiInvMany(w, (F*)w, 192);
      for (u32 l = 0; l < 4; l++) {
        u16* r = &small[N * (q0 + l)]; r[8] = lane(w[47], l).lo(); for (int j = 0; j < 47; j++) r[16 + j] = lane(w[j], l).lo();
        F im[128]; for (int i = 0; i < 128; i++) im[i] = lane(z[i], l);
        BitForm Z(im, 128);
        for (u32 i = 0; i < blocks; i++) {
          F4 lo = _mm512_setzero_si512(), hi = lo;
          for (int k = 0; k < 16; k++) lo = add4(lo, _mm512_gf2p8affine_epi64_epi8(planes[16 * i + k], _mm512_set1_epi64(Z.m[16 * k]), 0)), hi = add4(hi, _mm512_gf2p8affine_epi64_epi8(planes[16 * i + k], _mm512_set1_epi64(Z.m[16 * k + 1]), 0));
          _mm512_storeu_si512(r + 64 + 64 * i, _mm512_unpacklo_epi8(lo, hi)); _mm512_storeu_si512(r + 96 + 64 * i, _mm512_unpackhi_epi8(lo, hi));
        }
        Vec t(T.nO + 7 & ~7); scale(t.data(), n.aa.data(), lane(m, l), T.nO); phiInvMany(t.data(), t.data(), t.size()); for (u32 k = 0; k < T.nO; k++) r[64 + k] ^= t[k].lo();
      }
    }
  }
};
/// o_k = the sum over q of c_q X_k(y_q), k < n
inline void pointSums(const F* y, const F* c, u32 points_, u32 n, F* o) {
  Vec lo(128 * points_), hi(64 * points_);
  for (u32 q = 0; q < points_; q++) { Vec a = Xt(y[q], 1, 7), b = Xt(sb(y[q], 7), c[q], lg((n + 127) / 128)); std::copy(a.begin(), a.end(), &lo[128 * q]); std::copy(b.begin(), b.end(), &hi[64 * q]); }
  for (u32 k = 0; k < n; k += 4) { Sum4 s; for (u32 q = 0; q < points_; q++) s.add(spread4(hi[64 * q + k / 128]), load4(&lo[128 * q + k % 128])); F t[4]; store4(t, s.lanes()); memcpy((void*)(o + k), t, 16 * std::min(4u, n - k)); }
}
/// The late words: they join the last message, and the first, to the tests of the columns.
inline void lateWords(const F* y, const F* mb, const F* nu, F* w) { F c[40]; pointSums(y, nu, 40, 7008, w); for (int q = 0; q < 40; q++) c[q] = nu[q] * mb[q]; pointSums(y, c, 40, 640, w + 7008); }
}
