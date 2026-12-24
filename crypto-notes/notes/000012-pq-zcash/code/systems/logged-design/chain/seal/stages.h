// stages.h: the weights of the eight stages through the permutation (Kec.lean, and Sg, tower, ev1 in Back.lean), and their verifier.
#pragma once
#include "levels_verify.h"
#include "seal.h"
namespace seal {
/// a + the sum over taps (dx, dz) of the parity at (x + dx, z + dz); entry 64 (x + 5y) + z
inline Vec convolve(const std::vector<std::pair<int, int>>& taps, Vec a) {
  Vec P(640), Q(320);   // each column twice, so that a shift needs no wrap
  for (int i = 0; i < 320; i++) P[i / 64 * 128 + i % 64] = P[i / 64 * 128 + 64 + i % 64] = a[i] + a[i + 320] + a[i + 640] + a[i + 960] + a[i + 1280];
  for (int x = 0; x < 5; x++) for (auto t : taps) for (int z = 0; z < 64; z += 4)
    store4(&Q[64 * x + z], add4(load4(&Q[64 * x + z]), load4(&P[128 * ((x + t.first) % 5) + z + t.second])));
  for (int i = 0; i < 1600; i++) a[i] += Q[i % 320];
  return a;
}
/// the transposes of L = pi rho theta and of its inverse
inline Vec LT(const Vec& a) {
  Vec b(1600);
  for (int i = 0; i < 1600; i++) b[i] = a[64 * (i / 320 + 5 * ((2 * (i / 64 % 5) + 3 * (i / 320)) % 5)) + (i + RO[i / 64]) % 64];
  return convolve({{1, 0}, {4, 1}}, b);
}
inline Vec LinvT(const Vec& a) {
  static const auto taps = [] { std::vector<std::pair<int, int>> t; for (int u : THETA_INVERSE_TAPS) t.push_back({u / 64, u % 64}); return t; }();
  Vec b = convolve(taps, a), c(1600);
  for (int i = 0; i < 1600; i++) { int l = (i / 64 % 5 + 3 * (i / 320)) % 5 + 5 * (i / 64 % 5); c[i] = b[64 * l + (i + 64 - RO[l]) % 64]; }
  return c;
}
inline F urc(const Vec& U, int r) { F s; for (u64 c = RC[r]; c; c &= c - 1) s += U[__builtin_ctzll(c)]; return s; }

/// What the rounds of a stage leave: point, value, the weights e of slots, ea and et of bits, q of linear terms.
struct Stage {
  Vec r; F v; Vec e = Vec(32), ea = Vec(64), et = Vec(64); F q = 1;
  Stage() {}   // as it stands it gives the linear terms alone
  Stage(const Vec& r, F s, const Vec& x, const Vec& b, const Vec& al) : r(r), e(eqt(x.data(), 1, 5)) {
    Vec eu = eqt(&x[5], 1, 4);
    for (int z = 0; z < 64; z++) ea[z] = eu[z % 16] * al[z / 16], et[z] = eu[z % 16] * b[z / 16];
    v = s + dot(al.data(), b.data(), 4) + ea[0] * e[30]; q = et[0] * e[30];
  }
  /// Lane i of a row gets q times the weights listed in lin, ea times slot a, and et times the sum of (slot, weight) products; -1 is none.
  struct Rule { int lin[2], a, t[2][2]; };
  Vec apply(const Vec& U, int o, const Rule (&R)[5]) const {
    Vec out(1600); F4 q4 = spread4(q);
    for (int y = 0; y < 5; y++) for (int i = 0; i < 5; i++) {
      const F* u = &U[320 * y]; const F* E = &e[o + 3 * y]; const Rule& g = R[i];
      for (int z = 0; z < 64; z += 4) {
        F4 l = _mm512_setzero_si512(); Sum4 s, t;
        for (int k : g.lin) if (k >= 0) l = add4(l, load4(u + 64 * k + z));
        s.add(q4, l);
        if (g.a >= 0) s.add(spread4(E[g.a]), load4(&ea[z]));
        if (g.t[0][0] >= 0) { for (auto& p : g.t) if (p[0] >= 0) t.add(spread4(E[p[0]]), load4(u + 64 * p[1] + z)); s.add(t.lanes(), load4(&et[z])); }
        store4(&out[320 * y + 64 * i + z], s.lanes());
      }
    }
    return out;
  }
  Vec na(const Vec& U) const { return apply(U, 0, {{{0, 3}, 0, {{-1}, {-1}}}, {{1, 4}, -1, {{1, 0}, {0, 4}}}, {{2, 0}, 1, {{-1}, {-1}}}, {{3, 1}, -1, {{1, 1}, {2, 2}}}, {{4, 2}, 2, {{0, 3}, {-1}}}}); }
  Vec ny(const Vec& T) const { return apply(T, 15, {{{-1, -1}, 0, {{-1}, {-1}}}, {{1, -1}, -1, {{-1}, {-1}}}, {{0, -1}, 1, {{-1}, {-1}}}, {{3, -1}, -1, {{-1}, {-1}}}, {{4, -1}, 2, {{-1}, {-1}}}}); }
  Vec nn(const Vec& T) const { return apply(T, 15, {{{0, 3}, -1, {{2, 3}, {-1}}}, {{4, -1}, -1, {{0, 4}, {-1}}}, {{0, 2}, -1, {{-1}, {-1}}}, {{1, -1}, -1, {{1, 1}, {-1}}}, {{2, -1}, -1, {{0, 2}, {2, 0}}}}); }
  Vec nb(const Vec& M, const Vec& Y) const {
    Vec o = apply(M, 15, {{{0, 3}, -1, {{2, 3}, {-1}}}, {{1, 4}, 0, {{1, 4}, {-1}}}, {{2, 0}, -1, {{0, 0}, {1, 1}}}, {{3, 1}, 1, {{-1}, {-1}}}, {{2, -1}, 2, {{1, 2}, {-1}}}});
    for (int i = 0; i < 1600; i += 4) store4(&o[i], add4(load4(&o[i]), mul4(spread4(q), load4(&Y[i]))));
    return o;
  }
};
/// Runs the four double stages. stage(d, second, r, v, U, M, Y) runs the rounds of one: U weighs the forward state; in the first of a pair
/// M = Y = L^-T UB, and in the second M weighs the inner products of the backward step and Y its state.
template <class Run> Front tower(Front a, Run stage) {
  for (int d = 3; d >= 0; d--) {
    Vec T = LinvT(a.UB);
    Stage s = stage(d, false, a.r, a.v + urc(a.UF, 5 + 2 * d) + (d < 3 ? urc(a.UB, 2 - d) : F()), a.UF, T, T);
    Vec U = LT(s.na(a.UF)), M = s.nn(T), Y = s.ny(T);
    Stage t = stage(d, true, s.r, s.v + urc(U, 4 + 2 * d), U, M, Y);
    a = {t.v, t.r, t.nb(M, Y), LT(t.na(U))};
  }
  a.v += urc(a.UF, 3);
  return a;
}
inline Stage verifyStage(Reader& r, const Vec& at, F v) {
  Vec xs;
  for (F p : at) { Vec m = r.words(2); F x = iota(r.round(6, 1)[0]), m0 = iota(m[0]), m1 = iota(m[1]); v += p * (m0 + m1) + x * (m0 + x * m1); xs.push_back(x); }
  Vec x = sumRounds(r, 9, v, [](F a) { return iota(a); }), b = r.words(4), al = r.round(5, 4);
  for (int i = 0; i < 4; i++) b[i] = iota(b[i]), al[i] = iota(al[i]);
  return Stage(xs, v, x, b, al);
}
/// The weights of the 200 cells of a state, for one conjugate of U and of eq(r_0..3).
inline void cellWeights(const F* U, const F* eu, F* am) {
  F kp[8];
  for (int b = 0; b < 8; b++) { kp[b] = 0; for (int u = 0; u < 16; u++) kp[b] += eu[u] * DB[8 * u + b]; }
  F4 k0 = load4(kp), k1 = load4(kp + 4);
  for (int i = 0; i < 200; i++) { Sum4 s; s.add(k0, load4(U + 8 * i)); s.add(k1, load4(U + 8 * i + 4)); am[i] = s.total(); }
}
inline void squareAll(Vec& a) {
  size_t i = 0;
  for (; i + 4 <= a.size(); i += 4) { F4 x = load4(&a[i]); store4(&a[i], reduce4(_mm512_clmulepi64_epi128(x, x, 0), _mm512_clmulepi64_epi128(x, x, 0x11))); }
  for (; i < a.size(); i++) a[i] = square(a[i]);
}
/// How level 0 lays the words. Cell n < 200 of run s < J / 16 packs byte n of the states of 16 sites. Part p of the runs has per of them,
/// and its cell n is word (c mod G) + G (s mod per) of row c div G, for c = 200 p + n.
struct Layout {
  u32 G, B, per, runs, w;
  Layout(const Shape& E) : G(1u << E.g), B(E.levels.size() > 1 ? 16 : 1u << lg(E.levels[0].w)), per(E.levels[0].k() >> E.g), runs(E.J / 16), w(E.levels[0].w) {}
  /// Calls f(n, I, r) for the cells of run s.
  template <class Fn> void cells(u32 s, Fn f) const { u32 p = s / per; for (u32 n = 0; n < 200; n++) { u32 c = 200 * p + n; if (c / G < w) f(n, c % G + size_t(G) * (s % per), c / G); } }
};
/// Level 0's test.
inline F evFirst(const Shape& E, Vec r, Vec U, const Vec& sg, const Vec& eY, const Vec& y, const Vec& h) {
  const Level& L = E.levels[0]; int g = E.g, lq = L.lm - g, l = lg(E.J) - 4, low = std::min(lq, l); u32 G = 1u << g, runs = E.J / 16, full = runs >> lq;
  Vec e0 = eqt(y.data(), 1, g), Ap(200 * E.P), eu = eqt(r.data(), 1, 4), am(200); F t, p[32], q[32], pad = 1;
  for (u32 i = 0; i < 200 * E.P; i++) if (i / G < eY.size()) Ap[i] = eY[i / G] * e0[i % G];
  for (int b = low; b < lq; b++) pad *= y[g + b] + 1;
  for (int n = 128; n--;) {
    squareAll(U); squareAll(eu); squareAll(r); cellWeights(U.data(), eu.data(), am.data());
    for (int b = 0; b < low; b++) p[b] = (r[4 + b] + 1) * (y[g + b] + 1), q[b] = r[4 + b] * y[g + b];
    Vec hi = eqt(&r[0] + 4 + low, 1, l - low); F all = prefixSum(p, q, low, 1ULL << low), part = prefixSum(p, q, low, runs - (full << lq)), s;
    for (u32 i = 0; i < E.P && i * L.H <= full; i++) {
      u32 c = std::min(L.H, full - i * L.H); F z = dot(h.data(), &hi[0] + i * L.H, c) * all;
      if (c < L.H && full < hi.size()) z += h[c] * hi[full] * part;
      s += dot(am.data(), &Ap[200 * i], 200) * z;
    }
    t += sg[n] * s;
  }
  return t * pad;
}
/// Steps 1 to 4 and the switch: the claim on the words of level 0.
inline Claim firstClaim(Reader& r, const Shape& E, const std::function<Front(int)>& front) {
  Front a = tower(front(lg(E.J)), [&](int, bool, const Vec& at, F v, const Vec&, const Vec&, const Vec&) { return verifyStage(r, at, v); });
  Vec sg = switchRounds(r, 7, 1, a.v), U = a.UF;
  for (int i = 0; i < 1600; i++) U[i] += a.UB[i];
  return {a.v, [=, &E](const Vec& eY, const Vec& y, const Vec& h) { return evFirst(E, a.r, U, sg, eY, y, h); }};
}
}
