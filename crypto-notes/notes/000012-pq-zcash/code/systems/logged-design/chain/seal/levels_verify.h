// levels_verify.h: the verifier of the tower of levels (XL in Back.lean).
#pragma once
#include <functional>
#include <memory>
#include "oracle.h"
#include "shapes.h"
namespace seal {
/// A claim on the words of a level: the value, and the form on the table eY(row) eq(y, I mod 2^lm) h(I div 2^lm).
struct Claim { F v; std::function<F(const Vec& eY, const Vec& y, const Vec& h)> ev; };

/// n sum rounds from the value v; io reads words and coins.
template <class Io> Vec sumRounds(Reader& r, int n, F& v, Io io) {
  Vec xs;
  for (int i = 0; i < n; i++) { Vec m = r.words(2); F x = io(r.round(6, 1)[0]), m1 = io(m[1]); v = io(m[0]) + x * (v + m1 + x * m1); xs.push_back(x); }
  return xs;
}
inline Vec sumRounds(Reader& r, int n, F& v) { return sumRounds(r, n, v, [](F a) { return a; }); }
/// The weights of the 2^m conjugate claims, from the coins of a switch that starts over GF(2^e).
inline Vec switchWeights(const Vec& x, int e) {
  Vec w{1}; int m = x.size();
  for (int i = m; i--;) {
    int left = m - 1 - i, ei = e << i; Vec u(2 * w.size());
    for (size_t j = 0; j < w.size(); j++) u[2 * j] = w[j], u[2 * j + 1] = w[j] * frob(x[i], ei * ((2 << left) - 2 * j));
    w = u;
  }
  return w;
}
inline Vec switchRounds(Reader& r, int m, int e, F& v) {
  Vec x;
  for (int i = 0; i < m; i++) { F a = r.words(1)[0]; x.push_back(r.round(5, 1)[0]); v += frob(a, e << i) + x[i] * a; }
  return switchWeights(x, e);
}
/// The sum of the first n entries of the table whose factors are p_b and q_b, b < bits.
inline F prefixSum(const F* p, const F* q, int bits, u64 n) {
  F all = 1, part = 0;   // the sum of all entries on the low b bits, and of those below n mod 2^b
  for (int b = 0; b < bits; b++) { part = (n >> b & 1) ? all * p[b] + part * q[b] : part * p[b]; all *= p[b] + q[b]; }
  return n >> bits ? all : part;
}
/// c eq(yp, i mod 2^f) X_(i div 2^f)(x) weighs cell i.
struct Equation { F c, x; int f; };
inline F frob32k(F a, int i) { i &= 3; return i == 0 ? a : i == 1 ? frob32(a) : i == 2 ? frob64(a) : frob96(a); }
inline void factors(const Equation& E, const Vec& yp, int n, F* p, F* q) {
  F s = E.x;
  for (int b = 0; b < n; b++) if (b < E.f) p[b] = yp[b] + 1, q[b] = yp[b]; else p[b] = 1, q[b] = s, s = square(s) + s;
}
/// The test of a level above: nw words of four cells.
inline F evUp(u32 nw, int lm, u32 H, const Vec& yp, const std::vector<Equation>& Q, const Vec& sg, const Vec& eY, const Vec& y, const Vec& h) {
  u32 nf = nw >> lm; int tb = lg(nf + 1), n = 2 + lm + tb; Vec D(nf + 1);
  for (u32 i = 0; i <= nf; i++) if (i / H < eY.size()) D[i] = eY[i / H] * h[i % H];
  F s;
  for (auto& E : Q) {
    F p0[40], q0[40], p[40], q[40]; factors(E, yp, n, p0, q0);
    for (int i = 0; i < 4; i++) {
      for (int b = 0; b < n; b++) p[b] = frob32k(p0[b], 4 - i), q[b] = frob32k(q0[b], 4 - i);
      Vec lo = tens(p, q, 1, 2), hi = tens(p + 2 + lm, q + 2 + lm, 1, tb);
      for (int b = 0; b < lm; b++) p[2 + b] *= y[b] + 1, q[2 + b] *= y[b];
      s += sg[i] * frob32k(E.c, 4 - i) * dot(THS.data(), lo.data(), 4) *
        (dot(hi.data(), D.data(), nf) * prefixSum(p + 2, q + 2, lm, 1ULL << lm) + hi[nf] * D[nf] * prefixSum(p + 2, q + 2, lm, nw & ((1u << lm) - 1)));
    }
  }
  return s;
}
/// Where byte t of word r lies in a column of w words: blocks of 16 words, four planes a block.
inline u32 placeOf(u32 w, u32 r, u32 t) {
  u32 j = r % 16, e = std::min(16u, w - (r - j)) / 2 * 2;
  return 16 * (r - j) + t / 4 + (j < e ? 4 * e * (t % 4) + 4 * j : 16 * e + 4 * (t % 4));
}
inline Vec wordsOf(u32 w, const u8* column) {
  Vec U(w);
  for (u32 r = 0; r < w; r++) { u8 s[16]; for (u32 t = 0; t < 16; t++) s[t] = column[placeOf(w, r, t)]; U[r] = tf(F::load(s)); }
  return U;
}
inline std::vector<u32> points(const Vec& a, u32 o, u32 t, u32 N) {
  std::vector<u32> q;
  for (u32 i = 0; i < t; i++) q.push_back((i % 2 ? a[o + i / 2].hi() : a[o + i / 2].lo()) % N);
  return q;
}
/// The product of two polynomials of degree below 2^n, on the basis X_j.
inline Vec mulNovel(int n, const F* a, const F* b) {
  if (!n) return {a[0] * b[0], F()};
  size_t h = size_t(1) << --n; Vec s(h), t(h), o(4 * h);
  for (size_t i = 0; i < h; i++) s[i] = a[i] + a[h + i], t[i] = b[i] + b[h + i];
  Vec A = mulNovel(n, a, b), C = mulNovel(n, a + h, b + h), M = mulNovel(n, s.data(), t.data());
  for (size_t i = 0; i < 2 * h; i++) M[i] += A[i];
  for (size_t i = 0; i < h; i++) o[i] = A[i], o[h + i] = A[h + i] + M[i] + M[h + i], o[2 * h + i] = M[h + i] + C[i], o[3 * h + i] = C[h + i];
  return o;
}
/// What the last test reads: the points xi, multipliers al, values, weights ga, and the remainder, eY and zeta.
struct LastTest {
  Level L; Vec co, vl, ga, rem, eY; F z;
  LastTest(const Level& L, const Vec& co, const Vec& vl, const Vec& ga, const Vec& vp, const Vec& eY, F z) : L(L), co(co), vl(vl), ga(ga), eY(eY), z(z) {
    u32 mu = 1u << L.lm; Vec pr = mulNovel(L.lm, &ga[L.np], vp.data());
    for (u32 i = 0; i < mu; i++) rem.push_back(pr[i] + z * pr[mu + i]);
  }
  /// The left side at the point q, on the words U.
  F left(u32 q, const F* U) const {
    u32 np = L.np, mu = 1u << L.lm; F x = om(q); Vec d(np + 1), xt = Xt(x, 1, L.lm), n(np + 4);
    for (u32 p = 0; p < np; p++) d[p] = x + co[p];
    d[np] = om(q >> L.lm) + z; d = inverses(d);
    for (u32 p = 0; p < np; p += 4) {   // Horner's rule at four multipliers
      F al[4]; for (u32 i = 0; i < 4; i++) if (p + i < np) al[i] = co[np + p + i];
      F4 a = load4(al), s = _mm512_setzero_si512();
      for (u32 r = L.w; r--;) s = add4(mul4(s, a), spread4(U[r]));
      store4(&n[p], s);
    }
    F s;
    for (u32 p = 0; p < np; p++) s += ga[p] * ((n[p] + vl[p]) * d[p]);
    return trB(s + (dot(&ga[np], xt.data(), mu) * dot(eY.data(), U, L.w) + dot(rem.data(), xt.data(), mu)) * d[np]);
  }
};
/// The last test and its right side, for a reader.
struct LastView { std::unique_ptr<LastTest> test; Vec g; };
inline void verifyLast(Reader& r, const Level& L, int j, const std::function<Claim()>& claim, LastView* view) {
  u32 mu = 1u << L.lm, k = L.k();
  r.root(j + 1, lg(L.N()));
  Vec co = r.round(L.gf, 2 * L.np, 0, L.np), vl = r.words(L.np);
  Claim c = claim(); F v = c.v;
  Vec Y = sumRounds(r, lg(L.w), v), y = sumRounds(r, L.lm, v), h = r.words(L.H), eY = eqt(Y.data(), 1, lg(L.w));
  need(c.ev(eY, y, h) == v);
  F z = r.round(L.gz, 1, 0, 1)[0]; Vec vp = r.words(mu);
  need(dot(eqt(y.data(), 1, L.lm).data(), vp.data(), mu) == dot(h.data(), Xt(z, 1, lg(L.H)).data(), L.H));
  Vec ga = r.round(L.gg, L.np + mu), gw = r.words(k / 4, 4), g(k - 1);
  auto qs = points(r.round(L.gq, (L.t + 1) / 2), 0, L.t, L.N());
  auto cs = r.columns(j, j + 1, 16 * L.w, L.N(), qs);
  for (u32 i = 0; i + 1 < k; i++) g[i] = tf(F(u64(((const u32*)gw.data())[i])));
  LastTest T(L, co, vl, ga, vp, eY, z);
  for (u32 i = 0; i < L.t; i++) need(T.left(qs[i], wordsOf(L.w, cs[i]).data()) == dot(g.data(), Xt(om(qs[i]), 1, lg(k)).data(), k - 1));
  if (view) view->test = std::make_unique<LastTest>(T), view->g = g;
}
/// The multiplier of an inner level's hand-down.
struct Lambda {
  Vec zz; int lm; F z[4], inv;
  Lambda(const Vec& zz, int lm) : zz(zz), lm(lm) { for (int i = 0; i < 4; i++) z[i] = frob32k(zz[0], i); inv = inverse((z[0] + z[1]) * (z[0] + z[2]) * (z[0] + z[3])); }
  /// from s = s^lm(x) and d = sum of zz_(1+j) X_j(x), j < 9
  F at(F s, F d) const { return (s + z[1]) * (s + z[2]) * (s + z[3]) * (inv + (s + z[0]) * d); }
  F operator()(F x) const { return at(sb(x, lm), dot(&zz[1], Xt(x, 1, 4).data(), 9)); }
};
inline u32 sampleCoins(const Level& L) { return 4 + L.lm + lg(L.H); }
inline u32 wordsAbove(const Level& L) { return (L.k() + 4 * (1u << L.lm) + 8) / 4; }
inline std::vector<Equation> equations(const Level& L, const Vec& q, const std::vector<u32>& qs, const Vec& chi, F z) {
  std::vector<Equation> Q{{1, z, int(L.lm)}};
  for (u32 s = 0; s < L.t3; s++) Q.push_back({q[L.t + (L.t + 1) / 2 + s], chi[1 + s], 0});
  for (u32 i = 0; i < L.t; i++) Q.push_back({q[i], om(qs[i]), 0});
  return Q;
}
inline void verifyLevels(Reader& r, const std::vector<Level>& Ls, size_t j, const std::function<Claim()>& claim, LastView* view = nullptr) {
  const Level& L = Ls[j];
  if (j + 1 == Ls.size()) return verifyLast(r, L, j, claim, view);
  const Level& M = Ls[j + 1]; u32 sc = sampleCoins(L);
  r.root(j + 1, lg(L.N()));
  Vec co = r.round(L.gf, 7 * sc), vl = r.words(7), sl = r.words(7);
  Claim c = claim(); F v = c.v; Vec Y, chi, m = r.words(2);
  for (int i = 0; i < 4; i++) {
    chi = i < 3 ? r.round(L.gf, 1) : r.round(L.gf, 1 + L.t3, 1, 1 + L.t3);
    F x = chi[0]; Y.push_back(x); v = m[0] + (v + m[1]) * x + m[1] * x * x;
    for (int p = 0; p < 7; p++) vl[p] += (x + co[p * sc + i]) * sl[p];
    if (i < 3) m = r.words(2), sl = r.words(7);
  }
  Vec eY = eqt(Y.data(), 1, 4), fc = r.words(4 * L.t3), wts = r.round(5, 7);
  v += dot(wts.data(), vl.data(), 7);
  Vec y = sumRounds(r, L.lm, v), h = r.words(L.H); F s = c.ev(eY, y, h);
  for (int p = 0; p < 7; p++) {
    F e = wts[p]; for (u32 b = 0; b < L.lm; b++) e *= co[p * sc + 4 + b] + y[b] + 1;
    s += e * dot(eqt(&co[p * sc + 4 + L.lm], 1, lg(L.H)).data(), h.data(), L.H);
  }
  need(s == v);
  Vec zz = r.round(L.gz, 10, 0, 1);
  verifyLevels(r, Ls, j + 1, [&]() -> Claim {
    u32 nw = (L.t + 1) / 2; Vec q = r.round(L.gq, L.t + nw + L.t3); auto qs = points(q, L.t, L.t, L.N());
    auto cs = r.columns(j, j + 1, 16 * L.w, L.N(), qs);
    Lambda lam(zz, L.lm); F u = dot(h.data(), Xt(zz[0], 1, lg(L.H)).data(), L.H);
    for (u32 s = 0; s < L.t3; s++) { F a; for (int i = 0; i < 4; i++) a += frob32k(lam(frob32k(chi[1 + s], i)) * fc[4 * s + i], 4 - i); u += q[L.t + nw + s] * a; }
    for (u32 i = 0; i < L.t; i++) u += q[i] * trB(lam(om(qs[i])) * dot(eY.data(), wordsOf(L.w, cs[i]).data(), L.w));
    Vec sg = switchRounds(r, 2, 32, u); auto Q = equations(L, q, qs, chi, zz[0]);
    return {u, [=, &L, &M](const Vec& eY2, const Vec& y2, const Vec& h2) { return evUp(wordsAbove(L), M.lm, M.H, y, Q, sg, eY2, y2, h2); }};
  }, view);
}
}
