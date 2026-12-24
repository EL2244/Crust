// levels_prove.h: the prover of the tower of levels (CloserLevels.lean). Word I of row r lies at B I + r.
#pragma once
#include "code.h"
namespace seal {
using Table = Big<F>;
constexpr size_t PIECE = 1 << 14;
/// f(from, to) on pieces of 0 .. n - 1, in parallel
template <class Fn> void pieces(size_t n, Fn f) { parallel((n + PIECE - 1) / PIECE, [&](size_t j) { f(j * PIECE, std::min(n, j * PIECE + PIECE)); }); }
/// The same, and the sum of the results
template <int k, class Fn> std::array<F, k> sumPieces(size_t n, Fn f) {
  std::vector<std::array<F, k>> s((n + PIECE - 1) / PIECE); std::array<F, k> r;
  pieces(n, [&](size_t a, size_t b) { s[a / PIECE] = f(a, b); });
  for (auto& x : s) for (int i = 0; i < k; i++) r[i] += x[i];
  return r;
}
inline F4 evens(F4 a, F4 b) { return _mm512_shuffle_i64x2(a, b, 0x88); }
inline F4 odds(F4 a, F4 b) { return _mm512_shuffle_i64x2(a, b, 0xdd); }
/// The words of a sum round on the sum of a_i b_i, i < n.
inline Vec productMessage(const F* a, const F* b, size_t n) {
  auto m = sumPieces<2>(n / 2, [&](size_t i, size_t e) {
    Sum4 s, t;
    for (; i + 4 <= e; i += 4) {
      F4 a0 = load4(a + 2 * i), a1 = load4(a + 2 * i + 4), b0 = load4(b + 2 * i), b1 = load4(b + 2 * i + 4), x = evens(a0, a1), y = evens(b0, b1);
      s.add(x, y); t.add(add4(x, odds(a0, a1)), add4(y, odds(b0, b1)));
    }
    std::array<F, 2> r{s.total(), t.total()};
    for (; i < e; i++) r[0] += a[2 * i] * b[2 * i], r[1] += (a[2 * i] + a[2 * i + 1]) * (b[2 * i] + b[2 * i + 1]);
    return r;
  });
  return {m[0], m[1]};
}
/// Entries 2i, 2i + 1 on the line at x.
inline Table foldTable(F x, const Table& a) {
  Table o(a.n / 2);
  pieces(o.n, [&](size_t i, size_t e) {
    for (F4 k = spread4(x); i + 4 <= e; i += 4) { F4 u = load4(&a[2 * i]), v = load4(&a[2 * i + 4]), p = evens(u, v); store4(&o[i], add4(p, mul4(k, add4(p, odds(u, v))))); }
    for (; i < e; i++) o[i] = a[2 * i] + x * (a[2 * i] + a[2 * i + 1]);
  });
  return o;
}
/// n sum rounds, lowest bit first; io reads coins and oi writes words.
template <class Io, class Oi> Vec productRounds(Writer& w, int n, Table& a, Table& b, Io io, Oi oi) {
  Vec xs;
  for (int i = 0; i < n; i++) {
    Vec m = productMessage(a.p, b.p, a.n); m[0] = oi(m[0]); m[1] = oi(m[1]); w.send(m);
    F x = io(w.round(6, 1)[0]); xs.push_back(x); a = foldTable(x, a); b = foldTable(x, b);
  }
  return xs;
}
inline Vec productRounds(Writer& w, int n, Table& a, Table& b) { auto id = [](F x) { return x; }; return productRounds(w, n, a, b, id, id); }
/// s holds the values of the conjugate claims; the result is the verifier's weights.
inline Vec proveSwitch(Writer& w, int m, int e, Vec s) {
  Vec xs;
  for (int i = 0; i < m; i++) {
    int ei = e << i; size_t h = s.size() / 2; F a;
    for (size_t j = 0; j < h; j++) a += frob(s[2 * j + 1], ei * 2 * j);
    w.send(&a, 1); F x = w.round(5, 1)[0]; xs.push_back(x);
    for (size_t j = 0; j < h; j++) s[j] = s[2 * j] + frob(x, ei * (2 * h - 2 * j)) * s[2 * j + 1];
    s.resize(h);
  }
  return switchWeights(xs, e);
}
/// B rows of F at the points om(2^n c + i), in place, and the inverse for one row.
inline void fftWords(F* a, size_t B, int n, u32 c) {
  if (!n) return;
  size_t h = B << (n - 1), i = 0; F t = om(2 * c); F4 k = spread4(t);
  for (; i + 4 <= h; i += 4) { F4 y = load4(a + h + i), x = add4(load4(a + i), mul4(k, y)); store4(a + i, x); store4(a + h + i, add4(x, y)); }
  for (; i < h; i++) a[i] += t * a[h + i], a[h + i] += a[i];
  fftWords(a, B, n - 1, 2 * c); fftWords(a + h, B, n - 1, 2 * c + 1);
}
inline void ifftWords(F* a, int n, u32 c) {
  if (!n) return;
  size_t h = size_t(1) << (n - 1), i = 0; ifftWords(a, n - 1, 2 * c); ifftWords(a + h, n - 1, 2 * c + 1);
  F t = om(2 * c); F4 k = spread4(t);
  for (; i + 4 <= h; i += 4) { F4 x = load4(a + i), y = add4(x, load4(a + h + i)); store4(a + h + i, y); store4(a + i, add4(x, mul4(k, y))); }
  for (; i < h; i++) a[h + i] += a[i], a[i] += t * a[h + i];
}
/// o_r = the sum over I < k of e_I T[B I + r], for e = lo (x) hi with 2^f entries in lo
inline void combine(const F* T, size_t B, size_t k, const Vec& lo, const Vec& hi, F* o) {
  size_t n = lo.size(); std::fill(o, o + B, F());
  if (B == 1) { for (size_t j = 0; j * n < k; j++) *o += hi[j] * dot(lo.data(), T + j * n, std::min(n, k - j * n)); return; }
  for (size_t j = 0; j * n < k; j++) for (size_t r = 0; r < B; r += 4) {
    Sum4 s;
    for (size_t i = 0; i < std::min(n, k - j * n); i++) s.add(spread4(lo[i]), load4(T + B * (j * n + i) + r));
    store4(o + r, add4(load4(o + r), mul4(s.lanes(), spread4(hi[j]))));
  }
}
/// The B rows of T, of k coefficients each, at the point x.
inline Vec rowsAt(const F* T, size_t B, size_t k, F x) { int m = lg(k), f = std::min(m, 8); Vec o(B); combine(T, B, k, Xt(x, 1, f), Xt(sb(x, f), 1, m - f), o.data()); return o; }
/// Four coefficients in GF(2^32) a word.
inline F mulX(F a) { u64 c = a.hi() >> 63; return F(a.lo() << 1 ^ (c ? 0x87 : 0), a.hi() << 1 | a.lo() >> 63); }
inline F pack4(const F* c) { return c[0] + mulX(c[1] + mulX(c[2] + mulX(c[3]))); }

inline void proveLast(Writer& w, const Level& L, int j, Table T, Code& code, const std::function<Table()>& claim) {
  u32 mu = 1u << L.lm, k = L.k(), B = 1u << lg(L.w); int m = lg(k);
  CHEAT(cheat::table(code.coef.p)); w.root(code.commit(), j + 1, lg(L.N())); lap("commit");
  Vec co = w.round(L.gf, 2 * L.np, 0, L.np), vl(L.np);
  parallel(L.np, [&](size_t p) { Vec U = rowsAt(T.p, B, k, co[p]); F s; for (u32 r = L.w; r--;) s = s * co[L.np + p] + U[r]; vl[p] = s; });
  w.send(vl);
  Table W = claim(), u(size_t(B) << m); std::copy(T.p, T.p + T.n, u.p);
  Vec Y = productRounds(w, lg(L.w), W, T), row(T.p, T.p + T.n);
  productRounds(w, L.lm, W, T); CHEAT(cheat::kept(T.p, W.p)); w.send(T.p, T.n);
  F z = w.round(L.gz, 1, 0, 1)[0]; Vec vp = rowsAt(row.data(), mu, L.H, z); w.send(vp);
  Vec ga = w.round(L.gg, L.np + mu), g(size_t(1) << m), gw(k / 4);
  LastTest test(L, co, vl, ga, vp, eqt(Y.data(), 1, lg(L.w)), z);
  fftWords(u.p, B, m, 0);
  parallel(g.size() / 16, [&](size_t i) { for (size_t q = 16 * i; q < 16 * i + 16; q++) g[q] = test.left(q, &u[B * q]); });
  ifftWords(g.data(), m, 0);
  for (u32 i = 0; i < k / 4; i++) gw[i] = tfInv(pack4(&g[4 * i]));
  w.send(gw, 4); lap("last");
  auto qs = points(w.round(L.gq, (L.t + 1) / 2), 0, L.t, L.N()); lap("grind");
  code.open(w, qs); lap("open");
}
/// nw words f, laid as the table of M.
inline Table lay(const Level& M, u32 B, const F* f, size_t nw) {
  Table o(size_t(B) * M.k());
  pieces(M.k(), [&](size_t a, size_t b) { for (size_t I = a; I < b; I++) for (size_t r = 0; r < B; r++) if (M.k() * r + I < nw) o[B * I + r] = f[M.k() * r + I]; });
  return o;
}
/// The words that the level above commits to, from the folded row T.
inline Table quotientWords(const Level& L, const Vec& zz, const Table& T) {
  size_t nw = wordsAbove(L); int m = lg(4 * nw), top = std::min(m, 5); Table u(size_t(1) << m), o(nw); std::copy(T.p, T.p + T.n, u.p);
  size_t run = u.n >> top; Lambda lam(zz, L.lm);
  auto strips = [&](bool back) {   // the top layers
    parallel(run / 16, [&](size_t i) {
      F s[32 * 16];
      for (int x = 0; x < 1 << top; x++) std::copy(&u[x * run + 16 * i], &u[x * run + 16 * i] + 16, s + 16 * x);
      if (!back) fftWords(s, 16, top, 0);
      else for (int n = 0; n < top; n++) for (int c = 0; c < 1 << (top - 1 - n); c++) {
        F* a = s + (32 << n) * c; size_t h = 16 << n; F4 t = spread4(om(2 * c));
        for (size_t y = 0; y < h; y += 4) { F4 p = load4(a + y), q = add4(p, load4(a + h + y)); store4(a + h + y, q); store4(a + y, add4(p, mul4(t, q))); }
      }
      for (int x = 0; x < 1 << top; x++) std::copy(s + 16 * x, s + 16 * x + 16, &u[x * run + 16 * i]);
    });
  };
  strips(false);
  parallel(1 << top, [&](size_t c) {
    F* a = &u[c * run]; fftWords(a, 1, m - top, c);
    for (size_t i = 0; i < run; i += 16) {   // the sum of zz_(1+j) X_j is evaluated on 16 points at once
      u32 q = c * run + i; F d[16]; std::copy(&zz[1], &zz[1] + 9, d); fftWords(d, 1, 4, q >> 4);
      F s = om(q >> L.lm), p = (s + lam.z[1]) * (s + lam.z[2]) * (s + lam.z[3]), c0 = p * lam.inv, c1 = p * (s + lam.z[0]);
      for (int y = 0; y < 16; y += 4) store4(a + i + y, mul4(load4(a + i + y), add4(spread4(c0), mul4(spread4(c1), load4(d + y)))));
      for (int y = 0; y < 16; y++) a[i + y] = trB(a[i + y]);
    }
    ifftWords(a, m - top, c);
  });
  strips(true);
  pieces(nw, [&](size_t a, size_t b) { for (size_t J = a; J < b; J++) o[J] = pack4(&u[4 * J]); });
  return o;
}
inline void proveLevels(Writer& w, const std::vector<Level>& Ls, size_t j, Table T, Code& code, const std::function<Table()>& claim) {
  const Level& L = Ls[j];
  if (j + 1 == Ls.size()) return proveLast(w, L, j, std::move(T), code, claim);
  const Level& M = Ls[j + 1]; u32 sc = sampleCoins(L), k = L.k(), B = j + 2 == Ls.size() ? 1u << lg(M.w) : 16; int m = sc - 4, f = std::min(m, 8);
  CHEAT(cheat::table(code.coef.p)); w.root(code.commit(), j + 1, lg(L.N())); lap("commit");
  Vec co = w.round(L.gf, 7 * sc), R(7 * 16), vl(7), sl(7);   // R: the 16 rows at each sample
  { size_t step = 1 << 13, n = (k + step - 1) / step; Vec part(n * 112); std::vector<Vec> lo, hi;
    for (int p = 0; p < 7; p++) lo.push_back(eqt(&co[p * sc + 4], 1, f)), hi.push_back(eqt(&co[p * sc + 4 + f], 1, m - f));
    parallel(n, [&](size_t i) { for (size_t a = i * step; a < std::min<size_t>(k, i * step + step); a += 1 << f) for (int p = 0; p < 7; p++) {
      F o[16]; combine(&T[16 * a], 16, std::min<size_t>(1 << f, k - a), lo[p], {hi[p][a >> f]}, o); for (int r = 0; r < 16; r++) part[112 * i + 16 * p + r] += o[r]; } });
    for (size_t i = 0; i < part.size(); i++) R[i % 112] += part[i]; }
  auto slopes = [&](int i) {   // along bit i of the row number, the lower bits folded
    for (int p = 0; p < 7; p++) { Vec e = eqt(&co[p * sc + i + 1], 1, 3 - i); sl[p] = 0; for (int r = 0; r < 8 >> i; r++) sl[p] += e[r] * (R[16 * p + 2 * r] + R[16 * p + 2 * r + 1]); }
    w.send(sl);
  };
  for (int p = 0; p < 7; p++) vl[p] = dot(eqt(&co[p * sc], 1, 4).data(), &R[16 * p], 16);
  w.send(vl); slopes(0);
  Table W = claim(); Vec chi; w.send(productMessage(W.p, T.p, T.n));
  for (int i = 0; i < 4; i++) {
    chi = i < 3 ? w.round(L.gf, 1) : w.round(L.gf, 1 + L.t3, 1, 1 + L.t3);
    F x = chi[0]; W = foldTable(x, W); T = foldTable(x, T);
    for (int p = 0; p < 7; p++) for (int r = 0; r < 8 >> i; r++) R[16 * p + r] = R[16 * p + 2 * r] + x * (R[16 * p + 2 * r] + R[16 * p + 2 * r + 1]);
    if (i < 3) w.send(productMessage(W.p, T.p, T.n)), slopes(i + 1);
  }
  lap("folds"); Vec fc(4 * L.t3);
  parallel(fc.size(), [&](size_t i) { fc[i] = rowsAt(T.p, 1, k, frob32k(chi[1 + i / 4], i % 4))[0]; });
  w.send(fc);
  Vec wts = w.round(5, 7); std::vector<Vec> lo, hi;
  for (int p = 0; p < 7; p++) lo.push_back(eqt(&co[p * sc + 4], 1, f)), hi.push_back(eqt(&co[p * sc + 4 + f], wts[p], m - f));
  parallel((k + (1 << f) - 1) >> f, [&](size_t a) { for (size_t i = 0; i >> f == 0 && (a << f) + i < k; i += 4) {
    Sum4 s; for (int p = 0; p < 7; p++) s.add(load4(&lo[p][i]), spread4(hi[p][a]));
    store4(&W[(a << f) + i], add4(load4(&W[(a << f) + i]), s.lanes())); } });
  Table row(k); std::copy(T.p, T.p + k, row.p);
  Vec y = productRounds(w, L.lm, W, T); CHEAT(cheat::kept(T.p, W.p)); w.send(T.p, T.n);
  Vec zz = w.round(L.gz, 10, 0, 1); size_t nw = wordsAbove(L); lap("tail");
  Table psi = quotientWords(L, zz, row), up = lay(M, B, psi.p, nw);
  Code above(M, w, j + 2); above.fill(up.p, B); lap("quotient");
  proveLevels(w, Ls, j + 1, std::move(up), above, [&] {
    Vec q = w.round(L.gq, L.t + (L.t + 1) / 2 + L.t3); auto qs = points(q, L.t, L.t, L.N());
    lap("grind"); code.open(w, qs); lap("open"); code.coef = Big<Planes>(0);
    auto Q = equations(L, q, qs, chi, zz[0]); int n = lg(4 * nw), g = std::min(n, 8); std::vector<Vec> lo, hi;
    for (auto& E : Q) { F p[40], s[40]; factors(E, y, n, p, s); lo.push_back(tens(p, s, 1, g)); hi.push_back(tens(p + g, s + g, E.c, n - g)); }
    Table A(4 * nw + 256);   // A[4 J + i]: the weight of word J in conjugate claim i
    parallel((4 * nw + (1 << g) - 1) >> g, [&](size_t a) { for (size_t i = 0; i >> g == 0; i += 4) {
      Sum4 s; for (size_t e = 0; e < Q.size(); e++) s.add(load4(&lo[e][i]), spread4(hi[e][a]));
      F x[4], o[4]; store4(x, s.lanes());
      for (int c = 0; c < 4; c++) { F t[4]; for (int d = 0; d < 4; d++) t[d] = frob32k(x[d], 4 - c); o[c] = dot(THS.data(), t, 4); }
      std::copy(o, o + 4, &A[(a << g) + i]); } });
    auto s = sumPieces<4>(nw, [&](size_t a, size_t b) { Sum4 t; for (; a < b; a++) t.add(load4(&A[4 * a]), spread4(psi[a])); std::array<F, 4> r; store4(r.data(), t.lanes()); return r; });
    Vec sg = proveSwitch(w, 2, 32, Vec(s.begin(), s.end()));
    pieces(nw, [&](size_t a, size_t b) { for (; a < b; a++) psi[a] = dot(sg.data(), &A[4 * a], 4); });
    lap("hand"); return lay(M, B, psi.p, nw);
  });
}
}
