// back.h: steps 4 and 5 of a block proof: the stages through the permutation, the switch, and the levels of the commitment (Back.lean, Kec.lean).
#pragma once
#include "oracle.h"
namespace pv {
struct Level { u32 w, nco, t, gq, gf, np, t3, lk, lm, H, gz, gg; u32 N() const { return nco << lk; } u32 k() const { return H << lm; } };
struct Shape { u32 J, P, g; vector<Level> levels; };
/// The value, the point, and the weights on the bits of In and Out that the first three steps leave.
struct Front { F v; V r, UB, UF; };

/// A sum round and an eq round; io reads words and coins.
template <class Io> F sumRound(Stream& s, F& v, Io io) { V m = s.send(2); F x = io(s.coin(6)), m1 = io(m[1]); v = io(m[0]) + x * (v + m1 + x * m1); return x; }
template <class Io> F eqRound(Stream& s, F r, F& v, Io io) {
  V m = s.send(2); F x = io(s.coin(6)), m0 = io(m[0]), m1 = io(m[1]); v += r * (m0 + m1) + x * (m0 + x * m1); return x;
}
inline F same(F a) { return a; }
inline F viaIota(F a) { return iota(a); }
inline V sumRounds(Stream& s, int n, F& v) { V x; while (n--) x.push_back(sumRound(s, v, same)); return x; }

// The linear layer on 1,600 weights; entry 64 (x + 5y) + z.
inline V addParities(const V& a, const vector<pair<int, int>>& taps) {
  F p[5][128], q[5][64]; V o(1600);
  for (int i = 0; i < 320; i++) p[i / 64][i % 64] = p[i / 64][64 + i % 64] = a[i] + a[i + 320] + a[i + 640] + a[i + 960] + a[i + 1280];
  for (int x = 0; x < 5; x++) for (auto t : taps) { const F* u = p[(x + t.first) % 5] + t.second; for (int z = 0; z < 64; z++) q[x][z] += u[z]; }
  for (int i = 0; i < 1600; i++) o[i] = a[i] + q[i / 64 % 5][i % 64];
  return o;
}
inline int cameFrom(int i) { int l = (i / 64 % 5 + 3 * (i / 320)) % 5 + 5 * (i / 64 % 5); return 64 * l + (i + 64 - RO[l]) % 64; }
inline int goesTo(int i) { return 64 * (i / 320 + 5 * ((2 * (i / 64 % 5) + 3 * (i / 320)) % 5)) + (i + RO[i / 64]) % 64; }
inline V linearT(const V& a) { V b(1600); for (int i = 0; i < 1600; i++) b[i] = a[goesTo(i)]; return addParities(b, {{1, 0}, {4, 1}}); }
inline V inverseT(const V& a) {
  vector<pair<int, int>> taps; for (int t : TI_) taps.push_back({t / 64, t % 64});
  V b = addParities(a, taps), o(1600); for (int i = 0; i < 1600; i++) o[i] = b[cameFrom(i)]; return o;
}
/// the weights on the constant of round r of the twelve
inline F onConstant(const V& u, int r) { F s; for (int z = 0; z < 64; z++) if (RC[12 + r] >> z & 1) s += u[z]; return s; }

struct Stage {
  V r, e; F v, q, ea[64], et[64];
  Stage(Stream& s, const V& r0, F v0) : v(v0) {
    for (F x : r0) r.push_back(eqRound(s, x, v, viaIota));
    F x[9]; for (F& y : x) y = sumRound(s, v, viaIota);
    V b = s.send(4), al = s.round(5, 4);
    for (int i = 0; i < 4; i++) b[i] = iota(b[i]), al[i] = iota(al[i]);
    e = eqt(x, ONE, 5); V eu = eqt(x + 5, ONE, 4);
    for (int z = 0; z < 64; z++) ea[z] = eu[z % 16] * al[z / 16], et[z] = eu[z % 16] * b[z / 16];
    v += dot(al.data(), b.data(), 4) + ea[0] * e[30]; q = et[0] * e[30];
  }
  /// Runs f on each row: its five weights u, the products A_j = E_j ea and T_j = E_j et of its slots from o on, and the five results.
  template <class Fn> V rows(const V& U, int o, Fn f) const {
    V out(1600);
    for (int y = 0; y < 5; y++) for (int z = 0; z < 64; z++) {
      F u[5], A[3], T[3], r[5]; int n = 320 * y + z;
      for (int k = 0; k < 5; k++) u[k] = U[n + 64 * k];
      for (int j = 0; j < 3; j++) A[j] = e[o + 3 * y + j] * ea[z], T[j] = e[o + 3 * y + j] * et[z];
      f(u, A, T, r);
      for (int k = 0; k < 5; k++) out[n + 64 * k] = r[k];
    }
    return out;
  }
  V na(const V& U) const { return rows(U, 0, [&](F* u, F* A, F* T, F* r) {
    r[0] = q * (u[0] + u[3]) + A[0]; r[1] = q * (u[1] + u[4]) + T[1] * u[0] + T[0] * u[4]; r[2] = q * (u[2] + u[0]) + A[1];
    r[3] = q * (u[3] + u[1]) + T[1] * u[1] + T[2] * u[2]; r[4] = q * (u[4] + u[2]) + A[2] + T[0] * u[3]; }); }
  V ny(const V& U) const { return rows(U, 15, [&](F* u, F* A, F*, F* r) {
    r[0] = A[0]; r[1] = q * u[1]; r[2] = q * u[0] + A[1]; r[3] = q * u[3]; r[4] = q * u[4] + A[2]; }); }
  V nn(const V& U) const { return rows(U, 15, [&](F* u, F*, F* T, F* r) {
    r[0] = q * (u[0] + u[3]) + T[2] * u[3]; r[1] = (q + T[0]) * u[4]; r[2] = q * (u[0] + u[2]); r[3] = (q + T[1]) * u[1];
    r[4] = (q + T[0]) * u[2] + T[2] * u[0]; }); }
  V nb(const V& M, const V& Y) const {
    V o = rows(M, 15, [&](F* u, F* A, F* T, F* r) {
      r[0] = q * (u[0] + u[3]) + T[2] * u[3]; r[1] = q * (u[1] + u[4]) + A[0] + T[1] * u[4]; r[2] = q * (u[2] + u[0]) + T[0] * u[0] + T[1] * u[1];
      r[3] = q * (u[3] + u[1]) + A[1]; r[4] = (q + T[1]) * u[2] + A[2]; });
    for (int n = 0; n < 1600; n++) o[n] += q * Y[n];
    return o;
  }
};
inline void tower(Stream& s, Front& a) {
  for (int d = 3; d >= 0; d--) {
    Stage x(s, a.r, a.v + onConstant(a.UF, 5 + 2 * d) + (d < 3 ? onConstant(a.UB, 2 - d) : ZERO));
    V T = inverseT(a.UB), U = linearT(x.na(a.UF));
    Stage y(s, x.r, x.v + onConstant(U, 4 + 2 * d));
    a = {y.v, y.r, y.nb(x.nn(T), x.ny(T)), linearT(y.na(U))};
  }
}
/// The switch over GF(2^e) in m rounds: the weights of the 2^m conjugate claims; v becomes the new value.
inline V switchRounds(Stream& s, int m, int e, F& v) {
  if (!m) return {ONE};
  F a = s.send(1)[0], x = s.coin(5); v += frob(a, e) + x * a;
  V r = switchRounds(s, m - 1, 2 * e, v), o(2 * r.size());
  F y = x;   // x^(2^(e (2^m - 2i))), with i falling; e 2^m is 128
  for (size_t i = r.size(); i--;) { y = i ? frob(y, 2 * e) : x; o[2 * i] = r[i]; o[2 * i + 1] = r[i] * y; }
  return o;
}
/// A claim on the words of a level: its value, and the form on the table eY(row) eq(y, I mod 2^lm) h(I div 2^lm).
struct Claim { F v; function<F(const V& eY, const V& y, const V& h)> form; };

inline F firstForm(const Shape& E, const Level& L, V r, V U, const V& sg, const V& eY, const V& y, const V& h) {
  int g = E.g, lo = L.lm - g, l = r.size(); u32 runs = E.J / 16, H = L.H, P = E.P;
  V e0 = eqt(y.data(), ONE, g), Ap(200 * P);
  for (u32 i = 0; i < 200 * P; i++) Ap[i] = (i >> g) < eY.size() ? eY[i >> g] * e0[i & ((1 << g) - 1)] : ZERO;
  // Run x = x0 + 2^lo x1 weighs eq(r, x) eq(y, x0) h(x1 mod H); the sum over x0 has a closed form.
  int hiBits = max(0, l - 4 - lo); u32 full = runs >> lo, rest = runs & ((1u << lo) - 1);
  V hi = eqt(r.data() + min(l, 4 + lo), ONE, hiBits); hi.resize(max<size_t>(hi.size(), H * P + 1));
  V eu = eqt(r.data(), ONE, 4), am(200); F t;
  for (int n = 127; n >= 0; n--) {
    for (F& x : U) x = sq(x);
    for (F& x : eu) x = sq(x);
    for (F& x : r) x = sq(x);
    for (u32 x = 0; x <= full && x < H * P; x++) hi[x] = sq(hi[x]);
    F kp[8], p[32], q[32];
    for (int b = 0; b < 8; b++) { Acc s; for (int u = 0; u < 16; u++) s.add(eu[u], DB[8 * u + b]); kp[b] = s.get(); }
    for (int i = 0; i < 200; i++) am[i] = dot(kp, &U[8 * i], 8);
    for (int b = 0; b < lo; b++) { F a = y[g + b]; if (4 + b < l) { q[b] = a * r[4 + b]; p[b] = q[b] + a + r[4 + b] + ONE; } else q[b] = ZERO, p[b] = a + ONE; }
    F all = tensPrefix(p, q, lo, 1ull << lo), part = tensPrefix(p, q, lo, rest), f;
    for (u32 k = 0; k < P && H * k <= full; k++) {
      u32 m = min(H, full - H * k); F z = dot(h.data(), &hi[H * k], m) * all;
      if (m < H) z += h[m] * hi[full] * part;
      f += dot(am.data(), &Ap[200 * k], 200) * z;
    }
    t += sg[n] * f;
  }
  return t;
}
/// c eq(yp, i mod 2^f) X_(i div 2^f)(x) weighs cell i of the level above.
struct Eqn { F c, x; int f; };
inline F upperForm(u32 nw, const Level& M, const V& yp, const vector<Eqn>& Q, const V& sg, const V& eY, const V& y, const V& h) {
  int lm = M.lm; u32 nf = nw >> lm, rest = nw & ((1u << lm) - 1); int tb = lg(nf + 1), n = 2 + lm + tb; V D(nf + 1); F s;
  for (u32 i = 0; i <= nf; i++) if (i / M.H < eY.size()) D[i] = eY[i / M.H] * h[i % M.H];
  for (auto& E : Q) {
    F p0[48], q0[48], x = E.x;
    for (int b = 0; b < n; b++) if (b < E.f) p0[b] = ONE + yp[b], q0[b] = yp[b]; else p0[b] = ONE, q0[b] = x, x = sq(x) + x;
    for (int i = 0; i < 4; i++) {
      F p[48], q[48], a[32], c[32];
      for (int b = 0; b < n; b++) p[b] = frobBy32(p0[b], 4 - i), q[b] = frobBy32(q0[b], 4 - i);
      for (int b = 0; b < lm; b++) a[b] = p[2 + b] * (ONE + y[b]), c[b] = q[2 + b] * y[b];
      V lo = tens(p, q, ONE, 2), hi(nf + 1);
      if (E.f <= 2 + lm) powerTable(q + 2 + lm, ONE, nf + 1, hi.data()); else hi = tens(p + 2 + lm, q + 2 + lm, ONE, tb);
      s += sg[i] * frobBy32(E.c, 4 - i) * dot(THS.data(), lo.data(), 4) *
        (dot(hi.data(), D.data(), nf) * tensPrefix(a, c, lm, 1ull << lm) + hi[nf] * D[nf] * tensPrefix(a, c, lm, rest));
    }
  }
  return s;
}
/// The w words of a column.
inline V columnWords(u32 w, const u8* u) {
  V o(w);
  for (u32 r = 0; r < w; r++) {
    u32 j = r % 16, e = min(16u, w - (r - j)) / 2 * 2; u8 b[16];
    for (u32 t = 0; t < 16; t++) b[t] = u[16 * (r - j) + t / 4 + (j < e ? 4 * e * (t % 4) + 4 * j : 16 * e + 4 * (t % 4))];
    o[r] = tf(F::at(b));
  }
  return o;
}
inline vector<u32> points(const V& a, u32 o, u32 t, u32 N) { vector<u32> q; for (u32 i = 0; i < t; i++) q.push_back((i % 2 ? a[o + i / 2].hi() : a[o + i / 2].lo()) % N); return q; }
/// The product of two polynomials of degree below 2^n, on the basis X_j.
inline V mulX(int n, const F* a, const F* b) {
  if (!n) return {a[0] * b[0], ZERO};
  size_t h = size_t(1) << (n - 1); V x(h), y(h), o(4 * h);
  for (size_t i = 0; i < h; i++) x[i] = a[i] + a[h + i], y[i] = b[i] + b[h + i];
  V A = mulX(n - 1, a, b), C = mulX(n - 1, a + h, b + h), M = mulX(n - 1, x.data(), y.data());
  for (size_t i = 0; i < 2 * h; i++) M[i] += A[i];
  for (size_t i = 0; i < h; i++) o[i] = A[i], o[h + i] = A[h + i] + M[i] + M[h + i], o[2 * h + i] = M[h + i] + C[i], o[3 * h + i] = C[h + i];
  return o;
}

inline void lastLevel(Stream& s, const Level& L, size_t j, const function<Claim()>& claim) {
  u32 mu = 1 << L.lm, np = L.np, k = L.k();
  s.root(j + 1, lg(L.N())); V co = s.round(L.gf, 2 * np, 0, np), vl = s.send(np);
  Claim c = claim();
  V o = sumRounds(s, lg(L.w), c.v), y = sumRounds(s, L.lm, c.v), h = s.send(L.H), eY = eqt(o.data(), ONE, o.size());
  REFUSE_UNLESS(c.form(eY, y, h) == c.v);
  F z = s.round(L.gz, 1, 0, 1)[0]; V vp = s.send(mu);
  REFUSE_UNLESS(dot(eqt(y.data(), ONE, L.lm).data(), vp.data(), mu) == dot(h.data(), Xt(z, ONE, L.H).data(), L.H));
  V ga = s.round(L.gg, np + mu), gw = s.send(k / 4, 4), qw = s.round(L.gq, (L.t + 1) / 2);
  auto qs = points(qw, 0, L.t, L.N()); auto cs = s.columns(j, 16 * L.w, L.N(), qs);
  V pr = mulX(L.lm, &ga[np], vp.data()), rem(mu), g(k - 1), xt(k), d(np + 1), acc(np);
  for (u32 i = 0; i < mu; i++) rem[i] = pr[i] + z * pr[mu + i];
  for (u32 i = 0; i + 1 < k; i++) g[i] = tf(F(LE((const u8*)gw.data() + 4 * i, 4)));
  for (u32 i = 0; i < L.t; i++) {
    F x = om(qs[i]); V U = columnWords(L.w, cs[i]); Xfill(x, ONE, k, xt.data());
    for (u32 p = 0; p < np; p++) d[p] = x + co[p], acc[p] = ZERO;
    d[np] = sb(x, L.lm) + z; V e = invAll(d);
    for (u32 r = L.w; r--;) for (u32 p = 0; p < np; p++) acc[p] = acc[p] * co[np + p] + U[r];
    F t = (dot(&ga[np], xt.data(), mu) * dot(eY.data(), U.data(), L.w) + dot(rem.data(), xt.data(), mu)) * e[np];
    for (u32 p = 0; p < np; p++) t += ga[p] * (acc[p] + vl[p]) * e[p];
    REFUSE_UNLESS(trB(t) == dot(g.data(), xt.data(), k - 1));
  }
}
inline void levels(Stream& s, const Shape& E, size_t j, const function<Claim()>& claim) {
  const Level& L = E.levels[j];
  if (j + 1 == E.levels.size()) return lastLevel(s, L, j, claim);
  const Level& M = E.levels[j + 1]; int lH = lg(L.H), sc = 4 + L.lm + lH;
  s.root(j + 1, lg(L.N())); V co = s.round(L.gf, 7 * sc), vl = s.send(7), sl = s.send(7);
  Claim c = claim(); F v = c.v, Y[4]; V m = s.send(2), chi;
  for (int i = 0; i < 4; i++) {   // four folds; the last round also draws the points chi
    chi = i < 3 ? s.round(L.gf, 1) : s.round(L.gf, 1 + L.t3, 1, 1 + L.t3);
    F x = Y[i] = chi[0];
    for (int p = 0; p < 7; p++) vl[p] += (x + co[p * sc + i]) * sl[p];
    v = m[0] + (v + m[1]) * x + m[1] * sq(x);
    if (i < 3) { m = s.send(2); sl = s.send(7); }
  }
  V eY = eqt(Y, ONE, 4), fc = s.send(4 * L.t3), wt = s.round(5, 7);
  v += dot(wt.data(), vl.data(), 7);
  V y = sumRounds(s, L.lm, v), h = s.send(L.H); F e = c.form(eY, y, h);
  for (int p = 0; p < 7; p++) {
    F a = wt[p]; for (u32 b = 0; b < L.lm; b++) a *= ONE + co[p * sc + 4 + b] + y[b];
    e += a * dot(eqt(&co[p * sc + 4 + L.lm], ONE, lH).data(), h.data(), L.H);
  }
  REFUSE_UNLESS(e == v);
  V zz = s.round(L.gz, 10, 0, 1);
  levels(s, E, j + 1, [&] {
    F z = zz[0], z1 = frob32(z), z2 = frob64(z), z3 = frob96(z), zi = inv((z + z1) * (z + z2) * (z + z3));
    auto lam = [&](F x) { F t = sb(x, L.lm); return (t + z1) * (t + z2) * (t + z3) * (zi + (t + z) * dot(&zz[1], Xt(x, ONE, 9).data(), 9)); };
    u32 nw = (L.t + 1) / 2; V q = s.round(L.gq, L.t + nw + L.t3);
    auto qs = points(q, L.t, L.t, L.N()); auto cs = s.columns(j, 16 * L.w, L.N(), qs);
    F u = dot(h.data(), Xt(z, ONE, L.H).data(), L.H); vector<Eqn> Q{{ONE, z, int(L.lm)}};
    for (u32 a = 0; a < L.t3; a++) {
      F t; for (int i = 0; i < 4; i++) t += frobBy32(lam(frobBy32(chi[1 + a], i)) * fc[4 * a + i], 4 - i);
      u += q[L.t + nw + a] * t; Q.push_back({q[L.t + nw + a], chi[1 + a], 0});
    }
    for (u32 i = 0; i < L.t; i++) { F x = om(qs[i]); u += q[i] * trB(lam(x) * dot(eY.data(), columnWords(L.w, cs[i]).data(), L.w)); Q.push_back({q[i], x, 0}); }
    V sg = switchRounds(s, 2, 32, u); u32 words = (L.k() + (4u << L.lm) + 8) / 4;
    return Claim{u, [=, &M](const V& eY2, const V& y2, const V& h2) { return upperForm(words, M, y, Q, sg, eY2, y2, h2); }};
  });
}
/// All of a block proof after sid; front(l) runs steps 1 to 3 on 2^l sites.
inline void checkBack(Stream& s, const Shape& E, const function<Front(int)>& front) {
  levels(s, E, 0, [&] {
    Front a = front(lg(E.J)); tower(s, a);
    F v = a.v + onConstant(a.UF, 3); V sg = switchRounds(s, 7, 1, v), U = a.UF, r = a.r;
    for (int i = 0; i < 1600; i++) U[i] += a.UB[i];
    return Claim{v, [=, &E](const V& eY, const V& y, const V& h) { return firstForm(E, E.levels[0], r, U, sg, eY, y, h); }};
  });
  s.end();
}
}
