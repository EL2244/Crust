// The prover's steps 1 and 2 for the many-message scheme. Included by text.h if MANY is defined.
#pragma once
#include "layout.h"
namespace sig {
using std::vector;
typedef vector<u128> PV_;
struct Ring {
  Form form;
  const Matrix &A;
  int L;
  long n, rows;
  const u64 *W;
  vector<int32_t> x, w, s; // per row: 4096, 1536 and 512 integers
  vector<int16_t> t, z;    // 1536 and 256
  vector<u64> slack;
  Ring(Form f, const Matrix &A, int L, const u64 *W) : form(f), A(A), L(L), n(1l << L), rows(W ? ROWS * n : 0), W(W), x(rows * 4096), w(rows * 1536), s(rows * 512), t(rows * 1536), z(rows * 256), slack(rows) {}
  void decode() {
    const Layout &y = LAY[form];
    vector<u64> b(8 * y.stride);
    for (long g = 0; g < n / 8; g++)
      for (int r = 0; r < ROWS; r++) {
        for (int i = 0; i < y.stride; i++) for (int l = 0; l < 8; l++) b[l * y.stride + i] = W[(r * y.stride + i) * n + 8 * g + l];
        for (int l = 0; l < 8; l++) {
          const u64 *p = &b[l * y.stride];
          long v = ROWS * (8 * g + l) + r;
          auto bit = [&](int word, int i) { return (int)(p[word + i / 64] >> i % 64 & 1); };
          for (int i = 0; i < 4096; i++) x[v * 4096 + i] = ((const uint16_t *)p)[i] + (bit(y.x16, i) << 16) - (i < 2560 ? 1 << 16 : (1 - bit(y.x17, i - 2560)) << 17);
          for (int i = 0; i < 1536; i++) w[v * 1536 + i] = ((const u8 *)(p + y.w))[i], t[v * 1536 + i] = 0;
          for (int h = 0; h < 84; h++) for (int i = 0; i < 256; i++) t[v * 1536 + 256 * (h % 6) + i] |= (((const u8 *)(p + y.t))[256 * (h / 8) + i] >> h % 8 & 1) << h / 6;
          for (int i = 0; i < 256; i++) z[v * 256 + i] = bit(y.z, i) + 2 * bit(y.z, 256 + i) + 4 * bit(y.z, 512 + i) - 8 * bit(y.z, 768 + i);
          for (int i = 0; i < 512; i++) s[v * 512 + i] = ((const uint16_t *)(p + y.slo))[i] + (bit(y.shi, i) << 16) + bit(y.shi, 512 + i) * S_TOP;
          slack[v] = p[y.n];
        }
      }
    rn.clear(), rm.clear(), rd.clear(), rj.clear(), ri.clear();
  }
  // Step 1, as in ring.h. The sums over rows hold x (ten polynomials and z0, then the linear rest of the eight equations), and z0 t1.
  enum { XS = 0, ZS = 2560, LS = 2816, PS = 4864, N = 6400 };
  PV_ e1, e2, rho, om;
  vector<i64> S, Qs;
  vector<i128> quotient(const u128 *coin) {
    long na = rows / 64;
    e1.assign(coin, coin + na), e2.assign(coin + na, coin + na + 64), rho.assign(coin + na + 64, coin + na + 72);
    om.assign(coin + na + 72, coin + na + 72 + (form == TOP ? 32 : 256));
    S.assign(31 * N, 0);
    vector<i64> P(16 * N);
    vector<int32_t> y(N), pair(512);
    for (long a = 0; a < na; a++) {
      std::fill(P.begin(), P.end(), 0);
      for (int b = 0; b < 64; b++) {
        long v = 64 * a + b;
        memcpy(&y[XS], &x[v * 4096], 4 * 2560);
        for (int i = 0; i < 256; i++) y[ZS + i] = z[v * 256 + i];
        for (int i = 0; i < 1536; i++) y[LS + i] = x[v * 4096 + 2560 + i] - GAM * w[v * 1536 + i];
        for (int i = 0; i < 512; i++) y[LS + 1536 + i] = T1 - s[v * 512 + i];
        for (int k = 0; k < 6; k++) { // two terms of the product at a time
          const int16_t *u = &t[v * 1536 + 256 * k];
          auto at = [&](int i) { return (uint16_t)(i < 256 ? -u[i] : u[i - 256]); };
          for (int i = 1; i < 512; i++) pair[i] = at(i) | at(i - 1) << 16;
          V c[16] = {};
          for (int d = 0; d < 256; d += 2) {
            V m = _mm512_set1_epi32(*(const int32_t *)&z[v * 256 + d]);
            for (int i = 0; i < 16; i++) c[i] = _mm512_dpwssd_epi32(c[i], m, VL(&pair[256 - d + 16 * i]));
          }
          for (int i = 0; i < 16; i++) VS(&y[PS + 256 * k + 16 * i], c[i]);
        }
        V m[16];
        for (int e = 0; e < 16; e++) m[e] = _mm512_set1_epi64(sbyte(e2[b], e));
        for (int i = 0; i < N; i += 8) {
          V u = _mm512_cvtepi32_epi64(_mm256_loadu_si256((__m256i *)&y[i]));
          for (int e = 0; e < 16; e++) VS(&P[16 * i + 8 * e], _mm512_add_epi64(VL(&P[16 * i + 8 * e]), _mm512_mul_epi32(u, m[e])));
        }
      }
      for (int i = 0; i < N; i += 8) for (int e = 0; e < 16; e++) for (int f = 0; f < 16; f++) {
        i64 *o = &S[(e + f) * N + i];
        VS(o, _mm512_add_epi64(VL(o), _mm512_mullo_epi64(VL(&P[16 * i + 8 * e]), _mm512_set1_epi64(sbyte(e1[a], f)))));
      }
    }
    u64 qi = 1;
    for (int i = 0; i < 6; i++) qi *= 2 - Q * qi;
    Qs.assign(31 * 2048, 0);
    vector<i64> zz(512), wave(256 * 128);
    for (int u = 0; u < 256; u++) for (int a = 0; a < 128; a++) wave[128 * u + a] = A.wave(a, u);
    for (int e = 0; e < 31; e++) {
      i64 *o = &Qs[e * 2048], *y = &S[e * N];
      for (int i = 0; i < 2048; i++) o[i] = y[LS + i] - (i < 1536 ? DEL * y[PS + i] : 0);
      for (int j = 0; j < 11; j++) {
        for (int i = 0; i < 256; i++) zz[256 + i] = y[256 * j + i], zz[i] = -zz[256 + i];
        for (int k = 0; k < 6; k++) for (int i = 0; i < 256; i += 64) {
          V c[8] = {};
          for (int d = 0; d < 256; d++) {
            V m = _mm512_set1_epi64(A.at(k, j)[d]);
            for (int u = 0; u < 8; u++) c[u] = _mm512_add_epi64(c[u], _mm512_mullo_epi64(m, VL(&zz[256 - d + i + 8 * u])));
          }
          for (int u = 0; u < 8; u++) VS(o + 256 * k + i + 8 * u, _mm512_add_epi64(VL(o + 256 * k + i + 8 * u), c[u]));
        }
      }
      for (int h = 0; h < 4; h++) for (int d = 0; d < 256; d++) { i64 c = zz[256 + d - 64 * h]; for (int a = 0; a < 128; a++) o[1536 + 128 * h + a] += c * wave[128 * d + a]; }
      for (int i = 0; i < 2048; i++) o[i] *= qi;
    }
    int dw = form == TOP ? 31 : 16;
    vector<i128> o(45 + dw), r(46);
    for (int i = 0; i < 256; i++) {
      std::fill(r.begin(), r.end(), 0);
      for (int k = 0; k < 8; k++) for (int e = 0; e < 31; e++) for (int f = 0; f < 16; f++) r[e + f] += (i128)Qs[e * 2048 + 256 * k + i] * sbyte(rho[k], f);
      int u[31] = {};
      for (int e = 0; e < 16; e++)
        if (form == TOP) for (int f = 0; f < 16; f++) u[e + f] += sbyte(om[i >> 4], e) * sbyte(om[16 + (i & 15)], f);
        else u[e] = sbyte(om[i], e);
      for (int e = 0; e < 46; e++) for (int f = 0; f < dw; f++) o[e + f] += r[e] * u[f];
    }
    return o;
  }
  // Step 2
  PV_ e, X[2], eta, zeta, G, G2, xp, rn, rm, rd, rj, ri;
  u128 flat, tau = 0;
  u128 ev(const i64 *p, long st) { u128 c = 0; for (int k = 0; k < 31; k++) c = padd(c, pmul(xp[k], pint(p[k * st]))); return c; }
  void at(u128 c) {
    for (auto *v : {&e1, &e2, &rho, &om}) for (auto &a : *v) a = pbytes(a, c);
    e.resize(rows);
    for (long v = 0; v < rows; v++) e[v] = pmul(e1[v / 64], e2[v % 64]);
    xp.assign(31, 1);
    for (int k = 1; k < 31; k++) xp[k] = pmul(xp[k - 1], c);
    X[0].resize(256), X[1].assign(256, 0);
    for (int i = 0; i < 256; i++) {
      X[0][i] = form == TOP ? pmul(om[i >> 4], om[16 + (i & 15)]) : om[i];
      for (int k = 0; k < 8; k++) X[1][i] = padd(X[1][i], pmul(rho[k], ev(&Qs[256 * k + i], 2048)));
      X[1][i] = pmul(X[1][i], Q);
    }
  }
  static void fold(PV_ &a, u128 c) { long h = a.size() / 2; for (long i = 0; i < h; i++) a[i] = pmix(a[2 * i], a[2 * i + 1], c); a.resize(h); }
  static void mul2(u128 a0, u128 a1, u128 b0, u128 b1, u128 *o) {
    u128 p = pmul(a0, b0), r = pmul(psub(a1, a0), psub(b1, b0));
    o[0] = padd(o[0], p), o[1] = padd(o[1], psub(psub(pmul(a1, b1), p), r)), o[2] = padd(o[2], r);
  }
  static void pairs(const PV_ &a, const PV_ &b, u128 *o) { for (size_t i = 0; i < a.size(); i += 2) mul2(a[i], a[i + 1], b[i], b[i + 1], o); }
  void coef_pair(u128 *o) { o[0] = o[1] = o[2] = 0; pairs(X[0], X[1], o); }
  void fold_i(u128 c) { fold(X[0], c), fold(X[1], c), rn.push_back(c); }

  // The sum over rows of e |x|^2, round by round on the index of x, low bit first. The first five rounds use a 32 x 32 matrix of inner products.
  PV_ gram, xf;
  int done;
  void begin_norm() {
    vector<PSum> g(1024);
    vector<i64> c(1024);
    for (long v = 0; v < rows; v++) {
      const int32_t *p = &x[v * 4096];
      for (int a = 0; a < 32; a += 4) {
        V u[4][4] = {};
        for (int h = 0; h < 128; h++) {
          V y[4];
          for (int i = 0; i < 4; i++) y[i] = _mm512_cvtepi32_epi64(_mm256_loadu_si256((__m256i *)(p + 32 * h + 8 * i)));
          for (int b = 0; b < 4; b++) { V m = _mm512_set1_epi64(p[32 * h + a + b]); for (int i = 0; i < 4; i++) u[b][i] = _mm512_add_epi64(u[b][i], _mm512_mul_epi32(m, y[i])); }
        }
        for (int b = 0; b < 4; b++) for (int i = 0; i < 4; i++) VS(&c[32 * (a + b) + 8 * i], u[b][i]);
      }
      for (int a = 0; a < 32; a++) for (int b = a; b < 32; b++) g[32 * a + b].add(e[v], c[32 * a + b]);
    }
    gram.resize(1024), done = 0;
    for (int a = 0; a < 32; a++) for (int b = a; b < 32; b++) gram[32 * a + b] = gram[32 * b + a] = g[32 * a + b].get();
  }
  u128 norm() { u128 c = 0; for (int a = 0; a < 32; a++) c = padd(c, gram[33 * a]); return c; }
  void coef_norm(u128 f, u128 *o) { // adds f times the round polynomial
    u128 c[3] = {};
    if (done < 5)
      for (int a = 0; a < 32 >> done; a += 2) { u128 p = gram[33 * a], q = gram[33 * a + 1], r = gram[33 * a + 33]; c[0] = padd(c[0], p), c[1] = padd(c[1], pmul(2, psub(q, p))), c[2] = padd(c[2], psub(padd(p, r), padd(q, q))); }
    else {
      long m = 4096 >> done;
      for (long v = 0; v < rows; v++) {
        u128 p = 0, r = 0, q = 0;
        for (long i = 0; i < m; i += 2) { u128 a = xf[v * m + i], d = psub(xf[v * m + i + 1], a); p = padd(p, pmul(a, a)), q = padd(q, pmul(a, d)), r = padd(r, pmul(d, d)); }
        c[0] = padd(c[0], pmul(e[v], p)), c[1] = padd(c[1], pmul(e[v], padd(q, q))), c[2] = padd(c[2], pmul(e[v], r));
      }
    }
    for (int i = 0; i < 3; i++) o[i] = padd(o[i], pmul(f, c[i]));
  }
  void fold_norm(u128 c) {
    ri.push_back(c);
    if (done++ >= 5) return fold(xf, c);
    int m = 32 >> done;
    for (int a = 0; a < 2 * m; a++) for (int b = 0; b < m; b++) gram[32 * a + b] = pmix(gram[32 * a + 2 * b], gram[32 * a + 2 * b + 1], c);
    for (int a = 0; a < m; a++) for (int b = 0; b < m; b++) gram[32 * a + b] = pmix(gram[64 * a + b], gram[64 * a + 32 + b], c);
    if (done < 5) return;
    auto u = peq(&ri[0], 5);
    xf.resize(rows * 128);
    for (long i = 0; i < rows * 128; i++) { PSum y; for (int a = 0; a < 32; a++) y.add(u[a], x[32 * i + a]); xf[i] = y.get(); }
  }

  // G[m][d] is what eta(m + d) multiplies, and G2[m][d] what zeta(d - m) multiplies. In the clear, only the product z0 t1 is there, with m on t1.
  PV_ tb, Ab, Tb, Xs, ct;
  static void waves(const Matrix &A, const u128 *rn, const u128 *rho, PV_ &Tb, PV_ &ct) {
    auto u = peq(rn, 7);
    Tb.resize(256), ct.resize(4);
    for (int d = 0; d < 256; d++) { PSum c; for (int a = 0; a < 128; a++) c.add(u[a], A.wave(a, d)); Tb[d] = c.get(); }
    for (int h = 0; h < 4; h++) ct[h] = pmul(rho[6 + h / 2], h & 1 ? rn[7] : psub(1, rn[7]));
  }
  static void columns(const Matrix &A, const u128 *rho, PV_ &Ab) {
    Ab.resize(2816);
    for (int i = 0; i < 2816; i++) { PSum c; for (int k = 0; k < 6; k++) c.add(rho[k], A.at(k, i / 256)[i % 256]); Ab[i] = c.get(); }
  }
  void begin_m(u128 merge) {
    tau = merge;
    auto u = peq(&rn[0], 8);
    eta.resize(512);
    for (int i = 0; i < 256; i++) eta[i] = u[i], eta[256 + i] = pneg(u[i]);
    tb.resize(rows * 256);
    vector<u64> g(256 * 768), y(64 * 768), all(768);
    for (long v0 = 0; v0 < rows; v0 += 64) {
      for (long v = v0; v < v0 + 64; v++) for (int d = 0; d < 256; d++) {
        PSum c;
        for (int k = 0; k < 6; k++) c.add(rho[k], t[v * 1536 + 256 * k + d]);
        u128 a = pmul(e[v], tb[v * 256 + d] = c.get());
        for (int h = 0; h < 3; h++) all[256 * h + d] += y[768 * (v - v0) + 256 * h + d] = (u64)(a >> 43 * h) & ((1ul << 43) - 1);
      }
      for (int m = 0; m < 256; m += 4) for (int d = 0; d < 768; d += 48) { // (z0 + 8) times limbs of 43 bits
        V c[4][6];
        for (int a = 0; a < 4; a++) for (int b = 0; b < 6; b++) c[a][b] = VL(&g[768 * (m + a) + d + 8 * b]);
        for (int v = 0; v < 64; v++) for (int a = 0; a < 4; a++) {
          V h = _mm512_set1_epi64(z[(v0 + v) * 256 + m + a] + 8);
          for (int b = 0; b < 6; b++) c[a][b] = _mm512_madd52lo_epu64(c[a][b], h, VL(&y[768 * v + d + 8 * b]));
        }
        for (int a = 0; a < 4; a++) for (int b = 0; b < 6; b++) VS(&g[768 * (m + a) + d + 8 * b], c[a][b]);
      }
    }
    G.resize(65536);
    for (int m = 0; m < 256; m++) for (int d = 0; d < 256; d++) {
      auto limb = [&](int h) { return (i128)(i64)(g[768 * m + 256 * h + d] - 8 * all[256 * h + d]); };
      G[form == TOP ? 256 * m + d : 256 * d + m] = pmul(M - DEL, padd(padd(pint(limb(0)), pint(limb(1) << 43)), pmul(pint(limb(2)), (u128)1 << 86)));
    }
    columns(A, &rho[0], Ab), waves(A, &rn[0], &rho[0], Tb, ct);
    flat = X[1][0];
    if (form == TOP) {
      zeta.assign(512, 0), G2.resize(65536), begin_norm();
      for (int h = 0; h < 4; h++) zeta[256 + 64 * h] = ct[h], zeta[64 * h] = pneg(ct[h]); // zeta[256 + d - m]
      for (int m = 0; m < 256; m++) {
        for (int j = 0; j < 11; j++) { u128 a = ev(&S[256 * j + m], N); for (int d = 0; d < 256; d++) G[256 * m + d] = padd(G[256 * m + d], pmul(a, Ab[256 * j + d])); if (j == 10) for (int d = 0; d < 256; d++) G2[256 * m + d] = pmul(a, Tb[d]); }
        for (int k = 0; k < 8; k++) G[256 * m] = padd(G[256 * m], pmul(rho[k], ev(&S[LS + 256 * k + m], N)));
        for (int h = 0; h < 4; h++) { int d = m + 64 * h & 255; flat = psub(flat, pmul(zeta[256 + d - m], G2[256 * m + d])); }
      }
      flat = psub(flat, pmul(tau, norm()));
    }
    for (int m = 0; m < 256; m++) for (int d = 0; d < 256; d++) flat = psub(flat, pmul(eta[m + d], G[256 * m + d]));
  }
  void coef_m(u128 *o) {
    int s = 1 << rm.size();
    o[0] = flat, o[1] = pneg(flat), o[2] = 0;
    for (int m = 0; m < 128 / s; m++) for (int d = 0; d < 256; d++) {
      mul2(eta[2 * s * m + d], eta[2 * s * m + d + s], G[512 * m + d], G[512 * m + 256 + d], o);
      if (form == TOP) if (int i = 256 + d - 2 * s * m; zeta[i] | zeta[i - s]) mul2(zeta[i], zeta[i - s], G2[512 * m + d], G2[512 * m + 256 + d], o);
    }
    if (form == TOP) coef_norm(tau, o);
  }
  void fold_m(u128 c) {
    int s = 1 << rm.size();
    for (int i = 0; i + s < 512; i++) eta[i] = pmix(eta[i], eta[i + s], c);
    for (auto *g : {&G, &G2}) if (g->size()) for (int m = 0; m < 128 / s; m++) for (int d = 0; d < 256; d++) (*g)[256 * m + d] = pmix((*g)[512 * m + d], (*g)[512 * m + 256 + d], c);
    if (form == TOP) { for (int i = 511; i >= s; i--) zeta[i] = pmix(zeta[i], zeta[i - s], c); fold_norm(c); }
    flat = pmul(flat, psub(1, c)), rm.push_back(c);
  }
  // Under a top: rounds on d, and then on the number j of the polynomial of x
  PV_ Y[2], Aj, xs, wd, Ad, Cd;
  u128 sq, H, Z, ed;
  void begin_d() {
    X[0].assign(&eta[0], &eta[256]), X[1].assign(&G[0], &G[256]), Y[0].assign(&zeta[256], &zeta[0] + 512), Y[1].assign(&G2[0], &G2[256]);
    u128 c[3] = {};
    coef_norm(tau, c), sq = padd(padd(c[0], c[0]), padd(c[1], c[2])), flat = padd(flat, sq);
  }
  void coef_d(u128 *o) { coef_pair(o), pairs(Y[0], Y[1], o), o[0] = padd(o[0], flat), o[1] = psub(o[1], flat); }
  void fold_d(u128 c) { for (auto *v : {X, X + 1, Y, Y + 1}) fold(*v, c); flat = pmul(flat, psub(1, c)), sq = pmul(sq, psub(1, c)), rd.push_back(c); }
  void begin_j() {
    wd = peq(&rd[0], 8), H = X[0][0], Z = Y[0][0], ed = wd[0], Aj.assign(17, 0), xs.assign(16, 0), Ad.resize(128), Cd.resize(128);
    for (int p = 0; p < 128; p++) { PSum a, c; for (int d = 0; d < 256; d++) a.add(wd[d], A.held(p, d)), c.add(wd[d], A.wave(p, d)); Ad[p] = a.get(), Cd[p] = c.get(); }
    for (int k = 0; k < 6; k++) { for (int j = 0; j < 11; j++) { u128 &a = Aj[j < 10 ? j : 16]; a = padd(a, pmul(rho[k], Ad[8 * j + k])); } Aj[10 + k] = pmul(rho[k], ed); }
    beta = Aj[16], Aj.resize(16), theta = 0;
    for (int d = 0; d < 256; d++) theta = padd(theta, pmul(wd[d], Tb[d]));
    for (long v = 0; v < rows; v++) for (int j = 0; j < 16; j++) xs[j] = padd(xs[j], pmul(e[v], xf[16 * v + j]));
    flat = padd(psub(flat, sq), padd(pmul(H, X[1][0]), pmul(Z, Y[1][0])));
    X[0] = Aj, X[1] = xs;
    for (int j = 0; j < 16; j++) flat = psub(flat, pmul(X[0][j] = pmul(H, Aj[j]), xs[j]));
  }
  u128 beta, theta;
  void coef_j(u128 *o) { coef_pair(o), coef_norm(pmul(tau, ed), o), o[0] = padd(o[0], flat), o[1] = psub(o[1], flat); }
  void fold_j(u128 c) { fold(X[0], c), fold(X[1], c), fold_norm(c), flat = pmul(flat, psub(1, c)), rj.push_back(c); }
  void opened(u128 *o) { auto u = peq(&rj[0], 4); o[0] = 0, o[1] = beta, o[2] = theta; for (int j = 0; j < 10; j++) o[0] = padd(o[0], pmul(u[j], Aj[j])); }

  // The weights of the integers in Lambda, in the clear
  PV_ wx, wz, wl, wc, wm;
  u128 wn, c0;
  void weights(u128 et) {
    auto u = peq(&rn[0], 8);
    wm = peq(&rm[0], 8), wx.resize(2816), wz.resize(256), wl.resize(2048), wc.resize(256);
    for (int j = 0; j < 11; j++) for (int m = 0; m < 256; m++) {
      u128 p = 0, q = 0;
      for (int d = 0; d + m < 256; d++) p = padd(p, pmul(u[m + d], Ab[256 * j + d]));
      for (int d = 256 - m; d < 256; d++) q = padd(q, pmul(u[m + d - 256], Ab[256 * j + d]));
      wx[256 * j + m] = pmul(wm[0], psub(p, q));
    }
    for (int m = 0; m < 256; m++) {
      u128 c = 0;
      for (int h = 0; h < 4; h++) { u128 y = pmul(ct[h], Tb[m + 64 * h & 255]); c = m + 64 * h < 256 ? padd(c, y) : psub(c, y); }
      wz[m] = padd(wx[2560 + m], pmul(wm[0], c)), wc[m] = pmul(M - DEL, eta[m]);
    }
    for (int i = 0; i < 2048; i++) wl[i] = pmul(pmul(wm[0], rho[i / 256]), u[i % 256]);
    wn = pneg(pmul(et, et));
  }
  // The rounds on the rows: e (f a b + Lambda + g x^2), and under a top the terms that check the matrix and the table
  PV_ T[8]; // a, b, Lambda, x, then weights and values of the two terms
  u128 f, g;
  void begin_rows(u128 mu) {
    for (auto &v : T) v.assign(rows, 0);
    bool top = form == TOP;
    if (top) {
      wm = peq(&rm[0], 8), c0 = peq(&rj[0], 4)[0], f = pmul(pmul(c0, H), M - DEL), g = pmul(tau, ed), wn = pmul(pmul(c0, g), wm[0]), wl.resize(2048);
      for (int i = 0; i < 2048; i++) wl[i] = pmul(pmul(pmul(c0, H), pmul(ed, rho[i / 256])), wm[i % 256]);
    } else weights(mu), f = 1, g = mu;
    u128 cz = top ? pmul(c0, padd(pmul(H, beta), pmul(Z, theta))) : 0;
    for (long v = 0; v < rows; v++) {
      PSum a, l;
      u128 b = 0;
      for (int i = 0; i < 256; i++) a.add((top ? wm : wc)[i], z[v * 256 + i]), b = padd(b, pmul((top ? wd : wm)[i], tb[v * 256 + i]));
      for (int i = 0; i < 1536; i++) l.add(wl[i], (top ? 0 : x[v * 4096 + 2560 + i]) - GAM * w[v * 1536 + i]);
      for (int i = 0; i < 512; i++) l.add(wl[1536 + i], T1 - s[v * 512 + i]);
      if (!top) { for (int i = 0; i < 2560; i++) l.add(wx[i], x[v * 4096 + i]); for (int i = 0; i < 256; i++) l.add(wz[i], z[v * 256 + i]); }
      T[top ? 0 : 1][v] = a.get(), T[top ? 1 : 0][v] = b, T[3][v] = xf[v];
      T[2][v] = padd(padd(l.get(), pmul(wn, psub(slack[v], B2))), top ? padd(pmul(X[0][0], xf[v]), pmul(cz, T[0][v])) : 0);
    }
    if (top) {
      auto u = peq(&rj[0], 4), y = peq(&rn[0], 7);
      u128 m2 = pmul(mu, mu);
      for (int p = 0; p < 128; p++) { if (p % 8 < 6 && p < 88) T[4][ROWS * p] = pmul(rho[p % 8], p < 80 ? pmul(mu, u[p / 8]) : m2); T[6][ROWS * p] = pmul(pmul(m2, mu), y[p]); }
      for (long v = 0; v < rows; v++) T[5][v] = Ad[v / ROWS % 128], T[7][v] = Cd[v / ROWS % 128];
    }
  }
  void coef_rows(u128 *o) {
    o[0] = o[1] = o[2] = o[3] = 0;
    for (long i = 0; i < (long)e.size(); i += 2) {
      u128 p[3] = {}, d = psub(e[i + 1], e[i]);
      mul2(pmul(f, T[0][i]), pmul(f, T[0][i + 1]), T[1][i], T[1][i + 1], p), mul2(pmul(g, T[3][i]), pmul(g, T[3][i + 1]), T[3][i], T[3][i + 1], p);
      p[0] = padd(p[0], T[2][i]), p[1] = padd(p[1], psub(T[2][i + 1], T[2][i]));
      for (int k = 0; k < 3; k++) o[k] = padd(o[k], pmul(e[i], p[k])), o[k + 1] = padd(o[k + 1], pmul(d, p[k]));
      mul2(T[4][i], T[4][i + 1], T[5][i], T[5][i + 1], o), mul2(T[6][i], T[6][i + 1], T[7][i], T[7][i + 1], o);
    }
  }
  void fold_rows(u128 c) { fold(e, c); for (auto &v : T) fold(v, c); }
};
} // namespace sig
