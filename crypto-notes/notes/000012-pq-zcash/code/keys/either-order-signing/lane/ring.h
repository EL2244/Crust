// The prover's steps 1 and 2: integers, and the prime field.
#pragma once
#include "layout.h"
namespace sig {
using std::vector;
typedef vector<u128> KV_;
// Inner products of fixed weights, cut into N limbs, with four rows of integers x for which x + off has at most 24 bits (N = 5) or 20 (N = 4)
template <int N> struct Dot {
  enum { BITS_ = N == 5 ? 28 : 32 };
  vector<u64> w;
  long n;
  int off;
  u128 base = 0;
  Dot(const KV_ &a, int off) : w(N * a.size()), n(a.size()), off(off) {
    for (long i = 0; i < n; i++) { base = padd(base, a[i]); for (int u = 0; u < N; u++) w[i / 8 * 8 * N + 8 * u + i % 8] = (u64)(a[i] >> BITS_ * u) & (1ul << BITS_) - 1; }
    base = pneg(pmul(base, off));
  }
  static V load(const int32_t *p) { return _mm512_cvtepi32_epi64(_mm256_loadu_si256((const __m256i *)p)); }
  static V load(const int16_t *p) { return _mm512_cvtepi16_epi64(_mm_loadu_si128((const __m128i *)p)); }
  template <class T> void rows(const T *x, u128 *o) {
    V s[4][N] = {};
    for (long i = 0; i < n; i += 8) U_ for (int r = 0; r < 4; r++) {
      V y = _mm512_add_epi64(load(x + r * n + i), _mm512_set1_epi64(off));
      U_ for (int u = 0; u < N; u++) s[r][u] = _mm512_madd52lo_epu64(s[r][u], y, VL(&w[i * N + 8 * u]));
    }
    for (int r = 0; r < 4; r++) { o[r] = base; for (int u = 0; u < N; u++) o[r] = padd(o[r], pmul((u64)_mm512_reduce_add_epi64(s[r][u]), (u128)1 << BITS_ * u)); }
  }
};
struct Ring {
  Form form;
  const Matrix &A;
  int L;          // 2^L slots
  long n, rows;
  const u64 *W;   // W[word * n + slot]
  vector<int32_t> z, lin; // per row: z; 2 gamma2 w1 + u
  vector<int16_t> t;
  vector<int8_t> c;
  Ring(Form f, const Matrix &A, int L, const u64 *W) : form(f), A(A), L(L), n(1l << L), rows(ROWS * n), W(W), z(rows * 1792), lin(rows * 2048), t(rows * 2048), c(rows * 256) {}
  // row number 2 j + s is row s of slot j
  void decode() {
    const Layout &y = LAY[form];
    rn.clear(), rm.clear(), rd.clear();
    vector<u64> b(8 * y.stride);
    auto wide = [](const void *lo, const void *hi, int top, int off) { // sixteen integers from 16 low bits and a nibble each
      V h = _mm512_and_si512(_mm512_srlv_epi32(_mm512_permutexvar_epi32(_mm512_setr_epi32(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1), _mm512_set1_epi64(*(const u64 *)hi)),
                                               _mm512_setr_epi32(0, 4, 8, 12, 16, 20, 24, 28, 0, 4, 8, 12, 16, 20, 24, 28)), _mm512_set1_epi32(15));
      if (!lo) return _mm512_mullo_epi32(h, _mm512_set1_epi32(top));
      V x = _mm512_add_epi32(_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)lo)), _mm512_slli_epi32(_mm512_and_si512(h, _mm512_set1_epi32(7)), 16));
      return _mm512_sub_epi32(_mm512_mask_add_epi32(x, _mm512_test_epi32_mask(h, _mm512_set1_epi32(8)), x, _mm512_set1_epi32(top)), _mm512_set1_epi32(off));
    };
    for (long g = 0; g < n / 8; g++)
      for (int s = 0; s < ROWS; s++) {
        for (int w = 0; w < y.stride; w += 8) {
          V x[8];
          U_ for (int i = 0; i < 8; i++) x[i] = VL(&W[(s * y.stride + w + i) * n + 8 * g]), _mm_prefetch((const char *)&W[(s * y.stride + w + i) * n + 8 * g + 8], _MM_HINT_T1);
          t8(x);
          U_ for (int l = 0; l < 8; l++) VS(&b[l * y.stride + w], x[l]);
        }
        for (int l = 0; l < 8; l++) {
          const u64 *r = &b[l * y.stride];
          long v = ROWS * (8 * g + l) + s;
          for (int i = 0; i < 112; i++) VS(&z[v * 1792 + 16 * i], wide(r + y.zlo + 4 * i, r + y.zhi + i, Z_TOP, ZB));
          for (int i = 0; i < 128; i++) VS(&lin[v * 2048 + 16 * i], _mm512_add_epi32(wide(r + y.ulo + 4 * i, r + y.uhi + i, U_TOP, UB - 1), wide(0, r + y.w + i, TWO_GAMMA2, 0)));
          for (int i = 0; i < 256; i += 32) {
            V p[10];
            for (int q = 0; q < 10; q++) p[q] = _mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i *)((const u8 *)(r + y.t) + 256 * q + i)));
            for (int k = 0; k < 8; k++) { V x = ZE; U_ for (int q = 0; q < 10; q++) x = _mm512_mask_add_epi16(x, _mm512_test_epi16_mask(p[q], _mm512_set1_epi16(1 << k)), x, _mm512_set1_epi16(1 << q)); VS(&t[v * 2048 + 256 * k + i], x); }
          }
          for (int d = 0; d < 256; d++) { int x = r[y.c + d / 32] >> 2 * (d % 32) & 3; c[v * 256 + d] = (x & 1) - (x >> 1); }
        }
      }
  }
  // Step 1. The coins are e' (rows / 64), e'' (64), rho (8) and omega (256, or 16 + 16 under a top).
  vector<u128> e1, e2, rho, om;
  vector<i64> Zs, Qs; // coefficients of X^0..X^30 of the sums over rows: z, and the quotient of the error by q
  vector<i128> quotient(const u128 *coin) {
    long na = rows / 64;
    e1.assign(coin, coin + na), e2.assign(coin + na, coin + na + 64), rho.assign(coin + na + 64, coin + na + 72);
    om.assign(coin + na + 72, coin + na + 72 + (form == TOP ? 32 : 256));
    enum { N = 1792 + 2048 };
    i64 by[64 * 16];
    for (int i = 0; i < 64 * 16; i++) by[i] = sbyte(e2[i / 16], i % 16);
    vector<i64> S(31 * N), P(16 * N);
    vector<int32_t> x(64 * N);
    for (long a = 0; a < na; a++) {
      for (int b = 0; b < 64; b++) {
        long v = 64 * a + b;
        int at[256], m = 0, plus;
        for (int d = 0; d < 256; d++) if (c[v * 256 + d] > 0) at[m++] = 256 - d;
        plus = m;
        for (int d = 0; d < 256; d++) if (c[v * 256 + d] < 0) at[m++] = 256 - d;
        memcpy(&x[b * N], &z[v * 1792], 4 * 1792);
        for (int k = 0; k < 8; k++) { // 2^13 c t1 + lin, with 32 terms of c t1 at a time in 16 bits
          alignas(64) int16_t tt[512];
          int32_t *o = &x[b * N + 1792 + 256 * k];
          memcpy(o, &lin[v * 2048 + 256 * k], 1024);
          for (int i = 0; i < 256; i++) tt[256 + i] = t[v * 2048 + 256 * k + i], tt[i] = -tt[256 + i];
          for (int j = 0; j < m;) {
            V s[8] = {};
            for (int end = std::min(m, j + 32); j < end; j++)
              if (j < plus) U_ for (int u = 0; u < 8; u++) s[u] = _mm512_add_epi16(s[u], VL(tt + at[j] + 32 * u));
              else U_ for (int u = 0; u < 8; u++) s[u] = _mm512_sub_epi16(s[u], VL(tt + at[j] + 32 * u));
            U_ for (int u = 0; u < 16; u++) VS(o + 16 * u, _mm512_add_epi32(VL(o + 16 * u), _mm512_slli_epi32(_mm512_cvtepi16_epi32(u & 1 ? _mm512_extracti64x4_epi64(s[u / 2], 1) : _mm512_castsi512_si256(s[u / 2])), 13)));
          }
        }
      }
      for (int i = 0; i < N; i += 8) {
        V s[16] = {};
        for (int b = 0; b < 64; b++) { V y = _mm512_cvtepi32_epi64(_mm256_loadu_si256((__m256i *)&x[b * N + i])); U_ for (int e = 0; e < 16; e++) s[e] = _mm512_add_epi64(s[e], _mm512_mul_epi32(y, _mm512_set1_epi64(by[16 * b + e]))); }
        U_ for (int e = 0; e < 16; e++) VS(&P[16 * i + 8 * e], s[e]);
      }
      for (int i = 0; i < N; i += 8)
        for (int f = 0; f < 31; f++) {
          V s = VL(&S[f * N + i]);
          for (int e = std::max(0, f - 15); e <= std::min(f, 15); e++) s = _mm512_add_epi64(s, _mm512_mullo_epi64(VL(&P[16 * i + 8 * e]), _mm512_set1_epi64(sbyte(e1[a], f - e))));
          VS(&S[f * N + i], s);
        }
    }
    // the error modulo 2^64 determines its quotient by q
    u64 qi = 1;
    for (int i = 0; i < 6; i++) qi *= 2 - Q * qi;
    Zs.assign(31 * 1792, 0), Qs.assign(31 * 2048, 0);
    vector<i64> zz(512);
    for (int e = 0; e < 31; e++) {
      memcpy(&Zs[e * 1792], &S[e * N], 8 * 1792);
      for (int i = 0; i < 2048; i++) Qs[e * 2048 + i] = -S[e * N + 1792 + i];
      for (int j = 0; j < 7; j++) {
        for (int i = 0; i < 256; i++) zz[256 + i] = Zs[e * 1792 + 256 * j + i], zz[i] = -zz[256 + i];
        for (int k = 0; k < 8; k++)
          for (int i = 0; i < 256; i += 64) {
            V s[8] = {};
            for (int d = 0; d < 256; d++) {
              V m = _mm512_set1_epi64(A.at(k, j)[d]);
              for (int u = 0; u < 8; u++) s[u] = _mm512_add_epi64(s[u], _mm512_mullo_epi64(m, VL(&zz[256 - d + i + 8 * u])));
            }
            i64 *o = &Qs[e * 2048 + 256 * k + i];
            for (int u = 0; u < 8; u++) VS(o + 8 * u, _mm512_add_epi64(VL(o + 8 * u), s[u]));
          }
      }
      for (int i = 0; i < 2048; i++) Qs[e * 2048 + i] *= qi;
    }
    int dw = form == TOP ? 31 : 16;
    vector<i128> o(45 + dw), r(256 * 46);
    for (int i = 0; i < 256; i++) {
      for (int k = 0; k < 8; k++) for (int e = 0; e < 31; e++) for (int f = 0; f < 16; f++) r[46 * i + e + f] += (i128)Qs[e * 2048 + 256 * k + i] * sbyte(rho[k], f);
      int w[31] = {};
      for (int e = 0; e < 16; e++)
        if (form == TOP) for (int f = 0; f < 16; f++) w[e + f] += sbyte(om[i >> 4], e) * sbyte(om[16 + (i & 15)], f);
        else w[e] = sbyte(om[i], e);
      for (int e = 0; e < 46; e++) for (int f = 0; f < dw; f++) o[e + f] += r[46 * i + e] * w[f];
    }
    return o;
  }
  // Step 2. Sum rounds take the low bit first. coef() gives the round polynomial, fold() takes the challenge.
  vector<u128> e, X[5], eta, G, rn, rm, rd, al;
  u128 flat, H, Hc;
  void at(u128 x) {
    for (auto *v : {&e1, &e2, &rho, &om}) for (auto &a : *v) a = pbytes(a, x);
    e.resize(rows);
    for (long v = 0; v < rows; v++) e[v] = pmul(e1[v / 64], e2[v % 64]);
    xp.assign(31, 1);
    for (int k = 1; k < 31; k++) xp[k] = pmul(xp[k - 1], x);
    X[0].resize(256), X[1].assign(256, 0);
    for (int i = 0; i < 256; i++) {
      X[0][i] = form == TOP ? pmul(om[i >> 4], om[16 + (i & 15)]) : om[i];
      for (int k = 0; k < 8; k++) X[1][i] = padd(X[1][i], pmul(rho[k], ev(&Qs[256 * k + i], 2048)));
      X[1][i] = pmul(X[1][i], Q);
    }
    err = X[1];
  }
  vector<u128> xp, err;
  u128 ev(const i64 *p, long st) { u128 s = 0; for (int k = 0; k < 31; k++) s = padd(s, pmul(xp[k], pint(p[k * st]))); return s; }
  static void fold(vector<u128> &a, u128 x) { long h = a.size() / 2; for (long i = 0; i < h; i++) a[i] = pmix(a[2 * i], a[2 * i + 1], x); a.resize(h); }
  static void mul2(u128 a0, u128 a1, u128 b0, u128 b1, u128 *o) { // adds the coefficients of the product of two lines
    u128 p = pmul(a0, b0), r = pmul(psub(a1, a0), psub(b1, b0));
    o[0] = padd(o[0], p), o[1] = padd(o[1], psub(psub(pmul(a1, b1), p), r)), o[2] = padd(o[2], r);
  }
  void coef_pair(u128 *o) { o[0] = o[1] = o[2] = 0; for (long i = 0; i < (long)X[0].size(); i += 2) mul2(X[0][i], X[0][i + 1], X[1][i], X[1][i + 1], o); }
  void fold_i(u128 x) { fold(X[0], x), fold(X[1], x), rn.push_back(x); }
  vector<u128> Ab; // the sum over k of A with weights rho
  // G[m][d] is what eta(m + d) multiplies; flat is the rest, which gets the weight eq(0, m)
  void begin_m() {
    auto w = peq(&rn[0], 8);
    eta.resize(512);
    for (int i = 0; i < 256; i++) eta[i] = w[i], eta[256 + i] = pneg(w[i]);
    // e rho t1 in three limbs of 42, 42 and 43 bits, for 64 rows at a time
    enum { B = 64 };
    vector<i64> g(3 * 256 * 256), y(B * 768);
    const V low = _mm512_set1_epi64((1ul << 42) - 1);
    for (long v0 = 0; v0 < rows; v0 += B) {
      for (long v = v0; v < v0 + B; v++) {
        V f[8][3], s0[3];
        u128 off = 0;
        bool neg[8];
        for (int k = 0; k < 8; k++) { // s t = (M - s) (1023 - t) + 1023 s, so that the factor has 126 bits
          u128 s = pmul(e[v], rho[k]);
          if ((neg[k] = s >> 126)) off = padd(off, pmul(s, 1023)), s = M - s;
          for (int u = 0; u < 3; u++) f[k][u] = _mm512_set1_epi64((u64)(s >> 42 * u) & (1ul << 42) - 1);
        }
        for (int u = 0; u < 3; u++) s0[u] = _mm512_set1_epi64(u < 2 ? (u64)(off >> 42 * u) & (1ul << 42) - 1 : (u64)(off >> 84));
        for (int m = 0; m < 256; m += 8) {
          V s[3] = {s0[0], s0[1], s0[2]};
          U_ for (int k = 0; k < 8; k++) { V x = vx(_mm512_cvtepu16_epi64(_mm_loadu_si128((__m128i *)&t[v * 2048 + 256 * k + m])), _mm512_set1_epi64(neg[k] ? 1023 : 0)); U_ for (int u = 0; u < 3; u++) s[u] = _mm512_madd52lo_epu64(s[u], x, f[k][u]); }
          s[1] = _mm512_add_epi64(s[1], _mm512_srli_epi64(s[0], 42)), s[2] = _mm512_add_epi64(s[2], _mm512_srli_epi64(s[1], 42));
          i64 *o = &y[m / 64 * B * 192 + (v - v0) * 192 + m % 64 * 3];
          VS(o, _mm512_add_epi64(_mm512_and_si512(s[0], low), _mm512_srli_epi64(s[2], 43))), VS(o + 8, _mm512_and_si512(s[1], low)), VS(o + 16, _mm512_and_si512(s[2], _mm512_set1_epi64((1ul << 43) - 1)));
        }
      }
      for (int d = 0; d < 256; d++) {
        int at[B], n1 = 0, n2 = B;
        for (int v = 0; v < B; v++) if (int h = c[(v0 + v) * 256 + d]) at[h > 0 ? n1++ : --n2] = v;
        for (int m = 0; m < 4; m++) {
          V s[24];
          i64 *o = &g[768 * d + 192 * m];
          U_ for (int u = 0; u < 24; u++) s[u] = VL(o + 8 * u);
          for (int j = 0; j < n1; j++) U_ for (int u = 0; u < 24; u++) s[u] = _mm512_add_epi64(s[u], VL(&y[(m * B + at[j]) * 192 + 8 * u]));
          for (int j = n2; j < B; j++) U_ for (int u = 0; u < 24; u++) s[u] = _mm512_sub_epi64(s[u], VL(&y[(m * B + at[j]) * 192 + 8 * u]));
          U_ for (int u = 0; u < 24; u++) VS(o + 8 * u, s[u]);
        }
      }
    }
    G.resize(65536);
    for (int d = 0; d < 256; d++) for (int m = 0; m < 256; m++) {
      i64 *p = &g[768 * d + m / 8 * 24 + m % 8];
      G[256 * m + d] = pmul(M - 8192, padd(pint(p[0] + ((i128)p[8] << 42)), pmul(pint(p[16]), (u128)1 << 84)));
    }
    Ab.resize(1792);
    for (int j = 0; j < 7; j++) for (int d = 0; d < 256; d++) { PSum s; for (int k = 0; k < 8; k++) s.add(rho[k], A.at(k, j)[d]); Ab[256 * j + d] = s.get(); }
    if (form == TOP)
      for (int j = 0; j < 7; j++) for (int m = 0; m < 256; m++) {
        u128 a = ev(&Zs[256 * j + m], 1792);
        for (int d = 0; d < 256; d++) G[256 * m + d] = padd(G[256 * m + d], pmul(a, Ab[256 * j + d]));
      }
    if (form == TOP) { // what is left of the error is linear, and joins G as a product with the polynomial 1
      for (int m = 0; m < 256; m++) for (int d = 0; d < 256; d++) { u128 &a = err[m + d & 255]; a = m + d < 256 ? psub(a, G[256 * m + d]) : padd(a, G[256 * m + d]); }
      for (int m = 0; m < 256; m++) G[256 * m] = padd(G[256 * m], err[m]);
    }
    flat = X[1][0];
    for (int m = 0; m < 256; m++) for (int d = 0; d < 256; d++) flat = psub(flat, pmul(eta[m + d], G[256 * m + d]));
  }
  void coef_m(u128 *o) {
    int s = 1 << rm.size();
    o[0] = flat, o[1] = pneg(flat), o[2] = 0;
    for (int m = 0; m < 128 / s; m++) for (int d = 0; d < 256; d++) mul2(eta[2 * s * m + d], eta[2 * s * m + d + s], G[512 * m + d], G[512 * m + 256 + d], o);
  }
  void fold_m(u128 x) {
    int s = 1 << rm.size();
    for (int i = 0; i + s < 512; i++) eta[i] = pmix(eta[i], eta[i + s], x);
    for (int m = 0; m < 128 / s; m++) for (int d = 0; d < 256; d++) G[256 * m + d] = pmix(G[512 * m + d], G[512 * m + 256 + d], x);
    flat = pmul(flat, psub(1, x)), rm.push_back(x);
  }
  // under a top: eight more rounds, on d
  void begin_d() { X[0].assign(&eta[0], &eta[256]), X[1].assign(&G[0], &G[256]); }
  void coef_d(u128 *o) { coef_pair(o), o[0] = padd(o[0], flat), o[1] = psub(o[1], flat); }
  void fold_d(u128 x) { fold(X[0], x), fold(X[1], x), flat = pmul(flat, psub(1, x)), rd.push_back(x); }
  vector<u128> Ad; // the 56 polynomials at rd
  void alphas(u128 *o) {
    auto w = peq(&rd[0], 8);
    H = X[0][0], Ad.assign(64, M - A_OFF), al.assign(7, 0);
    for (int p = 0; p < 56; p++) { PSum s; for (int d = 0; d < 256; d++) s.add(w[d], A.a[p][d]); Ad[p] = s.get(), al[p / 8] = padd(al[p / 8], pmul(rho[p % 8], Ad[p])); }
    for (int j = 0; j < 7; j++) o[j] = al[j];
  }
  // The weights of the integers in a, b and Lambda
  vector<u128> wz, wl, wc, wm;
  void weights() {
    auto wn = peq(&rn[0], 8);
    wm = peq(&rm[0], 8), wz.resize(1792), wl.resize(2048), wc.resize(256);
    u128 e0 = wm[0];
    if (form == TOP) {
      wc = peq(&rd[0], 8), e0 = pmul(H, wc[0]), wn = wm, Hc = pmul(M - 8192, H);
      for (int i = 0; i < 1792; i++) wz[i] = pmul(pmul(H, al[i / 256]), wm[i % 256]);
    } else {
      for (int d = 0; d < 256; d++) wc[d] = pmul(M - 8192, eta[d]);
      adjoint(&wn[0], &Ab[0], e0, &wz[0]), Hc = 1;
    }
    for (int i = 0; i < 2048; i++) wl[i] = pneg(pmul(pmul(e0, rho[i / 256]), wn[i % 256]));
  }
  // o[j][m] = e0 sum_i w[i] (Ab_j Y^m)[i]
  static void adjoint(const u128 *w, const u128 *Ab, u128 e0, u128 *o) {
    for (int j = 0; j < 7; j++) for (int m = 0; m < 256; m++) {
      u128 p = 0, q = 0;
      for (int d = 0; d + m < 256; d++) p = padd(p, pmul(w[m + d], Ab[256 * j + d]));
      for (int d = 256 - m; d < 256; d++) q = padd(q, pmul(w[m + d - 256], Ab[256 * j + d]));
      o[256 * j + m] = pmul(e0, psub(p, q));
    }
  }
  vector<u128> ps, As; // under a top: the weights that check the alphas, and the matrix slot by slot
  void begin_rows(u128 mu) {
    weights();
    for (int u = 0; u < 3; u++) X[u].resize(rows);
    KV_ wt(2048);
    for (int i = 0; i < 2048; i++) wt[i] = pmul(rho[i / 256], wm[i % 256]);
    Dot<5> dz(wz, ZB), dl(wl, UB - 1);
    Dot<4> dt(wt, 0);
    for (long v = 0; v < rows; v += 4) {
      u128 s[3][4];
      dt.rows(&t[v * 2048], s[0]), dz.rows(&z[v * 1792], s[1]), dl.rows(&lin[v * 2048], s[2]);
      for (int i = 0; i < 4; i++) {
        u128 b = 0;
        for (int m = 0; m < 256; m++) if (int h = c[(v + i) * 256 + m]) b = h > 0 ? padd(b, wc[m]) : psub(b, wc[m]);
        X[0][v + i] = s[0][i], X[1][v + i] = b, X[2][v + i] = padd(s[1][i], s[2][i]);
      }
    }
    ps.assign(rows, 0), As.assign(rows, 0);
    if (form == TOP) {
      u128 p = mu;
      for (int j = 0; j < 7; j++, p = pmul(p, mu)) for (int k = 0; k < 8; k++) ps[ROWS * (8 * j + k)] = pmul(p, rho[k]);
      for (long v = 0; v < rows; v++) As[v] = Ad[v / ROWS % 64];
    }
  }
  void coef_rows(u128 *o) {
    o[0] = o[1] = o[2] = o[3] = 0;
    for (long i = 0; i < (long)e.size(); i += 2) {
      u128 p[3] = {}, d = psub(e[i + 1], e[i]);
      mul2(pmul(Hc, X[0][i]), pmul(Hc, X[0][i + 1]), X[1][i], X[1][i + 1], p);
      p[0] = padd(p[0], X[2][i]), p[1] = padd(p[1], psub(X[2][i + 1], X[2][i]));
      for (int k = 0; k < 3; k++) o[k] = padd(o[k], pmul(e[i], p[k])), o[k + 1] = padd(o[k + 1], pmul(d, p[k]));
      mul2(ps[i], ps[i + 1], As[i], As[i + 1], o);
    }
  }
  void fold_rows(u128 x) { for (auto *v : {&e, X, X + 1, X + 2, &ps, &As}) fold(*v, x); }
};
} // namespace sig
