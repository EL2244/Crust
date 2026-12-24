// native product of polynomials over E=F_q[w]/(w^8-2): lanes = 8 limbs, 2x18-bit split, complex FFT; product tree for a fresh set
#include <immintrin.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <ctime>
#include <vector>
typedef __m512d V;
typedef uint64_t u64;
typedef int64_t i64;
static const u64 Q = 68719476389ULL;
const int N = 8192;
#define S(x) _mm512_set1_pd(x)
#define FMA _mm512_fmadd_pd
static double now() {
  timespec t;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
  return t.tv_sec * 1e3 + 1e-6 * t.tv_nsec;
}
struct C {
  V r, i;
};
static double wr[N], wi[N], err;
static inline V red(V h) {
  V mg = S(0x1.8p52), t = FMA(h, S(1.0 / Q), mg) - mg;
  return _mm512_fnmadd_pd(t, S((double)Q), h);
}
static void fw(C *x, int n) {
  if (n == 1) return;
  if (n == 2) {
    C a = x[0], b = x[1];
    x[0] = {a.r + b.r, a.i + b.i};
    x[1] = {a.r - b.r, a.i - b.i};
    return;
  }
  int h = n / 4, s = N / n;
  for (int j = 0; j < h; j++) {
    C a = x[j], b = x[j + h], c = x[j + 2 * h], d = x[j + 3 * h];
    V pr = a.r + c.r, pi = a.i + c.i, qr = a.r - c.r, qi = a.i - c.i, ur = b.r + d.r, ui = b.i + d.i, vr = d.i - b.i,
      vi = b.r - d.r;
    auto tw = [&](V r, V i, int k) {
      V c = S(wr[k]), e = S(wi[k]);
      return C{r * c - i * e, r * e + i * c};
    };
    x[j] = {pr + ur, pi + ui};
    x[j + h] = tw(pr - ur, pi - ui, 2 * j * s);
    x[j + 2 * h] = tw(qr + vr, qi + vi, j * s);
    x[j + 3 * h] = tw(qr - vr, qi - vi, 3 * j * s);
  }
  for (int k = 0; k < 4; k++) fw(x + k * h, h);
}
static void bw(C *x, int n) {
  if (n == 1) return;
  if (n == 2) {
    C a = x[0], b = x[1];
    x[0] = {a.r + b.r, a.i + b.i};
    x[1] = {a.r - b.r, a.i - b.i};
    return;
  }
  int h = n / 4, s = N / n;
  for (int k = 0; k < 4; k++) bw(x + k * h, h);
  for (int j = 0; j < h; j++) {
    auto tw = [&](C z, int k) {
      V c = S(wr[k]), e = S(wi[k]);
      return C{z.r * c + z.i * e, z.i * c - z.r * e};
    };
    C a = x[j], b = tw(x[j + h], 2 * j * s), c = tw(x[j + 2 * h], j * s), d = tw(x[j + 3 * h], 3 * j * s);
    V pr = a.r + b.r, pi = a.i + b.i, ur = a.r - b.r, ui = a.i - b.i, qr = c.r + d.r, qi = c.i + d.i, vr = c.i - d.i,
      vi = d.r - c.r;
    x[j] = {pr + qr, pi + qi};
    x[j + 2 * h] = {pr - qr, pi - qi};
    x[j + h] = {ur + vr, ui + vi};
    x[j + 3 * h] = {ur - vr, ui - vi};
  }
}
static C *A, *B, *Dd;
#define ROT(k)                                                                                                         \
  {                                                                                                                    \
    V ar = S(((double *)&a.r)[k]), ai = S(((double *)&a.i)[k]);                                                        \
    V x = (V)_mm512_alignr_epi64((__m512i)b.r, (__m512i)b2.r, (8 - k) & 7),                                            \
      y = (V)_mm512_alignr_epi64((__m512i)b.i, (__m512i)b2.i, (8 - k) & 7);                                            \
    if (!k) {                                                                                                          \
      x = b.r;                                                                                                         \
      y = b.i;                                                                                                         \
    }                                                                                                                  \
    o.r = FMA(ar, x, o.r);                                                                                             \
    p.r = FMA(ai, y, p.r);                                                                                             \
    o.i = FMA(ar, y, o.i);                                                                                             \
    p.i = FMA(ai, x, p.i);                                                                                             \
  }
static inline C em(const C &a, const C &b) {
  C b2{b.r + b.r, b.i + b.i}, o{S(0), S(0)}, p = o;
  ROT(0) ROT(1) ROT(2) ROT(3) ROT(4) ROT(5) ROT(6) ROT(7) return C{o.r - p.r, o.i + p.i};
}
// o = f*g mod X^n-1, limbs in powers of w, centred doubles
static void mul(const V *f, int nf, const V *g, int ng, V *o, int n) {
  for (int j = 0; j < n; j++) {
    V x = j < nf ? f[j] : S(0), h = _mm512_roundscale_pd(x * S(0x1p-18), 0);
    A[j] = {x - h * S(0x1p18), h};
    x = j < ng ? g[j] : S(0);
    h = _mm512_roundscale_pd(x * S(0x1p-18), 0);
    B[j] = {x - h * S(0x1p18), S(0)};
    Dd[j] = {h, S(0)};
  }
  fw(A, n);
  fw(B, n);
  fw(Dd, n);
  for (int j = 0; j < n; j++) {
    B[j] = em(A[j], B[j]);
    Dd[j] = em(A[j], Dd[j]);
  }
  bw(B, n);
  bw(Dd, n);
  V s = S(1.0 / n), e = S(0);
  for (int j = 0; j < n; j++) {
    V a = B[j].r * s, l = _mm512_roundscale_pd(a, 0), m = _mm512_roundscale_pd((B[j].i + Dd[j].r) * s, 0),
      h = _mm512_roundscale_pd(Dd[j].i * s, 0);
    e = _mm512_max_pd(e, _mm512_abs_pd(a - l));
    o[j] = red(red(red(red(m) * S(512)) * S(512)) + red(red(h) * S(347)) + red(l));
  }
  err = fmax(err, _mm512_reduce_max_pd(e));
}
int main() {
  for (int i = 0; i < N; i++) {
    wr[i] = cos(2 * M_PI * i / N);
    wi[i] = sin(2 * M_PI * i / N);
  }
  A = (C *)aligned_alloc(64, N * 128);
  B = (C *)aligned_alloc(64, N * 128);
  Dd = (C *)aligned_alloc(64, N * 128);
  V *p[3], *o = (V *)aligned_alloc(64, N * 64), *t = (V *)aligned_alloc(64, N * 64),
           *u = (V *)aligned_alloc(64, N * 64);
  FILE *fp = fopen("sets.bin", "rb");
  if (!fp) return puts("run ./fold first: it writes sets.bin"), 1;
  for (int k = 0; k < 3; k++) {
    p[k] = (V *)aligned_alloc(64, N * 64);
    for (int j = 0; j < N; j++) { // g = 1 + Y h, of degree below N; the file holds N coefficients of h
      u64 x[8] = {1};
      if (j && fread(x, 64, 1, fp) != 1) return puts("short sets.bin"), 1;
      for (int l = 0; l < 8; l++) {
        u64 v = x[l / 2 + 4 * (l & 1)];
        p[k][j][l] = v > Q / 2 ? -(double)(Q - v) : v;
      }
    }
    fseek(fp, 64, SEEK_CUR);
  }
  double b = 1e9;
  for (int r = 0; r < 30; r++) {
    double t0 = now();
    mul(p[0], 4096, p[1], 4097, o, N);
    b = fmin(b, now() - t0);
  }
  int ok = 1;
  for (int j = 0; j < N; j++)
    for (int l = 0; l < 8; l++) ok &= ((i64)(o[j][l] - p[2][j][l])) % (i64)Q == 0;
  printf("g_L*g_R %.2f ms equals g_(L+R): %d err %.1e\n", b, ok, err);
  // product tree on the reversed, monic polynomials, kept without the top coefficient: (X^m+a)(X^m+b)=X^2m+X^m(a+b)+ab
  b = 1e9;
  for (int r = 0; r < 5; r++) {
    for (int j = 0; j < N; j++)
      for (int l = 0; l < 8; l++) t[j][l] = -(double)(((u64)rand() << 16 ^ rand()) & 0xffffffff);
    double t0 = now();
    for (int m = 1; m < N; m *= 2) {
      for (int j = 0; j < N; j += 2 * m) {
        mul(t + j, m, t + j + m, m, u + j, 2 * m);
        for (int i = 0; i < m; i++) u[j + m + i] = red(u[j + m + i] + t[j + i] + t[j + m + i]);
      }
      V *x = t;
      t = u;
      u = x;
    }
    b = fmin(b, now() - t0);
  }
  printf("product tree 8192 roots %.2f ms err %.1e\n", b, err);
  return !ok;
}
