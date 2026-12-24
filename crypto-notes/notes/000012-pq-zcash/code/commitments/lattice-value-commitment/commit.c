// The commitment cv = K r + (0, x) mod q and the closer's check (G) of a summed opening.
// Build: cc -O3 -march=native commit.c -o commit -lm.  Tests go to stdout, times to stderr.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef int64_t i64; typedef uint64_t u64; typedef __int128 i128;
#define Q 67694954581LL
#define XB (1LL << 23)
typedef struct { const char *name; int kappa, m, N; double sigma; i64 *key; } Set;

static u64 st[4] = {1, 2, 3, 4};  // test generator (xoshiro256**), in place of true randomness
static u64 rotl(u64 x, int k) { return x << k | x >> (64 - k); }
static u64 rnd(void) { u64 r = rotl(st[1] * 5, 7) * 9, t = st[1] << 17;
  st[2] ^= st[0]; st[3] ^= st[1]; st[1] ^= st[2]; st[0] ^= st[3]; st[2] ^= t; st[3] = rotl(st[3], 45); return r; }
static double unit(void) { return (rnd() >> 11) * 0x1p-53; }
static i64 modq(i64 a) { a %= Q; return a < 0 ? a + Q : a; }

// Each key element a is stored as (-a, a), so that a Y^s is the window that starts at 64 - s.
static void keygen(Set *s) { int n = (s->kappa + 1) * (s->m / 64); s->key = aligned_alloc(64, n * 128 * 8);
  for (int e = 0; e < n; e++) for (int i = 0; i < 64; i++) { u64 a; do a = rnd() >> 28; while (a >= (u64)Q);
    s->key[e * 128 + 64 + i] = a; s->key[e * 128 + i] = -(i64)a; } }

// K r for bits (masked additions) and for small integers (schoolbook products); sums stay below 2^55.
static void apply(const Set *s, const int8_t *r, int bits, i64 *out) { int c = s->m / 64;
  for (int row = 0; row <= s->kappa; row++) { i64 acc[64] = {0};
    for (int j = 0; j < c; j++) { const i64 *a = s->key + (row * c + j) * 128 + 64; const int8_t *rj = r + 64 * j;
      if (row == s->kappa) { for (int t = 0; t < 64; t++) for (int i = 0; i < 4; i++) acc[i] += a[i - t] * rj[t]; }
      else if (bits) { for (int t = 0; t < 64; t++) { i64 m = -(i64)rj[t]; for (int i = 0; i < 64; i++) acc[i] += a[i - t] & m; } }
      else { for (int t = 0; t < 64; t++) { i64 m = rj[t]; for (int i = 0; i < 64; i++) acc[i] += a[i - t] * m; } } }
    for (int i = 0; i < (row == s->kappa ? 4 : 64); i++) out[64 * row + i] = modq(acc[i]); } }

static void apply_plain(const Set *s, const int8_t *r, i64 *out) { int c = s->m / 64;
  for (int row = 0; row <= s->kappa; row++) { i128 acc[128] = {0};
    for (int j = 0; j < c; j++) for (int u = 0; u < 64; u++) for (int t = 0; t < 64; t++)
      acc[u + t] += (i128)s->key[(row * c + j) * 128 + 64 + u] * r[64 * j + t];
    for (int i = 0; i < (row == s->kappa ? 4 : 64); i++) { i128 v = (acc[i] - acc[i + 64]) % Q; out[64 * row + i] = v < 0 ? v + Q : v; } } }

// Random limbs: x_j in w_j + 2^16 Z with weight exp(-pi (x_j / 2^16)^2 / sigma^2), by rejection.
// Double precision and a tail cut near 5 sigma are enough for timing; an error tau as small as delta needs more.
static void samp(const Set *s, i128 v, i64 *x) { int cut = (int)(5 * s->sigma);
  for (int j = 0; j < 3; j++) { i64 lo = (i64)(v & 0xffff);
    for (;;) { i64 z = lo + (((i64)(rnd() % (2 * cut + 1))) - cut) * 65536; double y = z / 65536.0 / s->sigma;
      if (unit() < exp(-M_PI * y * y)) { x[j] = z; break; } }
    v = (v - x[j]) >> 16; }
  x[3] = (i64)v; }
static i128 val(const i64 *x) { return x[0] + (i128)x[1] * 65536 + (i128)x[2] * (1LL << 32) + (i128)x[3] * (1LL << 48); }

static void commit(const Set *s, i128 v, int8_t *r, i64 *x, i64 *cv) {
  for (int j = 0; j < s->m; j += 64) { u64 w = rnd(); for (int t = 0; t < 64; t++) r[j + t] = w >> t & 1; }
  samp(s, v, x); apply(s, r, 1, cv);
  for (int i = 0; i < 4; i++) cv[64 * s->kappa + i] = modq(cv[64 * s->kappa + i] + x[i]); }

static int pack(const i64 *cv, int l, uint8_t *b) { memset(b, 0, (36 * l + 7) / 8);
  for (int i = 0; i < l; i++) for (int t = 0; t < 36; t++) b[(36 * i + t) / 8] |= (cv[i] >> t & 1) << ((36 * i + t) % 8);
  return (36 * l + 7) / 8; }

// The closer's check of p commitments of total weight theta against a summed opening (R, X).
static int check(const Set *s, int p, int theta, i64 (*cv)[200], const int8_t *R, const i64 *X) {
  int l = 64 * s->kappa + 4, bad = 0; i64 y[200];
  for (int i = 0; i < s->m; i++) bad |= (R[i] < 0) | (R[i] > p);
  for (int i = 0; i < 4; i++) bad |= X[i] > p * XB || X[i] < -p * XB;
  if (bad) return 0;
  i128 v = val(X); if (v > ((i128)theta << 55) || v < -((i128)theta << 55)) return 0;
  apply(s, R, 0, y);
  for (int i = 0; i < l; i++) { i64 c = 0; for (int j = 0; j < p; j++) c += cv[j][i];
    if (i >= l - 4) y[i] += X[i - (l - 4)];
    bad |= modq(c - y[i]) != 0; }
  return !bad; }

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec * 1e-6; }
static int cmp(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
static int8_t r[16704], R[16704]; static i64 cv[16][200];
static i128 group(const Set *s, int p, i64 *X) { i128 net = 0; i64 x[4]; memset(R, 0, s->m); memset(X, 0, 32);
  for (int j = 0; j < p; j++) { i128 v = (i64)(rnd() >> 9) * (rnd() & 1 ? 1 : -1); net += v; commit(s, v, r, x, cv[j]);
    for (int i = 0; i < s->m; i++) R[i] += r[i];
    for (int i = 0; i < 4; i++) X[i] += x[i]; }
  return net; }

int main(void) { Set sets[2] = {{"smaller", 2, 11072, 7, 7.8, 0}, {"larger", 3, 16704, 15, 10.8, 0}};
  for (int k = 0; k < 2; k++) { Set *s = sets + k; keygen(s); int l = 64 * s->kappa + 4; i64 X[4], x[4], y[200], z[200]; uint8_t b[900];
    printf("%s set: rank %d, m %d, arity %d, sigma %.1f\n", s->name, s->kappa, s->m, s->N, s->sigma);
    int eq = 0; for (int t = 0; t < 20; t++) { group(s, s->N, X); apply(s, R, 0, y); apply_plain(s, R, z); int e = !memcmp(y, z, 8 * l);
      apply(s, r, 1, y); apply_plain(s, r, z); eq += e && !memcmp(y, z, 8 * l); }
    printf("  kernels equal the plain product: %d of 20; commitment bytes %d\n", eq, pack(cv[0], l, b));
    double m2 = 0; int ok = 0, n = 100000; for (int t = 0; t < n; t++) { i128 v = (i128)(i64)rnd() * 16; samp(s, v, x); int g = val(x) == v;
      for (int i = 0; i < 4; i++) { g &= llabs(x[i]) <= XB; } ok += g; m2 += pow(x[0] / 65536.0, 2); }
    printf("  limbs valid: %d of %d; deviation %.2f for %.2f\n", ok, n, sqrt(m2 / n), s->sigma / sqrt(2 * M_PI));
    int acc = 0, runs = 0, alt[6] = {0};
    for (int t = 0; t < 200; t++) { int p = 1 + t % s->N; i128 net = group(s, p, X); runs++; acc += check(s, p, p, cv, R, X) && val(X) == net;
      int i = rnd() % s->m, j = rnd() % 4, c = rnd() % l, o = R[i];
      R[i] = o ? o - 1 : 1; alt[0] += check(s, p, p, cv, R, X); R[i] = o;          // one entry moved inside its range
      X[j]++; alt[1] += check(s, p, p, cv, R, X); X[j]--;                          // one limb moved
      X[j] += Q; alt[2] += check(s, p, p, cv, R, X); X[j] -= Q;                    // limb wrapped by q
      i64 w = cv[0][c]; cv[0][c] = modq(w + 1); alt[3] += check(s, p, p, cv, R, X); cv[0][c] = w;
      i64 keep[200]; memcpy(keep, cv[0], sizeof keep);                             // equation true, one entry above its range
      memset(r, 0, s->m); r[i] = p + 1 - o; apply(s, r, 0, y); for (int u = 0; u < l; u++) cv[0][u] = modq(cv[0][u] + y[u]);
      R[i] = p + 1; alt[4] += check(s, p, p, cv, R, X); R[i] = o; memcpy(cv[0], keep, sizeof keep);
      i64 d = (2 * p + 1) * 128; cv[0][l - 1] = modq(cv[0][l - 1] + d); X[3] += d;  // equation true, net above its weight
      alt[5] += check(s, p, p, cv, R, X); }
    printf("  honest sums accepted: %d of %d; altered accepted (cell, limb, wrap, commitment, cell range, net range): %d %d %d %d %d %d of %d each\n",
      acc, runs, alt[0], alt[1], alt[2], alt[3], alt[4], alt[5], runs);
    static double a[1001], c[1001]; group(s, s->N, X); int sink = 0;
    for (int t = 0; t < 1001; t++) { double u = now(); commit(s, 12345 + t, r, x, cv[15]); pack(cv[15], l, b); a[t] = now() - u; sink += b[7];
      u = now(); sink += check(s, s->N, s->N, cv, R, X); c[t] = now() - u; }
    qsort(a, 1001, 8, cmp); qsort(c, 1001, 8, cmp);
    fprintf(stderr, "%s: commit %.3f ms, check %.3f ms (medians) %d\n", s->name, a[500], c[500], sink & 1); }
  return 0; }
