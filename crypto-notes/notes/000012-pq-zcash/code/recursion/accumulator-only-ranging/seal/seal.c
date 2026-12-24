// gcc -O3 -march=native seal.c -o seal -lgmp -lm && ./seal
// The lattice part of a seal (Sections D.1 and D.2), outside any circuit: canonical digits, the two levels of
// commitment, the three stages of a name, the values at zeta, the combinations z and t, the checks on them,
// and a stranger's check of a set that it receives.
// Columns hold random polynomials, and challenges come from a test generator in place of G.
// Results go to stdout, and times, each the least of several runs, to stderr.
#include <gmp.h>
#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef __m512i V;
enum { D = 64, M = 4096, K = 57, BASE = 332, HALF = 166, RANK = 23, NIBS = 10, RANK1 = 18, BLOCK = 16 };

static u64 seed = 1;
static u64 rnd(void) { // SplitMix64
  u64 z = seed += 0x9e3779b97f4a7c15;
  z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
  z = (z ^ z >> 27) * 0x94d049bb133111eb;
  return z ^ z >> 31;
}
static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
  return t.tv_sec * 1e3 + t.tv_nsec * 1e-6;
}
static void *zalloc(size_t n) { // with 64 spare bytes for the last vector load
  n = (n + 127) / 64 * 64;
  return memset(aligned_alloc(64, n), 0, n);
}
#define TIME(label, runs, per, ...)                                                                                    \
  do {                                                                                                                 \
    double best = 1e9;                                                                                                 \
    for (int run = 0; run < runs; run++) {                                                                             \
      double t0 = now();                                                                                               \
      __VA_ARGS__;                                                                                                     \
      best = fmin(best, now() - t0);                                                                                   \
    }                                                                                                                  \
    fprintf(stderr, "%s: %.3f ms\n", label, best / (per));                                                             \
  } while (0)

// A vector of ring elements is stored in groups of eight elements, as x[group][coefficient][element].
static size_t at(int j, int u) { return ((size_t)(j / 8) * D + u) * 8 + j % 8; }
static inline V load(const void *x, int wide, size_t i) { // eight cells of 16 or 32 bits
  return wide ? _mm512_cvtepi32_epi64(_mm256_load_si256((const __m256i *)x + i))
              : _mm512_cvtepi16_epi64(_mm_load_si128((const __m128i *)x + i));
}

// ---- Uniform matrices over Z_q[X]/(X^64 + 1), q = 1 mod 128, kept in the NTT domain at five bytes an entry ----
typedef struct {
  u64 q, w[D], shoup[D], ntt[D][D], intt[D][D];
  int rows, groups;
  uint8_t *a; // [block of groups][slot][row][group][element]
} Matrix;
static u64 mul(u64 a, u64 b, u64 q) { return (u128)a * b % q; }
static u64 power(u64 a, u64 e, u64 q) {
  u64 r = 1;
  for (; e; e >>= 1, a = mul(a, a, q))
    if (e & 1) r = mul(r, a, q);
  return r;
}
static int reverse6(int i) {
  int r = 0;
  for (int b = 0; b < 6; b++) r |= (i >> b & 1) << (5 - b);
  return r;
}
static uint8_t *entry(const Matrix *A, int slot, int row, int group) {
  return A->a + ((((size_t)(group / BLOCK) * D + slot) * A->rows + row) * BLOCK + group % BLOCK) * 40;
}
static Matrix *matrix(u64 q, int rows, int columns) {
  Matrix *A = zalloc(sizeof *A);
  A->q = q, A->rows = rows, A->groups = (columns + 7) / 8;
  u64 psi = 0, inv = power(D, q - 2, q);
  for (u64 g = 2; power(psi, D, q) != q - 1; g++) psi = power(g, (q - 1) / (2 * D), q);
  for (int i = 0; i < D; i++) {
    A->w[i] = power(psi, reverse6(i), q);
    A->shoup[i] = ((u128)A->w[i] << 52) / q;
    int e = 2 * reverse6(i) + 1; // slot i is the value at psi^e
    for (int u = 0; u < D; u++) {
      A->ntt[i][u] = power(psi, e * u % (2 * D), q);
      A->intt[u][i] = mul(inv, power(psi, (2 * D - e * u % (2 * D)) % (2 * D), q), q);
    }
  }
  A->a = zalloc((size_t)(A->groups + BLOCK - 1) / BLOCK * BLOCK * D * rows * 40);
  for (int g = 0; g < A->groups; g++)
    for (int s = 0; s < D; s++)
      for (int r = 0; r < rows; r++)
        for (int l = 0; l < 8; l++) {
          u64 x = (u128)rnd() * q >> 64;
          if (8 * g + l >= columns) x = 0;
          memcpy(entry(A, s, r, g) + 5 * l, &x, 5);
        }
  return A;
}
static inline V unpack(const uint8_t *p) {
  const V index = _mm512_set_epi64(0x2726252423, 0x2221201f1e, 0x1d1c1b1a19, 0x1817161514, 0x131211100f, 0x0e0d0c0b0a,
                                   0x0908070605, 0x0403020100);
  return _mm512_maskz_permutexvar_epi8(0x1f1f1f1f1f1f1f1f, index, _mm512_loadu_si512(p));
}
static void ntt(const Matrix *A, V *x) { // eight transforms at once, with values kept below 4q
  const V q = _mm512_set1_epi64(A->q), q2 = q + q, zero = {0}, mask = _mm512_set1_epi64((1ULL << 52) - 1);
  for (int h = D / 2, n = 1; h; h /= 2)
    for (int o = 0; o < D; o += 2 * h, n++) {
      V w = _mm512_set1_epi64(A->w[n]), s = _mm512_set1_epi64(A->shoup[n]);
      for (int k = o; k < o + h; k++) {
        V a = _mm512_min_epu64(x[k], x[k] - q2), t = _mm512_madd52hi_epu64(zero, x[k + h], s);
        V b = (_mm512_madd52lo_epu64(zero, x[k + h], w) - _mm512_madd52lo_epu64(zero, t, q)) & mask;
        x[k] = a + b, x[k + h] = a - b + q2;
      }
    }
}
// out[row][coefficient] = A x mod q, exactly, for cells of x below q in size
static void commit(const Matrix *A, const void *x, int wide, u64 *out) {
  static V hat[BLOCK][D], lo[D * RANK], hi[D * RANK];
  memset(lo, 0, 64 * D * A->rows), memset(hi, 0, 64 * D * A->rows);
  for (int b = 0; b < A->groups; b += BLOCK) {
    int n = A->groups - b < BLOCK ? A->groups - b : BLOCK;
    for (int g = 0; g < n; g++) {
      for (int u = 0; u < D; u++) hat[g][u] = load(x, wide, (size_t)(b + g) * D + u) + _mm512_set1_epi64(A->q);
      ntt(A, hat[g]);
    }
    for (int s = 0; s < D; s++)
      for (int r = 0; r < A->rows; r++) {
        const uint8_t *a = entry(A, s, r, b);
        V l = lo[s * A->rows + r], h = hi[s * A->rows + r];
        for (int g = 0; g < n; g++) {
          V y = unpack(a + 40 * g);
          l = _mm512_madd52lo_epu64(l, y, hat[g][s]), h = _mm512_madd52hi_epu64(h, y, hat[g][s]);
        }
        lo[s * A->rows + r] = l, hi[s * A->rows + r] = h;
      }
  }
  for (int r = 0; r < A->rows; r++) {
    u64 y[D];
    for (int s = 0; s < D; s++) {
      u128 t = (u128)_mm512_reduce_add_epi64(hi[s * A->rows + r]) << 52;
      for (int l = 0; l < 8; l++) t += (u64)lo[s * A->rows + r][l];
      y[s] = t % A->q;
    }
    for (int u = 0; u < D; u++) {
      u128 t = 0;
      for (int s = 0; s < D; s++) t += (u128)A->intt[u][s] * y[s];
      out[r * D + u] = t % A->q;
    }
  }
}
static int reduced(const u64 *x, int n, u64 q) {
  int ok = 1;
  for (int i = 0; i < n; i++) ok &= x[i] < q;
  return ok;
}
// Cuts each of n ring elements into k digits of w bits, less an offset: element r gives elements r k, ..., r k + k - 1.
// The coefficients must be below q.
static void cut(const u64 *c, int n, int k, int w, int offset, u64 q, int16_t *out) {
  u64 shift = 0;
  for (int t = 0; t < k; t++) shift += (u64)offset << w * t;
  for (int r = 0; r < n; r++)
    for (int u = 0; u < D; u++) {
      u64 x = c[r * D + u] + shift;
      if (x >= q) x -= q;
      for (int t = 0; t < k; t++) out[at(r * k + t, u)] = (int)(x >> w * t & ((1 << w) - 1)) - offset;
    }
}

static Matrix *A, *A1, *B[3];
typedef struct {
  int16_t *s, *nib;
  u64 C[RANK * D], C1[RANK1 * D], last[2 * D]; // last: the 256 bytes that H turns into the name
  mpz_t y[2];
} Column;
enum { TCELLS = (RANK * NIBS + 7) / 8 * 8 * D };
static void stages(const u64 *C1, u64 *last) { // from C' to the last stage of the name
  static int16_t w[144 * D] __attribute__((aligned(64)));
  u64 v[4 * D];
  cut(C1, RANK1, 8, 4, 0, A1->q, w);
  commit(B[0], w, 0, v);
  memset(w, 0, 2 * 112 * D);
  cut(v, 4, 27, 1, 0, B[0]->q, w);
  commit(B[1], w, 0, v);
  cut(v, 2, 20, 1, 0, B[1]->q, w);
  commit(B[2], w, 0, last);
}
static void chain(Column *c) {
  cut(c->C, RANK, NIBS, 4, 8, A->q, c->nib);
  commit(A1, c->nib, 0, c->C1);
  stages(c->C1, c->last);
}

// ---- The field of p = 332^32 + 1 elements: five limbs ----
static mpz_t p;
static u64 P[5], PINV, SHIFT[5];
static void canonical(const u64 (*h)[5], int16_t *s) { // h[2j] and h[2j + 1] go to the even and odd cells of s[j]
  const u64 b7 = (u64)BASE * BASE * BASE * BASE * BASE * BASE * BASE;
  for (int i = 0; i < 2 * M; i++) {
    u64 x[5];
    mpn_add_n(x, h[i], SHIFT, 5);
    if (mpn_cmp(x, P, 5) >= 0) mpn_sub_n(x, x, P, 5);
    for (int t = 0; t < 32;) {
      u64 r = t < 28 ? mpn_divrem_1(x, 0, x, 5 - t / 8, b7) : x[0];
      for (int e = t + 7; t < e && t < 32; t++, r /= BASE) s[at(i / 2, 2 * t + i % 2)] = (t < 31 ? r % BASE : r) - HALF;
    }
  }
}
static void montgomery(u64 *out, const u64 *a, const u64 *b) { // a b / 2^320 mod p
  u64 t[7] = {0};
  for (int i = 0; i < 5; i++) {
    u128 c = 0;
    for (int j = 0; j < 5; j++) c += (u128)a[i] * b[j] + t[j], t[j] = c, c >>= 64;
    t[5] += c;
    u64 m = t[0] * PINV;
    c = ((u128)m * P[0] + t[0]) >> 64;
    for (int j = 1; j < 5; j++) c += (u128)m * P[j] + t[j], t[j - 1] = c, c >>= 64;
    c += t[5], t[4] = c, t[5] = c >> 64;
  }
  if (mpn_cmp(t, P, 5) >= 0) mpn_sub_n(t, t, P, 5);
  memcpy(out, t, 40);
}
// One term of Qt: adds gamma (h - h(z)) / (Y - z) to sum, for z and gamma in Montgomery form. Returns with h(z) in v.
static void quotient(const u64 (*h)[5], const u64 *z, const u64 *gamma, u64 (*sum)[5], u64 *v) {
  u64 t[5];
  memset(v, 0, 40);
  for (int i = 2 * M - 1; i >= 0; i--) {
    montgomery(t, v, gamma);
    mpn_add_n(sum[i], sum[i], t, 5);
    if (mpn_cmp(sum[i], P, 5) >= 0) mpn_sub_n(sum[i], sum[i], P, 5);
    montgomery(v, v, z);
    mpn_add_n(v, v, h[i], 5);
    if (mpn_cmp(v, P, 5) >= 0) mpn_sub_n(v, v, P, 5);
  }
}
// The powers zeta^(2j), in eight limbs of 34 bits, and their sum
static V limbs[M / 8][8];
static mpz_t total;
static void powers(const mpz_t zeta) {
  mpz_t x, step, t;
  mpz_inits(x, step, t, NULL);
  mpz_set_ui(x, 1), mpz_set_ui(total, 0), mpz_powm_ui(step, zeta, 2, p);
  for (int j = 0; j < M; j++) {
    u64 w[6] = {0};
    mpz_export(w, 0, -1, 8, 0, 0, x);
    for (int l = 0; l < 8; l++)
      limbs[j / 8][l][j % 8] = (((u128)w[34 * l / 64 + 1] << 64 | w[34 * l / 64]) >> 34 * l % 64) & ((1ULL << 34) - 1);
    mpz_add(total, total, x), mpz_mul(t, x, step), mpz_mod(x, t, p);
  }
  mpz_clears(x, step, t, NULL);
}
static inline void evaluate(const void *x, int wide, mpz_t *y) { // y = ev(rd x), for cells below 2^17 in size
  static V sum[D][8];
  const V offset = _mm512_set1_epi64(1 << 17);
  memset(sum, 0, sizeof sum);
  for (int b = 0; b < M / 8; b += BLOCK)
    for (int u = 0; u < D; u++) {
      V a[8];
      memcpy(a, sum[u], sizeof a);
      for (int g = b; g < b + BLOCK; g++) {
        V c = load(x, wide, (size_t)g * D + u) + offset;
        for (int l = 0; l < 8; l++) a[l] = _mm512_madd52lo_epu64(a[l], c, limbs[g][l]);
      }
      memcpy(sum[u], a, sizeof a);
    }
  mpz_t cell;
  mpz_init(cell), mpz_set_ui(y[0], 0), mpz_set_ui(y[1], 0);
  for (int u = D - 1; u >= 0; u--) {
    mpz_set_ui(cell, 0);
    for (int l = 7; l >= 0; l--) {
      mpz_mul_2exp(cell, cell, 34);
      for (int i = 0; i < 8; i++) mpz_add_ui(cell, cell, sum[u][l][i]);
    }
    mpz_submul_ui(cell, total, 1 << 17);
    mpz_mul_ui(y[u % 2], y[u % 2], BASE), mpz_add(y[u % 2], y[u % 2], cell);
  }
  mpz_mod(y[0], y[0], p), mpz_mod(y[1], y[1], p), mpz_clear(cell);
}

static void evaluate_any(const int32_t *x, mpz_t *y) { // for cells of any size: x = low + 2^16 high
  static int32_t low[M * D] __attribute__((aligned(64))), high[M * D] __attribute__((aligned(64)));
  int large = 0;
  for (int i = 0; i < M * D; i++) large |= (uint32_t)x[i] + (1u << 17) >= 1u << 18;
  if (!large) return evaluate(x, 1, y);
  mpz_t upper[2];
  mpz_inits(upper[0], upper[1], NULL);
  for (int i = 0; i < M * D; i++) low[i] = x[i] & 0xffff, high[i] = x[i] >> 16;
  evaluate(low, 1, y), evaluate(high, 1, upper);
  mpz_addmul_ui(y[0], upper[0], 1 << 16), mpz_addmul_ui(y[1], upper[1], 1 << 16);
  mpz_clears(upper[0], upper[1], NULL);
}

// ---- Challenges and combinations ----
static void challenge(int8_t *c) { // 30 coefficients +-1 and 13 coefficients +-2
  memset(c, 0, D);
  for (int n = 0; n < 43;) {
    int u = rnd() % D;
    if (!c[u]) c[u] = (n++ < 30 ? 1 : 2) * (rnd() & 1 ? 1 : -1);
  }
}
static void add_product(int32_t *z, const int8_t *c, const int16_t *s, int groups) { // z += c s
  int16_t both[3 * D * 8] __attribute__((aligned(64))); // -s, s, -s
  int one[30], two[13], n1 = 0, n2 = 0;
  for (int u = 0; u < D; u++) { // the window of 64 cells that holds X^u s or -X^u s
    int start = 8 * (c[u] > 0 ? D - u : 2 * D - u);
    if (abs(c[u]) == 1) one[n1++] = start;
    if (abs(c[u]) == 2) two[n2++] = start;
  }
  for (int g = 0; g < groups; g++) {
    for (int i = 0; i < 16; i++) {
      V x = ((const V *)s)[g * 16 + i], minus = _mm512_sub_epi16(_mm512_setzero_si512(), x);
      ((V *)both)[i] = minus, ((V *)both)[16 + i] = x, ((V *)both)[32 + i] = minus;
    }
    V a[16];
    for (int i = 0; i < 16; i++) a[i] = _mm512_setzero_si512();
    for (int n = 0; n < 13; n++)
      for (int i = 0; i < 16; i++) a[i] = _mm512_add_epi16(a[i], _mm512_loadu_si512(both + two[n] + 32 * i));
    for (int i = 0; i < 16; i++) a[i] = _mm512_add_epi16(a[i], a[i]);
    for (int n = 0; n < 30; n++)
      for (int i = 0; i < 16; i++) a[i] = _mm512_add_epi16(a[i], _mm512_loadu_si512(both + one[n] + 32 * i));
    V *o = (V *)z + g * 32;
    for (int i = 0; i < 16; i++) {
      o[2 * i] = _mm512_add_epi32(o[2 * i], _mm512_cvtepi16_epi32(_mm512_castsi512_si256(a[i])));
      o[2 * i + 1] = _mm512_add_epi32(o[2 * i + 1], _mm512_cvtepi16_epi32(_mm512_extracti64x4_epi64(a[i], 1)));
    }
  }
}
static Column col[K];
static int8_t c[K][D];
static int32_t *z, *t;
static void combine(void) {
  memset(z, 0, 4 * M * D), memset(t, 0, 4 * TCELLS);
  for (int i = 0; i < K; i++) add_product(z, c[i], col[i].s, M / 8), add_product(t, c[i], col[i].nib, TCELLS / D / 8);
}
static double norm(const int32_t *x, size_t n) {
  double s = 0;
  for (size_t i = 0; i < n; i++) s += (double)x[i] * x[i];
  return sqrt(s);
}
// The checks of Ver on the combination. Returns a bit for each: norms, A' t, A z, the value at zeta.
static int check(void) {
  double bound = 1.15 * sqrt(82 * 56);
  int ok = norm(z, M * D) <= bound * 96 * sqrt(M * D) && norm(t, TCELLS) <= bound * 4.61 * sqrt(RANK * NIBS * D);
  u64 left[RANK * D];
  int same = 1;
  for (int i = 0; i < K; i++)
    if (!reduced(col[i].C1, RANK1 * D, A1->q)) return ok;
  commit(A1, t, 1, left);
  for (int r = 0; r < RANK1; r++)
    for (int u = 0; u < D; u++) {
      int64_t s = 0;
      for (int i = 0; i < K; i++)
        for (int v = 0; v < D; v++) s += (v <= u ? c[i][v] : -c[i][v]) * (int64_t)col[i].C1[r * D + ((u - v) & 63)];
      same &= (u64)(s % (int64_t)A1->q + A1->q) % A1->q == left[r * D + u];
    }
  ok |= same << 1, same = 1;
  commit(A, z, 1, left);
  for (int r = 0; r < RANK; r++)
    for (int u = 0; u < D; u++) {
      int64_t s = 0;
      for (int k = NIBS - 1; k >= 0; k--) s = 16 * s + t[at(r * NIBS + k, u)];
      same &= (u64)(s % (int64_t)A->q + A->q) % A->q == left[r * D + u];
    }
  ok |= same << 2;
  mpz_t y[2], sum[2], rd[2], x;
  mpz_inits(y[0], y[1], sum[0], sum[1], rd[0], rd[1], x, NULL);
  evaluate_any(z, y);
  for (int i = 0; i < K; i++) {
    mpz_set_ui(rd[0], 0), mpz_set_ui(rd[1], 0);
    for (int u = D - 1; u >= 0; u--) {
      mpz_set_si(x, c[i][u]);
      mpz_mul_ui(rd[u % 2], rd[u % 2], BASE), mpz_add(rd[u % 2], rd[u % 2], x);
    }
    mpz_mul_ui(x, rd[1], BASE);
    mpz_addmul(sum[0], rd[0], col[i].y[0]), mpz_addmul(sum[0], x, col[i].y[1]);
    mpz_addmul(sum[1], rd[0], col[i].y[1]), mpz_addmul(sum[1], rd[1], col[i].y[0]);
  }
  ok |= (mpz_congruent_p(sum[0], y[0], p) && mpz_congruent_p(sum[1], y[1], p)) << 3;
  mpz_clears(y[0], y[1], sum[0], sum[1], rd[0], rd[1], x, NULL);
  return ok;
}

// ---- The spot check of y = M x: a secret functional on y, and the functional on x that it induces ----
typedef struct {
  const Matrix *m;
  u64 on_y[RANK * D], *on_x, sum;
} Spot;
static Spot prepare(const Matrix *m) {
  static u64 secret[RANK][D];
  Spot S = {m, {0}, zalloc((size_t)m->groups * D * 64), 0};
  for (int r = 0; r < m->rows; r++) {
    for (int s = 0; s < D; s++) secret[r][s] = rnd() % m->q;
    for (int u = 0; u < D; u++) {
      u128 x = 0;
      for (int s = 0; s < D; s++) x += (u128)secret[r][s] * m->ntt[s][u];
      S.on_y[r * D + u] = x % m->q;
    }
  }
  for (int j = 0; j < 8 * m->groups; j++) {
    u64 v[D];
    for (int s = 0; s < D; s++) {
      u128 x = 0;
      for (int r = 0; r < m->rows; r++) x += (u128)secret[r][s] * (u64)unpack(entry(m, s, r, j / 8))[j % 8];
      v[s] = x % m->q;
    }
    for (int u = 0; u < D; u++) {
      u128 x = 0;
      for (int s = 0; s < D; s++) x += (u128)v[s] * m->ntt[s][u];
      S.sum = (S.sum + (S.on_x[at(j, u)] = x % m->q)) % m->q;
    }
  }
  return S;
}
static int spot(const Spot *S, const int16_t *x, const u64 *y) { // also checks that the cells lie in [-166, 166]
  V a[4] = {{0}}, half = _mm512_set1_epi64(HALF);
  __mmask8 far = 0;
  for (int i = 0; i < S->m->groups * D; i += 4)
    for (int k = 0; k < 4; k++) {
      V cell = load(x, 0, i + k) + half;
      far |= _mm512_cmpgt_epu64_mask(cell, half + half);
      a[k] = _mm512_madd52lo_epu64(a[k], cell, ((V *)S->on_x)[i + k]);
    }
  u128 left = 0, right = (u128)HALF * S->sum;
  for (int i = 0; i < 32; i++) left += (u64)a[i / 8][i % 8];
  for (int i = 0; i < S->m->rows * D; i++) right += (u128)S->on_y[i] * y[i];
  return !far && left % S->m->q == right % S->m->q;
}
// What a stranger checks on receiving s, C and C': that C and C' are reduced, two spot checks, and the stages of the name.
static Spot first, second;
static int receive(const Column *c) {
  static int16_t nib[TCELLS] __attribute__((aligned(64)));
  u64 last[2 * D];
  if (!reduced(c->C, RANK * D, A->q)) return 0;
  if (!reduced(c->C1, RANK1 * D, A1->q)) return 0;
  cut(c->C, RANK, NIBS, 4, 8, A->q, nib);
  stages(c->C1, last);
  return spot(&first, c->s, c->C) && spot(&second, nib, c->C1) && !memcmp(last, c->last, sizeof last);
}

int main(void) {
  mpz_t x, zeta, value;
  mpz_inits(p, total, x, zeta, value, NULL);
  mpz_ui_pow_ui(p, BASE, 32), mpz_add_ui(p, p, 1), mpz_export(P, 0, -1, 8, 0, 0, p);
  mpz_sub_ui(x, p, 2), mpz_divexact_ui(x, x, BASE - 1), mpz_mul_ui(x, x, HALF), mpz_export(SHIFT, 0, -1, 8, 0, 0, x);
  PINV = 1;
  for (int i = 0; i < 6; i++) PINV *= 2 - P[0] * PINV;
  PINV = -PINV;
  A = matrix((1ULL << 40) - 4479, RANK, M), A1 = matrix((1ULL << 32) - 639, RANK1, RANK * NIBS);
  B[0] = matrix((1 << 27) - 639, 4, 144), B[1] = matrix((1 << 20) - 383, 2, 108), B[2] = matrix((1 << 16) - 1023, 2, 40);
  z = zalloc(4 * M * D), t = zalloc(4 * TCELLS);
  gmp_randstate_t state;
  gmp_randinit_mt(state);
  static u64 h[2 * M][5], sum[2 * M][5];
  for (int i = 0; i < K; i++) {
    col[i].s = zalloc(2 * M * D), col[i].nib = zalloc(2 * TCELLS), mpz_inits(col[i].y[0], col[i].y[1], NULL);
    memset(h, 0, sizeof h);
    for (int j = 0; j < 2 * M; j++) mpz_urandomm(x, state, p), mpz_export(h[j], 0, -1, 8, 0, 0, x);
    canonical(h, col[i].s), commit(A, col[i].s, 0, col[i].C), chain(col + i);
  }
  Column *last = col + K - 1; // h is its polynomial
  TIME("digits of one set", 20, 1, canonical(h, last->s));
  TIME("first commitment, one pass over A", 20, 1, commit(A, last->s, 0, last->C));
  TIME("second commitment and name stages", 50, 1, chain(last));
  mpz_urandomm(zeta, state, p);
  TIME("powers of zeta, per seal", 10, 1, powers(zeta));
  TIME("value at zeta, per column", 10, K, for (int i = 0; i < K; i++) evaluate(col[i].s, 0, col[i].y));
  int largest = 0, tries = 0, passed = 0;
  for (; tries < 20; tries++) {
    for (int i = 0; i < K; i++) challenge(c[i]);
    combine();
    passed += check() == 15;
    for (int i = 0; i < M * D; i++) largest = abs(z[i]) > largest ? abs(z[i]) : largest;
  }
  TIME("combination z and t, per column", 10, K, combine());
  TIME("checks on the combination, per seal", 5, 1, check());
  first = prepare(A), second = prepare(A1);
  int spots = 0;
  TIME("check of one received set", 10, K, spots = 0; for (int i = 0; i < K; i++) spots += receive(col + i));
  u64 point[5] = {0}, gamma[5] = {0}, v[5];
  mpz_mul_2exp(x, zeta, 320), mpz_mod(x, x, p), mpz_export(point, 0, -1, 8, 0, 0, x), memcpy(gamma, point, 40);
  TIME("one term of Qt", 10, 1, quotient(h, point, gamma, sum, v));

  mpz_import(x, 5, -1, 8, 0, 0, v), mpz_set(value, last->y[0]), mpz_addmul(value, zeta, last->y[1]);
  printf("h(zeta) from the digits equals h(zeta) by Horner's rule: %d\n", mpz_congruent_p(x, value, p));
  printf("honest combinations accepted: %d of %d; largest cell of z %d; last norms 2^%.2f and 2^%.2f\n", passed, tries,
         largest, log2(norm(z, M * D)), log2(norm(t, TCELLS)));
  printf("checks passed, as bits (norms 1, A't 2, Az 4, value 8): honest %d", check());
  mpz_add_ui(col[3].y[1], col[3].y[1], 1), printf(", false y %d", check()), mpz_sub_ui(col[3].y[1], col[3].y[1], 1);
  col[3].C1[7] ^= 1, printf(", false C' %d", check()), col[3].C1[7] ^= 1;
  z[99]++, printf(", cell of z %d", check()), z[99]--;
  t[99]++, printf(", cell of t %d\n", check()), t[99]--;
  for (int half = 0; half < 2; half++) { // y + d, where rd(c) d has one nonzero coordinate
    mpz_t r[2], keep[2];
    mpz_inits(r[0], r[1], NULL), mpz_init_set(keep[0], col[3].y[0]), mpz_init_set(keep[1], col[3].y[1]);
    for (int u = D - 1; u >= 0; u--) mpz_set_si(x, c[3][u]), mpz_mul_ui(r[u % 2], r[u % 2], BASE), mpz_add(r[u % 2], r[u % 2], x);
    mpz_add(col[3].y[half], col[3].y[half], r[0]), mpz_submul_ui(col[3].y[!half], r[1], half ? BASE : 1);
    printf("%salse in coordinate %d only %d", half ? ", f" : "value f", half, check());
    mpz_set(col[3].y[0], keep[0]), mpz_set(col[3].y[1], keep[1]);
  }
  // Openings that meet the three equations. Cell 0 of a column rises by 2^17, within the norm, and then by 2^19.
  for (int shift = 17; shift <= 19; shift += 2) {
    Column keep = col[0];
    u64 extra[RANK * D];
    memset(z, 0, 4 * M * D), z[0] = 1 << shift, commit(A, z, 1, extra);
    for (int i = 0; i < RANK * D; i++) col[0].C[i] = (col[0].C[i] + extra[i]) % A->q;
    chain(col), combine(), mpz_add_ui(col[0].y[0], col[0].y[0], 1 << shift);
    for (int u = 0; u < D; u++) z[at(0, u)] += c[0][u] * (1 << shift);
    printf(shift == 17 ? "; true openings: large cells of z %d" : ", long z %d", check());
    mpz_sub_ui(col[0].y[0], col[0].y[0], 1 << shift), memcpy(col[0].C, keep.C, sizeof keep.C), chain(col);
  }
  for (int r = 0; r < RANK; r++)
    for (int u = 0; u < D; u++) col[0].nib[at(r * NIBS, u)] += 256, col[0].nib[at(r * NIBS + 1, u)] -= 16;
  commit(A1, col[0].nib, 0, col[0].C1), combine(), printf(", long t %d", check());
  chain(col), combine(), col[3].C1[7] += A1->q, printf(", C' not reduced %d\n", check()), col[3].C1[7] -= A1->q;
  printf("received sets accepted: %d of %d", spots, K);
  last->s[5] ^= 1, printf("; with a cell of s changed %d", receive(last)), last->s[5] ^= 1;
  last->C[5] ^= 1, printf(", of C %d", receive(last)), last->C[5] ^= 1;
  last->C1[5] ^= 1, printf(", of C' %d\n", receive(last)), last->C1[5] ^= 1;
  Column other = *last; // the last set, under the name of the first
  memcpy(other.last, col[0].last, sizeof other.last);
  printf("a set under another's name %d", receive(&other));
  memcpy(other.C1, col[0].C1, sizeof other.C1), printf(", with the other's C' %d", receive(&other));
  u64 inverse = 1; // of q' mod 2^32. C' + j q' is C' mod q', and j makes its digits those of the other C'.
  for (int i = 0; i < 5; i++) inverse *= 2 - A1->q * inverse;
  for (int i = 0; i < RANK1 * D; i++)
    other.C1[i] = last->C1[i] + (1 + (uint32_t)((col[0].C1[i] - last->C1[i]) * inverse)) * A1->q;
  printf(", with C' not reduced %d", receive(&other));
  int i = 0, same = 0;
  while (last->C[i] + 8 * ((1ULL << 40) / 15) >= A->q) i++;
  last->C[i] += A->q, same = receive(last), last->C[i] -= A->q;
  printf("; C not reduced %d", same);
  while (last->s[at(0, 0)] > 0) last--; // a digit of 332 more, and the next digit of one less
  last->s[at(0, 0)] += BASE, last->s[at(0, 2)]--, commit(A, last->s, 0, last->C), chain(last);
  printf("; a digit out of range %d\n", receive(last));
}
