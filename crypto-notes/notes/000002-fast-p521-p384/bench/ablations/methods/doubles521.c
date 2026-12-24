/* P-521 in double-precision floating point with AVX-512F, eight elements side by side, for public data only (chapter 10):
 * chained columns, limb scales that put the high part of a column in the unit of the next limb, a carry in three
 * operations, three multiplications (121, 66 and 75 limb products), two squarings (66 and 56) and a change to twelve limbs.
 *
 * Limb f of eleven has the weight t^f, t = 2^379, t^11 = 2, and w = 48 (f < 4) or 47 bits. It is a signed integer of at
 * most one unit, 2^(w-1) + 64, stored times 2^-48. Results have one unit, and so have factors, but for the last
 * multiplication, which admits u and v units with uv <= 4. The limb above f is f + 7, and the
 * step there wraps, with a factor 2, for f >= 4. Those rows are summed twice as large, so a term of weight t^e has the
 * factor 1, 2 or 4 for e < 4, e < 15 or above, and belongs to row e - 4 modulo 11. Rounding is to nearest. */
// needs: avx512f avx512dq
// flags: -mavx512f -mavx512dq -ffp-contract=off
#include "check.h"
#include <immintrin.h>
#include <math.h>

typedef double V __attribute__((vector_size(64)));
#define INLINE static inline __attribute__((always_inline))
#define FOR(i, from, to) _Pragma("GCC unroll 16") for (int i = from; i < (to); i++)
#define ALL(x) ((V)_mm512_set1_pd(x))
#define ALIGNED V slot; __asm__ volatile("" : "=m"(slot)) /* makes clang align the stack for its spills */
#define FMA(x, y, z) ((V)_mm512_fmadd_pd(x, y, z))
INLINE double power(int e) { return e < 0 ? 1 / (double)(1ull << -e) : 1ull << e; }
INLINE int twos(int e) { return (e + 7) / 11; }
INLINE int row(int e) { return (e + 7) % 11; }
INLINE int width(int f) { return f < 4 ? 48 : 47; }

/* A chained column: the high sum h stays between 16 and 64 in size, where doubles are 2^-48 or 2^-47 apart, and l sums
 * what the roundings leave. The first subtraction starts from 'from', which adds from - h to l at no cost. A multiply-add
 * in place of the addition keeps l times a scale. */
typedef struct { V h, from, l; int empty; double scale; } column;
static V least, most; /* of the high sums, in tests */
INLINE column start(double h, double more) { return (column){ALL(h), ALL(h + more), ALL(0), 1, 1}; }
INLINE void add(column *c, V u, V v, int sign, int watch) {
  if (sign < 0) u = -u; /* goes into the multiply-adds */
  V h = FMA(u, v, c->h), r = FMA(u, v, c->from - h);
  if (c->scale == 1) c->l = c->empty ? r : c->l + r;
  else c->l = c->empty ? r * ALL(c->scale) : FMA(r, ALL(c->scale), c->l);
  c->h = c->from = h, c->empty = 0;
  if (watch) least = _mm512_min_pd(least, _mm512_abs_pd(h)), most = _mm512_max_pd(most, _mm512_abs_pd(h));
}
INLINE void merge(column *c, column d, int times) {
  c->h = times == 1 ? c->h + d.h : times == -1 ? c->h - d.h : FMA(d.h, ALL(times), c->h);
  c->l = times == 1 ? c->l + d.l : times == -1 ? c->l - d.l : FMA(d.l, ALL(times), c->l);
}
/* Rows that start from 24, with low sums that cancel the 24 of the row below. */
INLINE void starts(column *c) { FOR(f, 0, 11) c[row(f)] = start(SPOIL(1) ? 18 : 24, f < 4 ? -24 * 0x1p-48 : -48 * 0x1p-48); }

/* Three operations carry a limb. */
INLINE void carry(V *out, const V *x) {
  V low[11], high[11];
  FOR(f, 0, 11) low[f] = f < 4 + SPOIL(2) ? _mm512_reduce_pd(x[f], 0x00) : _mm512_reduce_pd(x[f], 0x10), high[f] = x[f] - low[f];
  FOR(f, 0, 11) out[f] = FMA(high[(f + 4) % 11], ALL(width((f + 4) % 11) == 48 ? 0x1p-48 : 0x1p-47), low[f]);
}
/* One multiply-add joins a low sum to the high sum of the row below. */
INLINE void finish(V *out, const column *c) {
  V x[11];
  FOR(f, 0, 11) x[f] = FMA(c[row(f)].l, ALL(f < 4 ? 0x1p48 : 0x1p47), c[row(f + 4)].h);
  carry(out, x);
}
INLINE void twice(V *r, const V *a) { FOR(i, 0, 11) r[i] = a[i] + a[i]; }

INLINE void schoolbook(V *out, const V *a, const V *b, int watch) {
  V a2[11], b2[11];
  column c[11];
  twice(a2, a), twice(b2, b), starts(c);
  FOR(j, 0, 11) FOR(i, 0, 11) add(&c[row(i + j)], (twos(i + j) ? a2 : a)[i], (twos(i + j) > 1 ? b2 : b)[j], 1, watch);
  finish(out, c);
}

/* a_i b_j + a_j b_i = d_i + d_j - (a_i - a_j)(b_i - b_j), d_i = a_i b_i. With S the sum of all d_i, row e = 4 .. 10 has
 * 2S + 2(d_(e+1) + .. + d_10) and row f < 4 has 2S - (d_0 + .. + d_f): two chains, x and y, and 2S = x - 2y at their ends. */
INLINE void symmetric(V *out, const V *a, const V *b, int watch) {
  V a2[11], b2[11];
  column c[11], x = start(36, 0), y = x;
  twice(a2, a), twice(b2, b);
  FOR(k, 0, 7) c[row(10 - k)] = x, add(&x, a2[10 - k], b[10 - k], 1, watch);
  FOR(f, 0, 4) add(&y, a[f], b[f], -1, watch), c[row(f)] = y;
  merge(&x, y, -2);
  FOR(i, 0, 11) FOR(j, i + 1, 11) {
    const V *u = twos(i + j) ? a2 : a, *v = twos(i + j + SPOIL(3)) > 1 ? b2 : b;
    add(&c[row(i + j)], u[j] - u[i], v[i] - v[j], 1, watch);
  }
  FOR(r, 0, 11) merge(&c[r], x, 1);
  finish(out, c);
}

/* Row i of the sum of sign * w[i - j] v[j] by one Toeplitz split, with g[d] = w[d] - w[d - 3]: the product with v0 + v1
 * starts both halves of the rows. */
INLINE void split(column *c, int rows, const V *w, const V *g, const V *v, int n, int sign, column from, int watch) {
  V s[3];
  FOR(j, 0, 3) s[j] = j + 3 < n ? v[j] + v[j + 3] : v[j];
  FOR(i, 0, 3) c[i] = from;
  FOR(j, 0, 3) FOR(i, 0, 3) add(&c[i], w[i - j], s[j], sign, watch);
  FOR(i, 3, rows) c[i] = c[i - 3];
  FOR(j, 0, 3) {
    FOR(i, 0, 3) if (j + 3 < n) add(&c[i], g[i - j], v[j + 3], -sign, watch);
    FOR(i, 3, rows) add(&c[i], g[i - j], v[j], sign, watch);
  }
}
/* x 2^i - y 2^j for limbs or sums x and y, in one operation if i or j is 0. */
INLINE V minus(V x, int i, V y, int j) { return i ? FMA(x, ALL(power(i)), -y) : j ? FMA(-y, ALL(power(j)), x) : x - y; }
/* This form makes the rows of t^2 to t^12 at their own size, so that no limb is doubled: diagonal d of the matrix is
 * w[d] = a_(d+2), with w[d - 11] = 2w[d]. The first split has G[d] = w[d] - w[d - 6], the second g, and H from G. A row is
 * the sum of two chains, whose constants cancel. The factor 2 of the high sums goes into the last multiply-add. */
INLINE void toeplitz(V *out, const V *a, const V *b, int watch) {
  V g[8], G[11], H[12], s[6], x[11];
  column c[11], both[6], scaled = start(SPOIL(7) ? 40 : 24, 0);
  FOR(d, -2, 6) g[2 + d] = minus(a[d + 2], 0, a[(d + 10) % 11], d < 1);
  FOR(d, -2, 9) G[2 + d] = minus(a[d + 2], 0, a[(d + 7) % 11], d < 4);
  FOR(d, -1, 11) H[1 + d] = minus(G[(d + 2) % 11], d > 8 + SPOIL(4) ? -1 : 0, G[(d + 10) % 11], d < 1);
  FOR(j, 0, 6) s[j] = j < 5 ? b[j] + b[j + 6] : b[j];
  scaled.scale = 0x1p48;
  split(both, 6, a + 2, g + 2, s, 6, 1, scaled, watch);
  split(c, 6, G + 2, H + 1, b + 6, 5, -1, start(SPOIL(7) ? -40 : -24, 0), watch), split(c + 6, 5, G + 8, H + 7, b, 6, 1, start(SPOIL(7) ? -40 : -24, 0), watch);
  FOR(i, 0, 11) {
    int f = (i + 2) % 11, below = (i + 4) % 11, plain = f < 2 || below < 2;
    V y = FMA(c[i].l, ALL(plain ? 0x1p48 : 0x1p47), c[below].h + both[below % 6].h);
    y = plain ? y + both[i % 6].l : FMA(y, ALL(2), both[i % 6].l);
    x[f] = f < 2 ? y + y : y;
  }
  carry(out, x);
}

/* The square of n limbs, times sign * t^at. */
INLINE void squared(column *c, const V *a, int n, int at, int sign, int watch) {
  FOR(i, 0, n) FOR(j, i, n) {
    int k = twos(at + i + j) + (i != j);
    V x = k ? a[i] + a[i] : a[i], y = k > 1 ? a[j] + a[j] : a[j];
    add(&c[row(at + i + j)], x, k > 2 ? y + y : y, sign, watch);
  }
}
INLINE void square66(V *out, const V *a, const V *b, int watch) {
  column c[11];
  starts(c), squared(c, a, 11, 0, 1, watch), finish(out, c);
}
/* a = a_0 + tA + t^6 B, a^2 = a_0^2 + 2a_0(tA + t^6 B) + (1 - t^5)(t^2 A^2 - t^7 B^2) + t^7 (A + B)^2. The eleven sums d
 * go on as the rows, and are subtracted five rows higher. Their constants cancel there too. */
INLINE void square56(V *out, const V *a, const V *b, int watch) {
  V s[5];
  column c[11], d[11];
  starts(d), squared(d, a + 1, 5, 2, 1, watch), squared(d, a + 6, 5, 7, -1, watch);
  FOR(r, 0, 11) c[r] = d[r];
  FOR(i, 0, 5) s[i] = a[1 + i] + a[6 + i];
  squared(c, s, 5, 7, 1, watch);
  FOR(f, 0, 11) add(&c[row(f)], f ? a[0] + a[0] : a[0], twos(f) ? a[f] + a[f] : a[f], 1, watch);
  FOR(e, 4, 15) merge(&c[row(e + 5)], d[row(e)], e < 10 + SPOIL(5) ? -1 : -2);
  finish(out, c);
}

/* Twelve limbs, two halves of six: each boundary cuts one of the eleven limbs, which is rounded there. */
static const int at12[13] = {0, 44, 87, 131, 174, 218, 261, 305, 348, 392, 435, 479, 521};
INLINE int at11(int f) { return 379 * f % 521; }
static void twelve(V *out, const V *a) {
  out[0] = ALL(0);
  FOR(k, 0, 11) {
    int f = 7 * k % 11, s = at12[k + 1] - at11(f);
    V large = ALL(1.5 * power(4 + s)), high = a[f] + large - large;
    out[k] = FMA(a[f] - high, ALL(power(at11(f) - at12[k])), out[k]);
    out[k + 1] = high * ALL(power(-s + (SPOIL(6) && k == 7)));
  }
}

#define FORMS(X) X(schoolbook, 0) X(symmetric, 0) X(toeplitz, 0) X(square66, 1) X(square56, 1)
enum { COUNT = 8 };
static V A[COUNT][11], B[COUNT][11], R[COUNT][12];
#define X(f, square) \
  __attribute__((noinline)) static void f##_plain(V *r, const V *a, const V *b) { ALIGNED; f(r, a, b, 0); } \
  static void f##_watched(V *r, const V *a, const V *b) { f(r, a, b, 1); } \
  static void f##_run(void) { for (int n = 0; n < 40; n++) for (int i = 0; i < COUNT; i++) f##_plain(R[i], A[i], B[i]); }
FORMS(X)
#undef X

static int64_t unit(int f) { return (1ll << (width(f) - 1)) + 64; }
/* value reads lane l, and requires integers within the bounds. */
static big value(const V *a, int l, int n, int test) {
  big r = {{0}};
  for (int f = 0; f < n; f++) {
    double x = a[f][l] * 0x1p48;
    expect(x == rint(x) && fabs(x) <= (n == 11 ? unit(f) : 1.5 * power(at12[f + 1] - at12[f] - 1)), "limb", test);
    r = big_add(r, big_of((int64_t)x, n == 11 ? at11(f) : at12[f]));
  }
  return r;
}
static void test(void) {
  V *a = A[0], *b = B[0], *r = R[0];
  for (int t = 0; t < 200; t++) {
    for (int f = 0; f < 11; f++)
      for (int l = 0; l < 8; l++) { /* every fourth case has powers of two, whose products meet ties */
        a[f][l] = (t % 4 == 3 ? 1ll << random_word() % width(f) : limb(t, -unit(f), unit(f))) * 0x1p-48;
        b[f][l] = limb(t + (t == 1 && l % 2 ? -1 : 0), -unit(f), unit(f)) * 0x1p-48;
      }
#define X(f, square) \
    f##_plain(r, a, b); \
    for (int l = 0; l < 8; l++) expect(congruent(value(r, l, 11, t), big_mul(value(a, l, 11, t), value(square ? a : b, l, 11, t)), P521), #f, t);
    FORMS(X)
#undef X
    twelve(r, a);
    for (int l = 0; l < 8; l++) expect(big_equal(value(r, l, 12, t), value(a, l, 11, t)), "twelve limbs", t);
  }
  for (int t = 0; t < 400; t++) { /* four square units */
    static const int u[4][2] = {{2, 2}, {4, 1}, {1, 4}, {3, 1}};
    big want[8], x[2];
    for (int l = 0; l < 8; l++) {
      for (int k = 0; k < 2; k++) {
        x[k] = (big){{0}};
        for (int f = 0; f < 11; f++) {
          int64_t v = limb(t / 4 + k * (t < 8) * l, -u[t % 4][k] * unit(f), u[t % 4][k] * unit(f));
          (k ? b : a)[f][l] = v * 0x1p-48, x[k] = big_add(x[k], big_of(v, at11(f)));
        }
      }
      want[l] = big_mul(x[0], x[1]);
    }
    toeplitz_plain(r, a, b);
    for (int l = 0; l < 8; l++) expect(congruent(value(r, l, 11, t), want[l], P521), "four square units", t);
  }
  /* The high sums of a product are linear in each limb, so they are largest and least where all limbs are at their ends.
   * The Toeplitz form, at two units each, has to keep one binade. */
  for (int two = 0; two < 2; two++) {
    least = most = ALL(24);
    for (int i = 0; i < 1 << 19; i++) {
      for (int f = 0; f < 11; f++)
        for (int l = 0; l < 8; l++) a[f][l] = (unit(f) << two) * ((8 * i + l) >> f & 1 ? 0x1p-48 : -0x1p-48), b[f][l] = (unit(f) << two) * ((8 * i + l) >> (11 + f) & 1 ? 0x1p-48 : -0x1p-48);
      if (two) toeplitz_watched(r, a, b);
      else schoolbook_watched(r, a, b), symmetric_watched(r, a, b);
    }
    expect(_mm512_reduce_min_pd(least) >= 16 && _mm512_reduce_max_pd(most) < (two ? 32 : 64), "binades of products", two);
  }
  /* Those of squarings are sampled, with limbs at their ends or zero, and have to stay 3 inside their binade. */
  least = most = ALL(24);
  for (int i = 0; i < 177147; i += 8) {
    for (int l = 0; l < 8; l++)
      for (int f = 0, digits = i + l; f < 11; f++, digits /= 3) a[f][l] = unit(f) * (digits % 3 - 1) * 0x1p-48;
    square66_watched(r, a, a), square56_watched(r, a, a);
  }
  expect(_mm512_reduce_min_pd(least) >= 19 && _mm512_reduce_max_pd(most) < 29, "binade of squares", 0);
}

static void timing(void) {
  for (int i = 0; i < COUNT; i++)
    for (int f = 0; f < 11; f++)
      for (int l = 0; l < 8; l++) A[i][f][l] = limb(4, -unit(f), unit(f)) * 0x1p-48, B[i][f][l] = limb(4, -unit(f), unit(f)) * 0x1p-48;
  enum { N = 40 * COUNT * 8 };
  RACE("doubles", "P-521", "AVX-512F", "product", {"schoolbook, 121", schoolbook_run, N}, {"symmetric, 66", symmetric_run, N}, {"two Toeplitz levels, 75", toeplitz_run, N});
  RACE("doubles", "P-521", "AVX-512F", "square", {"66 limb products", square66_run, N}, {"56 limb products", square56_run, N});
}
