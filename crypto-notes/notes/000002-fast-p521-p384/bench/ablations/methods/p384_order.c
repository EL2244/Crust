/* Orders of the word operations for P-384 in compiled code (chapter 9), on the rows and folds of the C implementation.
 *   interleaved   the reduction of one product, in three stages, between the rows of an independent one; empty asm
 *                 statements hold the order of the source. The baseline has the same code with the stages after the rows
 *   layers        the 15 cross products of a squaring in five layers whose products do not overlap, 24 additions
 *   diagonals     the same with the diagonals j − i = 5 to 1 as layers
 * Factors are any six words, results are below p. */
// flags: -DFASTP_NO_ASM -ffunction-sections -fdata-sections -Wl,--gc-sections
#include "check.h"
#include "../../../code/small/c/p384.c"

#define INLINE static inline __attribute__((always_inline))
#define PIN(v) __asm__ volatile("" : "+r"(v))

/* row adds x·y to t[0] to t[5] and writes t[6]: the odd words of x first, then the even ones. A first row has nothing
 * to add to: its even products stand in for the total. */
INLINE void row(uint64_t *t, const uint64_t *x, uint64_t y, int first) {
  u128 p[6];
  uint64_t c = 0;
  PIN(y);
  t[6] = 0;
  if (first) UNROLL for (int j = 0; j < 6; j += 2) p[j] = (u128)x[j] * y, t[j] = p[j], t[j + 1] = p[j] >> 64;
  UNROLL for (int even = 0; even <= 1; even++) {
    if (even && first) break;
    c = 0;
    UNROLL for (int j = !even; j < 6; j += 2) p[j] = (u128)x[j] * y;
    UNROLL for (int j = !even; j < 6; j += 2) t[j] = adc(t[j], p[j], &c), t[j + 1] = adc(t[j + 1], p[j] >> 64, &c);
    if (even) t[6] += SPOIL(1) ? 0 : c;
  }
  PIN(t[6]);
}

/* step sets the twelve words t to x·y and z to the twelve words s modulo p: after the rows, or between them. */
INLINE void step(uint64_t *restrict t, const uint64_t *x, const uint64_t *y, uint64_t *restrict z, uint64_t *restrict s, int between) {
  uint64_t c = 0;
  UNROLL for (int i = 0; i < 6 + 3; i++) {
    if (i < 6) row(t + i, x, y[i], i == 0);
    int stage = between ? (i % 2 ? 0 : i / 2 + 1) : i - 5;
    if (stage < 1 || stage > 3) continue;
    PIN(c);
    if (stage == 1) c = fold(s + 3, c, !SPOIL(2));
    if (stage == 2) c = fold(s, c, 0);
    if (stage == 3) add_p(z, s, c - 1);
    PIN(c);
  }
}
static __attribute__((noinline)) void after(uint64_t *t, const uint64_t *x, const uint64_t *y, uint64_t *z, uint64_t *s) { step(t, x, y, z, s, 0); }
static __attribute__((noinline)) void between(uint64_t *t, const uint64_t *x, const uint64_t *y, uint64_t *z, uint64_t *s) { step(t, x, y, z, s, 1); }

/* Layer k has k + 1 products and fills the words 5 − k to 6 + k. */
static const char layers[15][2] = {{2, 3}, {1, 3}, {2, 4}, {1, 2}, {1, 4}, {3, 4}, {0, 2}, {0, 4}, {1, 5}, {3, 5}, {0, 1}, {0, 3}, {0, 5}, {2, 5}, {4, 5}};
static const char diagonals[15][2] = {{0, 5}, {0, 4}, {1, 5}, {0, 3}, {1, 4}, {2, 5}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}};

INLINE void square(uint64_t *z, const uint64_t *x, const char (*pair)[2]) {
  uint64_t t[12] = {0}, w[10], c;
  u128 d[6];
  UNROLL for (int k = 0; k < 5; k++) {
    UNROLL for (int i = 0; i <= k; i++) {
      u128 p = (u128)x[(int)pair[k * (k + 1) / 2 + i][0]] * x[(int)pair[k * (k + 1) / 2 + i][1]];
      w[2 * i] = p, w[2 * i + 1] = p >> 64;
    }
    c = 0, t[5 - k] = w[0];
    UNROLL for (int i = 1; i <= 2 * k; i++) t[5 - k + i] = adc(t[5 - k + i], w[i], &c);
    t[6 + k] = w[2 * k + 1] + (SPOIL(3) && k == 1 ? 0 : c);
  }
  c = 0;
  UNROLL for (int i = 1; i < 12; i++) t[i] = adc(t[i], t[i], &c);
  UNROLL for (int i = 0; i < 6; i++) d[i] = (u128)x[i] * x[i];
  UNROLL for (int i = 0; i < 12; i++) t[i] = adc(t[i], d[i / 2] >> 64 * (i % 2), &c);
  reduce(z, t);
}
static __attribute__((noinline)) void by_layers(uint64_t *z, const uint64_t *x) { square(z, x, layers); }
static __attribute__((noinline)) void by_diagonals(uint64_t *z, const uint64_t *x) { square(z, x, diagonals); }

static big value(const uint64_t *x, int words) {
  big r = {{0}};
  memcpy(r.w, x, 8 * words);
  return r;
}
static void words(uint64_t *x, int n, int test) {
  static const uint64_t edge[] = {0xffffffff, 0xffffffff00000000, 0x100000000, -2};
  for (int i = 0; i < n; i++) x[i] = test % 7 == 6 && random_word() % 2 ? edge[random_word() % 4] : limb(test, INT64_MIN, INT64_MAX) ^ 1ull << 63;
}

static void test(void) {
  big p = P384;
  for (int i = 0; i < 8000; i++) {
    uint64_t x[6], y[6], z[6], s[12], t[12], u[12];
    words(x, 6, i), words(y, 6, i), words(s, 12, i);
    big xy = big_mul(value(x, 6), value(y, 6)), reduced = big_mod(value(s, 12), p), xx = big_mod(big_mul(value(x, 6), value(x, 6)), p);
    for (int k = 0; k < 2; k++) {
      memcpy(u, s, 96), (k ? between : after)(t, x, y, z, u);
      expect(big_equal(value(t, 12), xy) && big_equal(value(z, 6), reduced), "rows and folds", i);
      (k ? by_diagonals : by_layers)(z, x);
      expect(big_equal(value(z, 6), xx), "square", i);
    }
  }
}

static uint64_t a[2][6], b[6], open[2][12];
#define TWO(name, call) static void name(void) { for (int i = 0; i < 1000; i++) { int k = i % 2; call; } }
TWO(code, mul(a[k], a[k], b))
TWO(folds_after, after(open[k], a[k], b, a[!k], open[!k]))
TWO(folds_between, between(open[k], a[k], b, a[!k], open[!k]))
TWO(code_square, sqr(a[k], a[k]))
TWO(layers_square, by_layers(a[k], a[k]))
TWO(diagonals_square, by_diagonals(a[k], a[k]))

static void timing(void) {
  words(a[0], 12, 4), words(b, 6, 4), words(open[0], 24, 4);
  RACE("interleaved", "P-384", "portable", "products in two chains", {"folds after the rows of the other", folds_after, 1000},
       {"folds between the rows of the other", folds_between, 1000}, {"each product with its folds (p384.c)", code, 1000});
  RACE("cross-products", "P-384", "portable", "squares in two chains", {"rows (p384.c)", code_square, 1000},
       {"layers", layers_square, 1000}, {"diagonals", diagonals_square, 1000});
}
