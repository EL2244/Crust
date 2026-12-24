/* The Toeplitz multiplication for P-521 in 54 word products (chapter 9), finished in three orders: all nine columns and
 * then their carries, the order of the C implementation; a block row at a time, with three live sums; a column at a time, with
 * one. Each is compiled as it stands and with scheduling hints, asm statements that keep the running sum in registers
 * and the word products in the order of the source; they are empty, or on x86-64 hold the multiply-add.
 * Without hints the compiler is free to reorder, and the three orders describe the source only.
 * Nine limbs of 58 bits; operands have limbs up to 7·(2^58 + 2^14), the last half of that, results up to 2^58 + 2^14. */
#include "check.h"

#define INLINE static inline __attribute__((always_inline))
#define UNROLL _Pragma("GCC unroll 17")
#define MASK ((1ull << 58) - 1)
enum { ALL, ROWS, COLUMNS };

INLINE u128 mac(u128 sum, uint64_t x, const uint64_t *y, int hints) {
  if (!hints) return sum + (u128)x * *y;
  union { u128 all; uint64_t w[2]; } s = {sum};
#ifdef __x86_64__
  uint64_t high;
  __asm__ volatile("mulq %4\n\taddq %2, %0\n\tadcq %3, %1" : "+r"(s.w[0]), "+r"(s.w[1]), "+a"(x), "=&d"(high) : "m"(*y) : "cc", "memory");
#else
  s.all += (u128)x * *y;
  __asm__ volatile("" : "+r"(s.w[0]), "+r"(s.w[1]) : : "memory");
#endif
  return s.all;
}
/* row adds a row of a 3×3 block, with the diagonals d from right to left, times the vector x. */
INLINE u128 row(u128 sum, const uint64_t *d, const uint64_t *x, int hints) {
  UNROLL for (int j = 0; j < 3; j++) sum = mac(sum, x[j], d + 2 - j, hints);
  return sum;
}
INLINE void stored(void *p, int hints) { if (hints) __asm__ volatile("" : : "r"(p) : "memory"); }

INLINE void mul(uint64_t *z, const uint64_t *a, const uint64_t *b, int order, int hints) {
  /* x = b + 2p, whose thirds step down by more than a limb; d(l) and d(l) + d(l + 3) + d(l + 6) from l = −8 on */
  const uint64_t step = SPOIL(1) ? 7 : 8, height[3] = {1 + 2 * step, 1 + step, 1};
  uint64_t x[9], d[17], s[11], gap[3][3];
  UNROLL for (int i = 0; i < 9; i++) x[i] = b[i] + (height[i / 3] << 58) - (i ? height[(i - 1) / 3] : 2);
  UNROLL for (int i = 0; i < 17; i++) d[i] = i < 8 ? 2 * a[i + 1] : a[i - 8];
  UNROLL for (int i = 10; i >= 0; i--) s[i] = i > 7 ? d[i] + d[i + 3] + d[i + 6] : s[i + 3] + a[i + 1];
  UNROLL for (int i = 0; i < 3; i++) gap[0][i] = x[3 + i] - x[6 + i], gap[1][i] = x[i] - x[6 + i], gap[2][i] = x[i] - x[3 + i];
  stored(x, hints), stored(d, hints), stored(s, hints), stored(gap, hints);
  u128 e[3][3], c[9], carry = 0; /* T(−1)·(X1 − X2), T(0)·(X0 − X2), T(1)·(X0 − X1) */
  UNROLL for (int g = 0; g < 3; g++) UNROLL for (int i = 0; i < 3; i++) e[g][i] = row(0, d + 3 + 3 * g + i, gap[g], hints);
  if (order != ALL) stored(e, hints);
#define SHARED(g, i) (g == 0 ? e[0][i] + e[1][i] : g == 1 ? e[2][i] - e[0][i] : -e[2][i] - e[1][i])
#define CLOSE(k, sum) (carry = (sum), z[k] = (uint64_t)carry & MASK >> (k == 8), carry >>= 58 - (k == 8))
  UNROLL for (int g = 0; g < 3; g++) {
    const uint64_t *v = x + 6 - 3 * g;
    if (order == COLUMNS) {
      UNROLL for (int i = 0; i < 3; i++) CLOSE(3 * g + i, row(SHARED(g, i), s + 3 * g + i, v, hints) + carry);
      continue;
    }
    UNROLL for (int i = 0; i < 3; i++) c[3 * g + i] = SHARED(g, i);
    UNROLL for (int j = 0; j < 3; j++) UNROLL for (int i = 0; i < 3; i++)
      c[3 * g + i] = mac(c[3 * g + i], v[j], s + 3 * g + i + 2 - j, hints);
    if (order == ROWS) UNROLL for (int i = 0; i < 3; i++) CLOSE(3 * g + i, c[3 * g + i] + carry);
  }
  if (order == ALL) UNROLL for (int k = 0; k < 9; k++) CLOSE(k, c[k] + carry);
  carry += z[0]; /* below 2^71 */
  z[0] = (uint64_t)carry & MASK, z[1] += SPOIL(2) ? (uint64_t)carry >> 58 : (uint64_t)(carry >> 58);
}

static uint64_t x[9], y[9];
#define FORM(name, order, hints) \
  static __attribute__((noinline)) void name(uint64_t *z, const uint64_t *a, const uint64_t *b) { mul(z, a, b, order, hints); } \
  static void chain_##name(void) { for (int i = 0; i < 1000; i++) name(x, x, y); }
FORM(all, ALL, 0) FORM(rows, ROWS, 0) FORM(columns, COLUMNS, 0)
FORM(all_hints, ALL, 1) FORM(rows_hints, ROWS, 1) FORM(columns_hints, COLUMNS, 1)

static big value(const uint64_t *a) {
  big r = {{0}};
  for (int i = 0; i < 9; i++) r = big_add(r, big_of(a[i], 58 * i));
  return r;
}
static void element(uint64_t *a, int test, int weight) {
  for (int i = 0; i < 9; i++) a[i] = limb(test, 0, weight * ((1ll << 58) + (1 << 14)) >> (i == 8));
}

static void test(void) {
  void (*form[])(uint64_t *, const uint64_t *, const uint64_t *) = {all, rows, columns, all_hints, rows_hints, columns_hints};
  big p = P521;
  for (int i = 0; i < 4000; i++) {
    uint64_t a[9], b[9], z[9];
    element(a, i, 7), element(b, i, 7);
    big ab = big_mul(value(a), value(b));
    for (int k = 0; k < 6; k++) {
      memcpy(z, a, 72), form[k](z, z, b);
      int within = 1;
      for (int j = 0; j < 9; j++) within &= z[j] <= ((1ull << 58) + (1 << 14)) >> (j == 8);
      expect(within && congruent(value(z), ab, p), "product", i);
    }
  }
}

static void timing(void) {
  element(x, 4, 1), element(y, 4, 1);
  RACE("columns", "P-521", "portable", "dependent product", {"all columns first", chain_all, 1000}, {"by block rows", chain_rows, 1000},
       {"by columns", chain_columns, 1000}, {"all columns first; hints", chain_all_hints, 1000},
       {"by block rows; hints", chain_rows_hints, 1000}, {"by columns; hints", chain_columns_hints, 1000});
}
