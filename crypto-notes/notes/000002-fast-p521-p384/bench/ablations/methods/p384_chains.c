/* The multiplication for P-384 of the C implementation on 64-bit Arm, with its carry chains in asm statements (chapter 9).
 * A statement holds one chain, whose last link adds the carry to the word above, or the two short chains in the middle of
 * a fold. gcc 13 makes almost no such chains from plain C. Factors are any six words, results are below p. */
// needs: aarch64
// flags: -DFASTP_NO_ASM -ffunction-sections -fdata-sections -Wl,--gc-sections
#include "check.h"
#include "../../../code/small/c/p384.c"

#define INLINE static inline __attribute__((always_inline))
#define LOW(p) ((uint64_t)(p))
#define HIGH(p) ((uint64_t)((p) >> 64))

/* add6 adds x0 to x5 to t[0] to t[5] and returns top plus the carry. */
INLINE uint64_t add6(uint64_t *t, uint64_t top, uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5) {
  __asm__("adds %0, %0, %7\n\tadcs %1, %1, %8\n\tadcs %2, %2, %9\n\tadcs %3, %3, %10\n\tadcs %4, %4, %11\n\tadcs %5, %5, %12\n\tadc %6, %6, xzr"
          : "+&r"(t[0]), "+&r"(t[1]), "+&r"(t[2]), "+&r"(t[3]), "+&r"(t[4]), "+&r"(t[5]), "+&r"(top)
          : "r"(x0), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5) : "cc");
  return top;
}
INLINE uint64_t add5(uint64_t *t, uint64_t top, uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4) {
  __asm__("adds %0, %0, %6\n\tadcs %1, %1, %7\n\tadcs %2, %2, %8\n\tadcs %3, %3, %9\n\tadcs %4, %4, %10\n\tadc %5, %5, xzr"
          : "+&r"(t[0]), "+&r"(t[1]), "+&r"(t[2]), "+&r"(t[3]), "+&r"(t[4]), "+&r"(top)
          : "r"(x0), "r"(x1), "r"(x2), "r"(x3), "r"(x4) : "cc");
  return top;
}

/* The chains A to D of a fold, as in p384.c. */
INLINE uint64_t chained_fold(uint64_t *t, uint64_t h3, uint64_t bias) {
  uint64_t h0 = t[6], h1 = t[7], h2 = t[8], top = add5(t, h3, h0, h1, h2, h1, h2);
  uint64_t f0 = h0 << 32, f1 = h1 << 32 | h0 >> 32, f2 = h2 << 32 | h1 >> 32, f3 = h3 << 32 | h2 >> 32;
  __asm__("subs %0, %0, %1\n\tsbcs %1, %1, %2\n\tsbcs %2, %2, %3\n\tsbcs %3, %3, %4\n\tsbc %4, %4, xzr\n\t"
          "adds %2, %2, %5\n\tadcs %3, %3, %6\n\tadc %4, %4, xzr"
          : "+&r"(t[0]), "+&r"(f0), "+&r"(f1), "+&r"(f2), "+&r"(f3) : "r"(h0), "r"(h3 + bias) : "cc");
  return add5(t + 1, 0, f0, f1, f2, f3, SPOIL(1) ? h3 : top);
}

static __attribute__((noinline)) void chained(uint64_t *z, const uint64_t *x, const uint64_t *y) {
  uint64_t t[13] = {0};
  UNROLL for (int i = 0; i < 6; i++) {
    u128 p[6];
    UNROLL for (int j = 0; j < 6; j++) p[j] = (u128)x[j] * y[i];
    t[i + 6] = add6(t + i, 0, LOW(p[0]), HIGH(p[0]), LOW(p[2]), HIGH(p[2]), LOW(p[4]), HIGH(p[4]));
    t[i + 6] = add5(t + i + 1, t[i + 6] + (SPOIL(2) ? 0 : HIGH(p[5])), LOW(p[1]), HIGH(p[1]), LOW(p[3]), HIGH(p[3]), LOW(p[5]));
  }
  uint64_t m = opaque(chained_fold(t, chained_fold(t + 3, 0, 1), 0) - 1);
  add6(t, 0, m >> 32, m << 32, m << !SPOIL(3), m, m, m);
  UNROLL for (int i = 0; i < 6; i++) z[i] = t[i];
}

static big value(const uint64_t *x) {
  big r = {{0}};
  memcpy(r.w, x, 48);
  return r;
}
static void test(void) {
  static const uint64_t edge[] = {0xffffffff, 0xffffffff00000000, 0x100000000, -2};
  big p = P384;
  for (int i = 0; i < 10000; i++) {
    uint64_t x[12], z[6];
    for (int j = 0; j < 12; j++) x[j] = i % 7 == 6 && random_word() % 2 ? edge[random_word() % 4] : limb(i, INT64_MIN, INT64_MAX) ^ 1ull << 63;
    chained(z, x, x + 6);
    expect(big_equal(value(z), big_mod(big_mul(value(x), value(x + 6)), p)), "product", i);
  }
}

static uint64_t a[6], b[6];
static void plain(void) { for (int i = 0; i < 1000; i++) mul(a, a, b); }
static void in_asm(void) { for (int i = 0; i < 1000; i++) chained(a, a, b); }
static void timing(void) {
  for (int i = 0; i < 6; i++) a[i] = random_word(), b[i] = random_word();
  RACE("carry-chains", "P-384", "portable", "dependent product", {"p384.c", plain, 1000}, {"chains in asm", in_asm, 1000});
}
