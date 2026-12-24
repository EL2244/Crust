/* The multiplication of code/small/c/p384.c for AArch64, with each chain of carries in one asm statement: gcc keeps a carry in the
 * flags within a statement only. main compares it with mul. */
#include <string.h>
#include "p384.c"

#define T3 "+r"(t[0]), "+r"(t[1]), "+r"(t[2])
#define B3 "rZ"(b[0]), "rZ"(b[1]), "rZ"(b[2])
/* t += b or t -= b over 3, 5 or 6 words; the additions return the carry */
static inline void add3(uint64_t *t, const uint64_t *b) {
  __asm__("adds %0, %0, %x3\n adcs %1, %1, %x4\n adc %2, %2, %x5" : T3 : B3 : "cc");
}
static inline uint64_t add5(uint64_t *t, const uint64_t *b) {
  unsigned c;
  __asm__("adds %0, %0, %x6\n adcs %1, %1, %x7\n adcs %2, %2, %x8\n adcs %3, %3, %x9\n adcs %4, %4, %x10"
      : T3, "+r"(t[3]), "+r"(t[4]), "=@cccs"(c) : B3, "rZ"(b[3]), "rZ"(b[4]));
  return c;
}
static inline uint64_t add6(uint64_t *t, const uint64_t *b) {
  unsigned c;
  __asm__("adds %0, %0, %x7\n adcs %1, %1, %x8\n adcs %2, %2, %x9\n adcs %3, %3, %x10\n adcs %4, %4, %x11\n adcs %5, %5, %x12"
      : T3, "+r"(t[3]), "+r"(t[4]), "+r"(t[5]), "=@cccs"(c) : B3, "rZ"(b[3]), "rZ"(b[4]), "rZ"(b[5]));
  return c;
}
static inline void sub5(uint64_t *t, const uint64_t *b) {
  __asm__("subs %0, %0, %x5\n sbcs %1, %1, %x6\n sbcs %2, %2, %x7\n sbcs %3, %3, %x8\n sbc %4, %4, %x9"
      : T3, "+r"(t[3]), "+r"(t[4]) : B3, "rZ"(b[3]), "rZ"(b[4]) : "cc");
}

static inline uint64_t chained_fold(uint64_t *t, uint64_t h3, uint64_t bias) {
  uint64_t h0 = t[6], h1 = t[7], h2 = t[8], e[5] = {h0 << 32, h1 << 32 | h0 >> 32, h2 << 32 | h1 >> 32, h3 << 32 | h2 >> 32, 0};
  uint64_t top = h3 + add5(t, (uint64_t[]){h0, h1, h2, h1, h2}), f[6] = {t[0], e[0], e[1], e[2], e[3], top};
  sub5(f, e);
  add3(f + 2, (uint64_t[]){h0, h3 + bias, 0});
  t[0] = f[0];
  return add5(t + 1, f + 1);
}

static __attribute__((noinline)) void chained(uint64_t *z, const uint64_t *x, const uint64_t *y) {
  uint64_t t[12] = {0};
  UNROLL for (int i = 0; i < 6; i++) UNROLL for (int odd = 0; odd < 2; odd++) {
    uint64_t p[6];
    UNROLL for (int j = 0; j < 6; j += 2) p[j] = x[j + odd] * y[i], p[j + 1] = (u128)x[j + odd] * y[i] >> 64;
    if (odd) add6(t + i + 1, p);
    else if (i) t[i + 6] = add6(t + i, p);
    else UNROLL for (int j = 0; j < 6; j++) t[j] = p[j];
  }
  uint64_t c = chained_fold(t + 3, 0, 1), m = opaque(chained_fold(t, c, 0) - 1);
  add6(t, (uint64_t[]){m >> 32, m << 32, m << 1, m, m, m});
  UNROLL for (int i = 0; i < 6; i++) z[i] = t[i];
}

/* Words whose halves are near 0 or near 2^32 make long carries. */
int main(void) {
  uint64_t s = 1, x[12], a[6], b[6];
  for (int n = 0; n < 1000000; n++) {
    for (int i = 0; i < 12; i++) {
      s = s * 6364136223846793005u + 1442695040888963407u;
      uint64_t small = s >> 28 & 0x100000001;
      x[i] = s >> 62 == 0 ? small : s >> 62 == 1 ? ~small : s ^ s << 29;
    }
    mul(a, x, x + 6), chained(b, x, x + 6);
    if (memcmp(a, b, sizeof a)) return 1;
  }
  return 0;
}
