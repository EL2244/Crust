/* Squarings modulo p = 2^384 − δ on public values, with the products and the order of additions of c/p384.c. An element is
 * any six words, not reduced below p. The three forms differ in the carries at the end of a fold (chapter 8):
 *   EXACT   passes all of them on;
 *   BRANCH  branches on the carry out of the top word, and is exact;
 *   LOSSY   drops that carry, and the one into the top word; its results have to be checked.
 * RARE(x, c, w) marks each place: c is added to x, and the carry out of w bits is dropped or branched on. */
#define fastp_field384 copy_field384
#define fastp_mulx384 copy_mulx384
#define fastp_words384 copy_words384
#include "p384.c"
#ifndef RARE
#define RARE(x, c, w)
#endif
#define INLINE static inline __attribute__((always_inline))
enum { EXACT, BRANCH, LOSSY };

/* lossy_fold is fold for h3 = 0 without its last two carries. The word f3 is below 2^32 + 1. */
INLINE void lossy_fold(uint64_t *t) {
  uint64_t h0 = t[6], h1 = t[7], h2 = t[8], c = 0;
  uint64_t t0 = adc(t[0], h0, &c), t1 = adc(t[1], h1, &c), t2 = adc(t[2], h2, &c);
  uint64_t t3 = adc(t[3], h1, &c), t4 = adc(t[4], h2, &c);
  RARE(t[5], c, 64);
  t[5] += c;
  uint64_t e0 = h0 << 32, e1 = h1 << 32 | h0 >> 32, e2 = h2 << 32 | h1 >> 32, e3 = h2 >> 32;
  c = 0;
  t[0] = sbb(t0, e0, &c);
  uint64_t f0 = sbb(e0, e1, &c), f1 = sbb(e1, e2, &c), f2 = sbb(e2, e3, &c), f3 = e3 - c;
  c = 0;
  f1 = adc(f1, h0, &c), f2 = adc(f2, 0, &c), f3 += c;
  c = 0;
  t[1] = adc(t1, f0, &c), t[2] = adc(t2, f1, &c), t[3] = adc(t3, f2, &c);
  RARE(t4, f3 + c, 64);
  t[4] = t4 + f3 + c;
}

/* add_delta adds c·δ, for c = 0 or 1, to a sum that has just carried if c is 1, and so cannot carry again. */
INLINE void add_delta(uint64_t *t, uint64_t c) {
  uint64_t m = -c, delta[6] = {m << 32 | c, m >> 32, c, 0, 0, 0};
  c = 0;
  UNROLL for (int i = 0; i < 6; i++) t[i] = adc(t[i], delta[i], &c);
}

/* branching_fold is fold for h3 = 0. It returns the carry. */
INLINE uint64_t branching_fold(uint64_t *t) {
  uint64_t top = t[5], c = fold(t, 0, 0);
  RARE(top, t[5] - top, 64);
  return (void)top, c;
}

INLINE void finish384(uint64_t *z, uint64_t *t, int form) {
  if (form == EXACT) {
    add_delta(t, fold(t, fold(t + 3, 0, 0), 0));
  } else if (form == BRANCH) {
    if (__builtin_expect(branching_fold(t + 3), 0)) add_delta(t + 3, 1);
    if (__builtin_expect(branching_fold(t), 0)) add_delta(t, 1);
  } else {
    lossy_fold(t + 3);
    lossy_fold(t);
  }
  UNROLL for (int i = 0; i < 6; i++) z[i] = t[i];
}

INLINE void square384(uint64_t *x, int form) {
  uint64_t t[12] = {0}, c = 0;
  u128 d[6];
  rows(t, x, x, 1);
  UNROLL for (int i = 1; i < 12; i++) t[i] = adc(t[i], t[i], &c);
  UNROLL for (int i = 0; i < 6; i++) d[i] = (u128)x[i] * x[i];
  UNROLL for (int i = 0; i < 12; i++) t[i] = adc(t[i], (uint64_t)(d[i / 2] >> 64 * (i % 2)), &c);
  finish384(x, t, form);
}

/* squarings384 squares count elements n times, side by side. */
INLINE void squarings384(uint64_t (*x)[6], int count, int form, long n) {
  for (; n > 0; n--) UNROLL for (int i = 0; i < count; i++) square384(x[i], form);
}
