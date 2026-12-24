/* An element is a residue below p = 2^384 − δ, δ = 2^128 + 2^96 − 2^32 + 1, in six words (chapter 9). */
#include "machine.h"

#define LIMBS 6

/* adc and sbb add and subtract with the carry c. Compilers make chains of carries only from their own forms. */
static inline uint64_t adc(uint64_t x, uint64_t y, uint64_t *c) {
  unsigned long long r;
#if __has_builtin(__builtin_addcll)
  unsigned long long out;
  r = __builtin_addcll(x, y, *c, &out), *c = out;
#elif defined(__x86_64__)
  *c = __builtin_ia32_addcarryx_u64((unsigned char)*c, x, y, &r);
#else
  u128 t = (u128)x + y + *c;
  r = (uint64_t)t, *c = (uint64_t)(t >> 64);
#endif
  return r;
}

static inline uint64_t sbb(uint64_t x, uint64_t y, uint64_t *c) {
  unsigned long long r;
#if __has_builtin(__builtin_subcll)
  unsigned long long out;
  r = __builtin_subcll(x, y, *c, &out), *c = out;
#elif defined(__x86_64__)
  *c = __builtin_ia32_sbb_u64((unsigned char)*c, x, y, &r);
#else
  u128 t = (u128)x - y - *c;
  r = (uint64_t)t, *c = (uint64_t)(t >> 64) & 1;
#endif
  return r;
}

/* add_p sets z to the words t, plus p if mask is all ones, modulo 2^384. */
static inline void add_p(uint64_t *z, const uint64_t *t, uint64_t mask) {
  uint64_t c = 0, m = opaque(mask), p[6] = {m >> 32, m << 32, m << 1, m, m, m};
  UNROLL for (int i = 0; i < 6; i++) z[i] = adc(t[i], p[i], &c);
}

/* fold adds h·δ + bias·2^192 to the six words t[0] to t[5], for h = (t[6], t[7], t[8], h3) with a small h3, and returns
 * the carry. With y = 2^64 and e = 2^32·h, h·δ = h + y²·h + (y − 1)·e (chapter 9). */
static inline uint64_t fold(uint64_t *t, uint64_t h3, uint64_t bias) {
  uint64_t h0 = t[6], h1 = t[7], h2 = t[8], c = 0;
  uint64_t t0 = adc(t[0], h0, &c), t1 = adc(t[1], h1, &c), t2 = adc(t[2], h2, &c); /* h, and the top of y²·h */
  uint64_t t3 = adc(t[3], h1, &c), t4 = adc(t[4], h2, &c), top = h3 + c;
  uint64_t e0 = h0 << 32, e1 = h1 << 32 | h0 >> 32, e2 = h2 << 32 | h1 >> 32, e3 = h3 << 32 | h2 >> 32;
  c = 0;
  t[0] = sbb(t0, e0, &c); /* (y − 1)·e, from word 1 on in f */
  uint64_t f0 = sbb(e0, e1, &c), f1 = sbb(e1, e2, &c), f2 = sbb(e2, e3, &c), f3 = e3 - c;
  c = 0;
  f1 = adc(f1, h0, &c), f2 = adc(f2, h3 + bias, &c), f3 += c; /* the rest of y²·h and of h */
  c = 0;
  t[1] = adc(t1, f0, &c), t[2] = adc(t2, f1, &c), t[3] = adc(t3, f2, &c), t[4] = adc(t4, f3, &c);
  t[5] = adc(t[5], top, &c);
  return c;
}

/* reduce sets z to the twelve words t modulo p. The first fold adds 2^384, which the second turns into δ. So the last
 * carry says whether the folded value v < 2p is p or more: the six words hold v + δ modulo 2^384, which is then v −
 * p. */
static inline void reduce(uint64_t *z, uint64_t *t) {
  uint64_t c = fold(t + 3, 0, 1);
  add_p(z, t, fold(t, c, 0) - 1);
}

/* rows adds the products x[j]·y[i] to t, or those with j > i if upper. A row is two chains, over the even and the odd
 * words of x, whose products do not overlap (chapter 9). */
static inline __attribute__((always_inline)) void rows(uint64_t *t, const uint64_t *x, const uint64_t *y, int upper) {
  UNROLL for (int i = 0; i < 6; i++) UNROLL for (int odd = 0; odd < 2; odd++) {
    uint64_t c = 0;
    u128 p[6];
    UNROLL for (int j = odd; j < 6; j += 2) p[j] = (u128)x[j] * y[i];
    UNROLL for (int j = odd; j < 6; j += 2)
      if (j > i || !upper)
        t[i + j] = adc(t[i + j], (uint64_t)p[j], &c), t[i + j + 1] = adc(t[i + j + 1], (uint64_t)(p[j] >> 64), &c);
    if (!odd) t[i + 6] = c;
  }
}

static __attribute__((noinline)) void mul(uint64_t *z, const uint64_t *x, const uint64_t *y) {
  uint64_t t[12] = {0};
  rows(t, x, y, 0);
  reduce(z, t);
}

static __attribute__((noinline)) void sqr(uint64_t *z, const uint64_t *x) {
  uint64_t t[12] = {0}, c = 0;
  u128 d[6];
  rows(t, x, x, 1);
  UNROLL for (int i = 1; i < 12; i++) t[i] = adc(t[i], t[i], &c);
  UNROLL for (int i = 0; i < 6; i++) d[i] = (u128)x[i] * x[i];
  UNROLL for (int i = 0; i < 12; i++) t[i] = adc(t[i], (uint64_t)(d[i / 2] >> 64 * (i % 2)), &c);
  reduce(z, t);
}

static inline void sub(uint64_t *z, const uint64_t *x, const uint64_t *y) {
  uint64_t t[6], c = 0;
  UNROLL for (int i = 0; i < 6; i++) t[i] = sbb(x[i], y[i], &c);
  add_p(z, t, -c);
}

static inline void add(uint64_t *z, const uint64_t *x, const uint64_t *y) {
  static const uint64_t p[6] = {0xffffffff, 0xffffffff00000000, -2, -1, -1, -1};
  uint64_t t[6], c = 0, top = 0;
  UNROLL for (int i = 0; i < 6; i++) t[i] = adc(x[i], y[i], &top);
  UNROLL for (int i = 0; i < 6; i++) t[i] = sbb(t[i], p[i], &c);
  add_p(z, t, top - c);
}

/* negate sets z = −z if mask, which has passed opaque, is all ones. */
static void negate(uint64_t *z, uint64_t mask) {
  uint64_t plus[6], minus[6];
  UNROLL for (int i = 0; i < 6; i++) plus[i] = z[i] & ~mask, minus[i] = z[i] & mask;
  sub(z, plus, minus);
}

static void canonical(uint64_t *z, const uint64_t *x) {
  UNROLL for (int i = 0; i < 6; i++) z[i] = x[i];
}

static void set(uint64_t *z, const uint64_t *w) { canonical(z, w); }

static void get(uint64_t *w, const uint64_t *x) {
  canonical(w, x);
  w[6] = 0, w[7] = 0, w[8] = 0;
}

#include "words.h"

const field fastp_field384 = {"portable", run, 6, 12, 4, TWICE, table, pick};
#ifdef FASTP_X86
/* table_x is table, but of a secret limb of four entries the low halves come first, then the high ones. */
static uint64_t halves(uint64_t low, uint64_t high) { return (uint32_t)low | high << 32; }
static void table_x(uint64_t *memory, vec x, vec n, uint64_t *t, int first, int size, int secret) {
  for (int i = 0, at = first; i < x.n; i++, at++)
    for (int j = 0; j < 12; j++) {
      uint64_t w = memory[FIELD_AT + 6 * ((j < 6 ? x.at : n.at) + i) + j % 6];
      if (!secret) {
        t[12 * at + j] = w;
      } else {
        uint64_t *low = t + j / 6 * 6 * size + at / 4 * 24 + j % 6 * 4 + at % 4 / 2, *high = low + 2;
        *low = at % 2 ? halves(*low, w) : halves(w, *low >> 32);
        *high = at % 2 ? halves(*high, w >> 32) : halves(w >> 32, *high >> 32);
      }
    }
}

machine fastp_run_mulx384;
const field fastp_mulx384 = {"mulx", IF_MULX(IF_ASM384(fastp_run_mulx384)), 6, 12, 4, STEP, table_x, pick};
#endif
#ifdef FASTP_ARM
machine fastp_run_words384;
const field fastp_words384 = {"words", fastp_run_words384, 6, 12, 8, STEP, fastp_table384w, pick};
#endif
