/* Arithmetic modulo the group orders by folds (chapter 9). n = 2^bits - d, where d has 190 bits (P-384, three words) or
 * 259 (P-521, five words), so a fold replaces the part above 2^bits by its product with d. Two folds bring a·b + c below
 * 2n for a, b, c < n, and also any string of 96 bytes on P-384; a string of 132 bytes on P-521 takes three. One
 * conditional subtraction follows. It is timed beside Montgomery's multiplication, written alike and as in the C
 * implementation, which needs one factor multiplied by 2^(64·words) beforehand. */
#include "check.h"
#include "../../../code/small/c/modulus.c"

#define INLINE static inline __attribute__((always_inline))
typedef struct { int bits, words, d_words; uint64_t n[10], d[5]; } order;

/* mul_add sets the size words of z to x·y + c, which has to fit; nx >= nc or size <= nc + 1. */
INLINE void mul_add(uint64_t *z, int size, const uint64_t *x, int nx, const uint64_t *y, int ny, const uint64_t *c, int nc) {
  uint64_t t[20];
  UNROLL for (int i = 0; i < 20; i++) t[i] = i < nc ? c[i] : 0;
  UNROLL for (int i = 0; i < ny; i++) {
    u128 s = 0;
    UNROLL for (int j = 0; j < nx; j++) s += (u128)x[j] * y[i] + t[i + j], t[i + j] = s, s >>= 64;
    UNROLL for (int j = i + nx; j < size; j++) {
      s += t[j], t[j] = s, s >>= 64;
      if (j >= nc) break; /* the word was empty, so nothing is carried on */
    }
  }
  UNROLL for (int i = 0; i < size; i++) z[i] = t[i];
}

/* fold takes the words x, of which 'high' words lie above 2^bits, to the size words of low + high·d. */
INLINE void fold(uint64_t *x, int high, int size, int bits, const uint64_t *d, int d_words) {
  uint64_t h[9], low[9];
  int at = bits / 64, s = bits % 64, words = (bits + 63) / 64;
  UNROLL for (int i = 0; i < high; i++) h[i] = s ? x[at + i] >> s | x[at + i + 1] << (64 - s) : x[at + i];
  UNROLL for (int i = 0; i < words; i++) low[i] = i < at ? x[i] : x[i] & ((1ull << s) - 1);
  mul_add(x, size, h, high, d, d_words, low, words);
  x[size] = 0;
}

/* once sets z to the words x < 2n, less n unless that is negative. */
INLINE void once(uint64_t *z, const uint64_t *x, int size, const uint64_t *n, int words) {
  uint64_t t[10];
  u128 c = 0;
  UNROLL for (int i = 0; i < size; i++) c = (u128)x[i] - (i < words ? n[i] : 0) - c, t[i] = c, c = c >> 64 & 1;
  uint64_t keep = opaque(-(uint64_t)c);
  UNROLL for (int i = 0; i < words; i++) z[i] = t[i] ^ ((t[i] ^ x[i]) & keep);
}

static order o384 = {384, 6, 3}, o521 = {521, 9, 5};

/* The bounds: 2^768, 2^384 + 2^574, 2^384 + 2^381. */
INLINE void reduce384(uint64_t *z, uint64_t *t) {
  fold(t, 6, 9, 384, o384.d, 3), fold(t, 3, SPOIL(1) ? 6 : 7, 384, o384.d, 3);
  once(z, t, 7, o384.n, 6);
}
static __attribute__((noinline)) void mul_add384(uint64_t *z, const uint64_t *a, const uint64_t *b, const uint64_t *c) {
  uint64_t t[13];
  mul_add(t, 12, a, 6, b, 6, c, 6), reduce384(z, t);
}
/* 2^1042, 2^521 + 2^780, 2^521 + 2^519. */
static __attribute__((noinline)) void mul_add521(uint64_t *z, const uint64_t *a, const uint64_t *b, const uint64_t *c) {
  uint64_t t[19];
  mul_add(t, 18, a, 9, b, 9, c, 9);
  fold(t, 9, 13, 521, o521.d, 5), fold(t, SPOIL(2) ? 4 : 5, 9, 521, o521.d, 5);
  once(z, t, 9, o521.n, 9);
}
/* 2^1056, 2^794, 2^532, 2^521 + 2^270. */
static void wide521(uint64_t *z, uint64_t *t) {
  fold(t, 9, 13, 521, o521.d, 5), fold(t, 5, 9, 521, o521.d, 5);
  if (!SPOIL(3)) fold(t, 1, 9, 521, o521.d, 5);
  once(z, t, 9, SPOIL(4) ? (uint64_t[9]){0} : o521.n, 9);
}

/* montgomery sets z = a·b/2^(64·words) + c modulo n; n[9] holds -1/n modulo 2^64. */
INLINE void montgomery(uint64_t *z, const uint64_t *a, const uint64_t *b, const uint64_t *c, const uint64_t *n, int words) {
  uint64_t t[20], top = 0;
  mul_add(t, 2 * words, a, words, b, words, a, 0);
  UNROLL for (int i = 0; i < words; i++) {
    uint64_t q = t[i] * n[9];
    u128 s = 0;
    UNROLL for (int j = 0; j < words; j++) s += (u128)q * n[j] + t[i + j], t[i + j] = s, s >>= 64;
    s += (u128)t[i + words] + top, t[i + words] = s, top = s >> 64;
  }
  t[2 * words] = top, once(t, t + words, words + 1, n, words);
  u128 s = 0;
  UNROLL for (int i = 0; i < words; i++) s += (u128)t[i] + c[i], t[i] = s, s >>= 64;
  t[words] = s, once(z, t, words + 1, n, words);
}
static __attribute__((noinline)) void montgomery384(uint64_t *z, const uint64_t *a, const uint64_t *b, const uint64_t *c) { montgomery(z, a, b, c, o384.n, 6); }
static __attribute__((noinline)) void montgomery521(uint64_t *z, const uint64_t *a, const uint64_t *b, const uint64_t *c) { montgomery(z, a, b, c, o521.n, 9); }

/* The same from the functions of modulus.c, in place. */
static inline void in_loops(uint64_t *x, const uint64_t *b, const uint64_t *c, const order *o) {
  fastp_mul(x, b, o->n, o->words), fastp_add(x, x, c), fastp_reduce(x, x, o->n);
}

static big value(const uint64_t *x, int words) {
  big r = {{0}};
  memcpy(r.w, x, 8 * words);
  return r;
}
static void prepare(order *o, big n) {
  big d = big_sub(big_of(1, o->bits), n);
  uint64_t inv = n.w[0];
  memcpy(o->n, n.w, 72), memcpy(o->d, d.w, 40);
  for (int i = 0; i < 6; i++) inv *= 2 - o->n[0] * inv;
  o->n[9] = -inv;
}
/* below gives words of all ones, zeros or anything; where they are n or more, a number just below n. */
static void below(uint64_t *x, int test, order *o) {
  for (int i = 0; i < 9; i++) x[i] = i < o->words ? limb(test, INT64_MIN, INT64_MAX) ^ 1ull << 63 : 0;
  if (o->bits == 521) x[8] &= 511;
  if (!fastp_sub((uint64_t[9]){0}, x, o->n)) memcpy(x, o->n, 72), x[0] -= 1 + (test ? random_word() % 3 : 0);
}

static void test(void) {
  big n[2] = {N384, N521};
  prepare(&o384, n[0]), prepare(&o521, n[1]);
  for (int i = 0; i < 6000; i++) {
    order *o = i % 2 ? &o521 : &o384;
    uint64_t a[9], b[9], c[9], z[9] = {0}, t[19] = {0};
    big m = n[i % 2];
    below(a, i / 2, o), below(b, i / 2, o), below(c, i / 2, o);
    big ab = big_mul(value(a, 9), value(b, 9)), plus = value(c, 9);
    (i % 2 ? mul_add521 : mul_add384)(z, a, b, c);
    expect(big_equal(value(z, 9), big_mod(big_add(ab, plus), m)), "a b + c by folds", i);
    (i % 2 ? montgomery521 : montgomery384)(z, a, b, c);
    big r = big_of(1, 64 * o->words);
    expect(big_equal(value(z, 9), big_mod(value(z, 9), m)) && congruent(big_mul(big_sub(value(z, 9), plus), r), ab, m), "Montgomery", i);
    in_loops(a, b, c, o);
    expect(!memcmp(a, z, 72), "modulus.c", i);
    for (int j = 0; j < (i % 2 ? 17 : 12); j++) t[j] = (limb(i / 2, INT64_MIN, INT64_MAX) ^ 1ull << 63) >> (j == 16 ? 32 : 0);
    if (i == 5 || i == 7) memset(t, 0, sizeof t), memcpy(t, (i == 5 ? m : P521).w, 72); /* from n to 2^521 - 1 */
    big wide = big_mod(value(t, 17), m);
    if (i % 2) wide521(z, t); else reduce384(z, t);
    expect(big_equal(value(z, 9), wide), "wide string", i);
  }
  /* The result of the folds reaches 2^384 only for few inputs: 2^384 - 1 + d after the first fold. */
  uint64_t t[13] = {-1, -1, -1, -1, -1, -1, 1}, z[9] = {0};
  big wide = big_mod(value(t, 12), n[0]);
  reduce384(z, t);
  expect(big_equal(value(z, 9), wide), "carry out of the folds", 0);
}

static uint64_t x[9], y[9], w[9];
#define CHAIN(name, step) static void name(void) { for (int i = 0; i < 500; i++) step; }
CHAIN(folds384, mul_add384(x, x, y, w))
CHAIN(folds521, mul_add521(x, x, y, w))
CHAIN(alike384, montgomery384(x, x, y, w))
CHAIN(alike521, montgomery521(x, x, y, w))
CHAIN(code384, in_loops(x, y, w, &o384))
CHAIN(code521, in_loops(x, y, w, &o521))

static void timing(void) {
  below(x, 4, &o384), below(y, 4, &o384), below(w, 4, &o384);
  RACE("order", "P-384", "portable", "a b + c modulo n", {"Montgomery written alike", alike384, 500}, {"two folds", folds384, 500}, {"Montgomery in loops (modulus.c)", code384, 500});
  below(x, 4, &o521), below(y, 4, &o521), below(w, 4, &o521);
  RACE("order", "P-521", "portable", "a b + c modulo n", {"Montgomery written alike", alike521, 500}, {"two folds", folds521, 500}, {"Montgomery in loops (modulus.c)", code521, 500});
}
