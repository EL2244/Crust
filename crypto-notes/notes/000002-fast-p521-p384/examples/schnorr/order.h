/* Arithmetic modulo the group order n = 2^bits − δ, where δ has half the length of n (chapter 9). A fold replaces
 * low + 2^bits·high by low + δ·high. Two folds bring a product plus a scalar below 2n, and a hash value of 32 bytes more
 * than n too (proofs/NistP/Field/ReduceN.lean). Numbers are words, lowest first. No branch or address depends on them. */
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 order_wide;
enum { ORDER_WORDS = 18 }; /* of a product */
#define ORDER_INLINE static inline __attribute__((always_inline)) /* so that the lengths become constants */
#define ORDER_UNROLL _Pragma("GCC unroll 18")
/* words: of n, of δ, and of a product after one fold */
typedef struct { int bits, words, small, middle; uint64_t delta[5]; } order;
static const order order521 = {521, 9, 5, 13,
    {0x449048e16ec79bf7, 0xc44a36477663b851, 0x8033feb708f65a2f, 0xae79787c40d06994, 5}};

/* order_load reads n big-endian bytes into ORDER_WORDS words. */
ORDER_INLINE void order_load(uint64_t *x, const uint8_t *bytes, int n) {
  ORDER_UNROLL for (int i = 0; i < ORDER_WORDS; i++) {
    x[i] = 0;
    ORDER_UNROLL for (int j = 8 * i; j < 8 * i + 8; j++)
      if (j < n) x[i] |= (uint64_t)bytes[n - 1 - j] << 8 * (j % 8);
  }
}

/* order_add_product adds x·y to z, of m, n and total ≥ m + n words. The sum has to fit. */
ORDER_INLINE void order_add_product(uint64_t *z, int total, const uint64_t *x, int m, const uint64_t *y, int n) {
  uint64_t product[ORDER_WORDS] = {0};
  ORDER_UNROLL for (int i = 0; i < m; i++) {
    order_wide t = 0;
    ORDER_UNROLL for (int j = 0; j < n; j++, t >>= 64) product[i + j] = (uint64_t)(t += (order_wide)x[i] * y[j] + product[i + j]);
    product[i + n] = (uint64_t)t;
  }
  order_wide t = 0;
  ORDER_UNROLL for (int i = 0; i < total; i++, t >>= 64) z[i] = (uint64_t)(t += (order_wide)z[i] + product[i]);
}

/* order_fold folds a number of n words. */
ORDER_INLINE void order_fold(const order *o, uint64_t *x, int n) {
  uint64_t high[ORDER_WORDS];
  int at = o->bits / 64, shift = o->bits % 64;
  ORDER_UNROLL for (int i = at; i < n; i++) high[i - at] = x[i] >> shift | (i + 1 < n ? x[i + 1] << 1 << (63 - shift) : 0);
  x[at] &= ((uint64_t)1 << shift) - 1;
  ORDER_UNROLL for (int i = at + 1; i < n; i++) x[i] = 0;
  order_add_product(x, n, high, n - at, o->delta, o->small);
}

/* order_finish writes x mod n in big-endian bytes, for x below 2^1045. It uses up x. */
ORDER_INLINE void order_finish(const order *o, uint8_t *bytes, uint64_t *x) {
  static const uint64_t one = 1;
  uint64_t less[ORDER_WORDS];
  int at = o->bits / 64, shift = o->bits % 64, size = (o->bits + 7) / 8;
  order_fold(o, x, 2 * o->words);
  order_fold(o, x, o->middle);
  memcpy(less, x, sizeof less); /* x + δ reaches 2^bits if and only if x ≥ n, and is then x − n + 2^bits */
  order_add_product(less, at + 1, &one, 1, o->delta, o->small);
  uint64_t take = -(less[at] >> shift);
  __asm__("" : "+r"(take)); /* keeps the compiler from branching on the mask */
  less[at] &= ((uint64_t)1 << shift) - 1;
  ORDER_UNROLL for (int i = 0; i < o->words; i++) {
    uint64_t word = (less[i] & take) | (x[i] & ~take);
    ORDER_UNROLL for (int j = 8 * i; j < 8 * i + 8; j++)
      if (j < size) bytes[size - 1 - j] = (uint8_t)(word >> 8 * (j % 8));
  }
}

ORDER_INLINE void order_reduce_by(const order *o, uint8_t *k, const uint8_t *wide, int n) {
  uint64_t x[ORDER_WORDS];
  order_load(x, wide, n);
  order_finish(o, k, x);
}

ORDER_INLINE void order_multiply_add_by(const order *o, uint8_t *s, const uint8_t *r, const uint8_t *c, const uint8_t *a) {
  uint64_t x[ORDER_WORDS], y[ORDER_WORDS], z[ORDER_WORDS];
  int size = (o->bits + 7) / 8;
  order_load(x, c, size), order_load(y, a, size), order_load(z, r, size);
  order_add_product(z, 2 * o->words, x, o->words, y, o->words);
  order_finish(o, s, z);
}

/* order_reduce sets k to a number of 98 bytes modulo n. */
static void order_reduce(uint8_t *k, const uint8_t *wide) { order_reduce_by(&order521, k, wide, 98); }

/* order_multiply_add sets s = r + c·a mod n with one reduction, for r, c and a below n. */
static void order_multiply_add(uint8_t *s, const uint8_t *r, const uint8_t *c, const uint8_t *a) {
  order_multiply_add_by(&order521, s, r, c, a);
}
