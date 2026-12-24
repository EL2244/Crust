/* Vector-assisted multiplication for P-521 on x86-64 (chapter 9), with vectors of 256 and of 128 bits. General registers
 * form small products in Z[u]/(u³ − 2) of operands held times 8, and store their columns; vectors recombine them, add
 * k·p, carry once and write the next operands. With thirds A0, A1, A2 (limbs i, i + 3, i + 6) and t = 2^58, u = t³:
 *   product   six small products of three-way Karatsuba, 54 word products; with equal factors six small squarings, 36
 *   four      U = A2·(A2 + 2·A1), V = A0·(A0 + 2·A1), S = (A0 + A1 + A2)², D = A0² − u·A2², 36 word products
 *   direct    the nine columns of the square, 45 word products
 * In 256 bits a third fills three lanes. In 128 bits the limbs pair as (0,3) (1,4) (2,5) (6,7) (8).
 * At magnitude m limb i is at most m·(2^w + 2^16), w = 58, or 57 for the last. A product takes the magnitudes 1 and 3, a
 * squaring 1, and k is 5 to 12. Results are below 2^w + 2^6, limb 0 below 2^58 + 2^7. */
// needs: avx2 bmi2
// flags: -mavx2 -mbmi2
#include "check.h"
#include <immintrin.h>

#define INLINE static inline __attribute__((always_inline))
#define UNROLL _Pragma("GCC unroll 9")
#define MASK ((1ull << 58) - 1)
typedef uint64_t v4 __attribute__((vector_size(32)));
typedef uint64_t v2 __attribute__((vector_size(16)));
enum { PRODUCT, SIX, FOUR, DIRECT };
enum { NARROW, WIDE };

/* An operand has six factors, the thirds and three sums of them; an open result six parts of three columns. */
typedef union { uint64_t w[24]; v4 wide[6]; v2 narrow[9]; } operand;
typedef union { uint64_t w[48]; v4 wide[12]; v2 narrow[18]; } columns;
INLINE uint64_t *factor(operand *a, int k, int lane, int wide) { return a->w + (wide ? 4 * k + lane : lane < 2 ? 2 * k + lane : 12 + k); }
INLINE void put(columns *r, int k, int lane, u128 c, int wide) {
  int low = wide ? 8 * k + lane : lane < 2 ? 4 * k + lane : 24 + 2 * k;
  r->w[low] = c, r->w[low + (wide ? 4 : lane < 2 ? 2 : 1)] = c >> 64;
}

/* ring adds sign·u^shift·x·y to the columns c, in six word products if the factors are the same. */
INLINE void ring(u128 *c, operand *a, int x, operand *b, int y, int same, int shift, int sign, int wide) {
  UNROLL for (int i = 0; i < 3; i++) UNROLL for (int j = same ? i : 0; j < 3; j++) {
    int e = i + j + shift;
    u128 p = (u128)(*factor(a, x, i, wide) << (e > 2)) * (*factor(b, y, j, wide) << (same && i != j));
    c[e % 3] += sign > 0 ? p : -p;
  }
}

/* products is the part of the general registers. In direct, part k holds the columns k, k + 3 and k + 6. */
INLINE void products(columns *r, operand *a, operand *b, int kind, int wide) {
  UNROLL for (int k = 0; k < 6; k++) {
    u128 c[3] = {0};
    if (k >= (kind == FOUR ? 4 : kind == DIRECT ? 3 : 6)) continue;
    if (kind < FOUR) ring(c, a, k, kind == SIX ? a : b, k, kind == SIX, 0, 1, wide);
    if (kind == FOUR && k < 2) ring(c, a, 2 - 2 * k, a, 3 + k, 0, 0, 1, wide);
    if (kind == FOUR && k == 2) ring(c, a, 5, a, 5, 1, 0, 1, wide);
    if (kind == FOUR && k == 3) ring(c, a, 0, a, 0, 1, 0, 1, wide), ring(c, a, 2, a, 2, 1, !SPOIL(2), -1, wide);
    if (kind == DIRECT) UNROLL for (int i = 0; i < 9; i++) UNROLL for (int j = i; j < 9; j++)
      if ((i + j) % 3 == k)
        c[(i + j) % 9 / 3] += (u128)(*factor(a, i % 3, i / 3, wide) << (i + j > 8)) * (*factor(a, j % 3, j / 3, wide) << (i != j));
    UNROLL for (int i = 0; i < 3; i++) put(r, k, i, c[i], wide);
  }
}

/* TERMS sets e[0] to e[4], the coefficients of t^0 to t^4 in the result, from the parts p. */
#define TERMS(e, p, kind) \
  if (kind < FOUR) e[0] = p[0], e[1] = p[3] - p[0] - p[1], e[2] = p[5] - p[0] - p[2] + p[1], e[3] = p[4] - p[1] - p[2], e[4] = p[2]; \
  else if (kind == FOUR) e[0] = p[3], e[1] = p[1] - p[3], e[2] = p[2] - p[0] - p[1], e[3] = p[0]; \
  else e[0] = p[0], e[1] = p[1], e[2] = p[2];
/* SUMS sets f[3] to f[5] from the thirds f[0] to f[2]. */
#define SUMS(f, kind) \
  if (kind < FOUR) f[3] = f[0] + f[1], f[4] = f[1] + f[2], f[5] = f[0] + f[2]; \
  else if (kind == FOUR) f[3] = f[2] + 2 * f[1], f[4] = f[0] + 2 * f[1], f[5] = f[0] + f[1] + f[2];

/* The limbs of k·p lie ready in memory: [0] for limbs of 58 bits, [1] with the last limb. */
static v4 wide_bias[2];
static v2 narrow_bias[2];
static void set_bias(uint64_t k) {
  wide_bias[0] = (v4){MASK, MASK, MASK, 0} * k, wide_bias[1] = (v4){MASK, MASK, MASK >> 1, 0} * k;
  narrow_bias[0] = (v2){MASK, MASK} * k, narrow_bias[1] = (v2){MASK >> 1, 0} * k;
}

/* A column is 64·c, so c = (low >> 6) + t·high: s[i], the coefficient of t^i, takes the low words of e[i] and the high
 * words of e[i − 1]. Third i is s[i] + u·s[i + 3]. Sums are taken modulo 2^64. */
INLINE void close_wide(operand *z, const columns *r, int kind) {
  v4 low[6], high[6], l[6] = {0}, h[5] = {0}, t[3];
  const v4 shift = {1, 0, 0, 0}, mask = {MASK, MASK, MASK, 0}, last = {MASK, MASK, MASK >> 1, 0}, widths = {58, 58, 57, 63};
  UNROLL for (int i = 0; i < 6; i++) low[i] = r->wide[2 * i] >> 6, high[i] = r->wide[2 * i + 1];
  TERMS(l, low, kind) TERMS(h, high, kind)
#define TURN(x) ((v4)_mm256_permute4x64_epi64((__m256i)(x), 0xd2))
  UNROLL for (int i = 0; i < 3; i++) {
    t[i] = l[i] + wide_bias[i == 2];
    if (i) t[i] += h[i - 1];
    if (kind < FOUR || i < (kind == FOUR ? 2 : 1)) t[i] += TURN(l[i + 3] + h[i + 2]) << shift;
  }
  z->wide[0] = ((t[0] & mask) + TURN(t[2] >> widths)) << 3;
  z->wide[1] = ((t[1] & mask) + (t[0] >> 58)) << 3;
  z->wide[2] = ((t[2] & last) + (t[1] >> 58)) << 3;
  SUMS(z->wide, kind)
}

/* In 128 bits, the lanes 0 and 1 of a part lie in pairs as above, and its last column as one vector (low, high). */
#define LOWS(x, y) ((v2)_mm_unpacklo_epi64((__m128i)(x), (__m128i)(y)))
#define HIGHS(x, y) ((v2)_mm_unpackhi_epi64((__m128i)(x), (__m128i)(y)))
#define ACROSS(x, y) ((v2)_mm_alignr_epi8((__m128i)(y), (__m128i)(x), 8)) /* the high lane of x, the low lane of y */
INLINE void close_narrow(operand *z, const columns *r, int kind) {
  v2 low[6], high[6], end[6], l[6] = {0}, h[5] = {0}, e[5] = {0}, s[6], zero = {0}, mask = {MASK, MASK}, last = {MASK >> 1, 0};
  UNROLL for (int i = 0; i < 6; i++)
    low[i] = r->narrow[2 * i] >> 6, high[i] = r->narrow[2 * i + 1], end[i] = r->narrow[12 + i] >> (v2){6, 0};
  TERMS(l, low, kind) TERMS(h, high, kind) TERMS(e, end, kind)
  UNROLL for (int i = 0; i < 6; i++) s[i] = i ? l[i] + h[i - 1] : l[i];
  v2 e01 = LOWS(e[0], e[1]) + HIGHS(zero, e[0]), e23 = LOWS(e[2], e[3]) + HIGHS(e[1], e[2]); /* lane 2 of s[0] to s[5] */
  v2 e45 = LOWS(e[4], zero) + HIGHS(e[3], e[4]), bias = narrow_bias[0];
  v2 t03 = s[0] + ACROSS(e23 + e23, s[3]) + bias, t14 = s[1] + LOWS(e45 + e45, s[4]) + bias;
  v2 t25 = s[2] + ACROSS(e45 + e45, s[5]) + bias, t67 = e01 + HIGHS(s[3], s[4]) + bias, t8 = e23 + HIGHS(s[5], s[5]) + narrow_bias[1];
  v2 c25 = t25 >> 58, c67 = t67 >> 58, *f = z->narrow;
  f[0] = ((t03 & mask) + LOWS(t8 >> (SPOIL(3) ? 58 : 57), c25)) << 3;
  f[1] = ((t14 & mask) + (t03 >> 58)) << 3, f[2] = ((t25 & mask) + (t14 >> 58)) << 3;
  v2 a67 = ((t67 & mask) + ACROSS(c25, c67)) << 3, a8 = ((t8 & last) + HIGHS(c67, zero)) << 3;
  SUMS(f, kind)
  v2 g[6] = {a67, HIGHS(a67, a67), a8};
  SUMS(g, kind)
  f[6] = a67, f[7] = LOWS(a8, g[3]), f[8] = LOWS(g[4], g[5]);
}

/* Two chains take turns, so that the columns of one are closed after those of the other are formed. */
static operand x[2], y;
static columns open_[2];
#define FORM(name, kind, wide) \
  static __attribute__((noinline)) void open_##name(columns *r, operand *a, operand *b) { products(r, a, b, kind, wide); } \
  static __attribute__((noinline)) void close_##name(operand *z, const columns *r) { (wide ? close_wide : close_narrow)(z, r, kind); } \
  static void name(void) { for (int i = 0; i < 1000; i++) open_##name(open_ + i % 2, x + i % 2, &y), close_##name(x + (i + 1) % 2, open_ + (i + 1) % 2); }
FORM(product256, PRODUCT, WIDE) FORM(six256, SIX, WIDE) FORM(four256, FOUR, WIDE) FORM(direct256, DIRECT, WIDE)
FORM(product128, PRODUCT, NARROW) FORM(six128, SIX, NARROW) FORM(four128, FOUR, NARROW) FORM(direct128, DIRECT, NARROW)

static big value(const uint64_t *a) {
  big r = {{0}};
  for (int i = 0; i < 9; i++) r = big_add(r, big_of(a[i], 58 * i));
  return r;
}
static void set(operand *z, const uint64_t *a, int kind, int wide) {
  for (int lane = 0; lane < 3; lane++) {
    uint64_t f[6] = {8 * a[3 * lane], 8 * a[3 * lane + 1], 8 * a[3 * lane + 2]};
    SUMS(f, kind)
    for (int k = 0; k < 6; k++) *factor(z, k, lane, wide) = f[k];
  }
}
static void element(uint64_t *a, int test, int magnitude) {
  for (int i = 0; i < 9; i++) a[i] = limb(test, 0, magnitude * ((1ll << (58 - (i == 8))) + (1 << 16)));
}

static void test(void) {
#define F(name) {open_##name, close_##name}
  struct { void (*open)(columns *, operand *, operand *), (*close)(operand *, const columns *); } form[2][4] = {
      {F(product128), F(six128), F(four128), F(direct128)}, {F(product256), F(six256), F(four256), F(direct256)}};
  /* operands that make limb 0 negative for k = 3 and limb 8 for k = 4 */
  const uint64_t hard[2][2][9] = {{{0, 1, 0, 0, 0, 1}, {0, 0, 0, 0, 2, MASK, 0, MASK}}, {{1, 0, 0, 0, 0, 1}, {0, 0, 0, 2, 0, MASK, MASK}}};
  big p = P521;
  for (int i = 0; i < 3000; i++) {
    uint64_t a[9], b[9], r[9], k = (i % 2 ? (SPOIL(5) ? 16 : 12) : i % 4 ? 5 + random_word() % 8 : 5);
    element(a, i / 2, 1), element(b, i / 2, 3);
    if (i >= 2998) memcpy(a, hard[i % 2][0], 72), memcpy(b, hard[i % 2][1], 72), k = SPOIL(1) && i % 2 ? 4 : SPOIL(4) && i % 2 == 0 ? 3 : 5;
    set_bias(k);
    big want[2] = {big_mul(value(a), value(b)), big_mul(value(a), value(a))};
    for (int wide = 0; wide < 2; wide++)
      for (int kind = 0; kind < 4; kind++) {
        operand u, v, again;
        columns c;
        set(&u, a, kind, wide), set(&v, b, kind, wide);
        form[wide][kind].open(&c, &u, &v), form[wide][kind].close(&u, &c);
        int right = 1;
        for (int j = 0; j < 9; j++) r[j] = *factor(&u, j % 3, j / 3, wide) / 8, right &= r[j] < (1ull << (58 - (j == 8))) + (64 << !j);
        set(&again, r, kind, wide);
        for (int j = 0; j < (kind == DIRECT ? 9 : 18); j++) right &= *factor(&u, j / 3, j % 3, wide) == *factor(&again, j / 3, j % 3, wide);
        expect(right && congruent(value(r), want[kind > 0], p), "product", i);
      }
  }
}

static void timing(void) {
  uint64_t a[9];
  element(a, 4, 1), set(&y, a, PRODUCT, NARROW);
  for (int i = 12; i < 24; i++) y.w[i] = y.w[i - 12] + 8; /* either layout finds random factors */
  x[0] = x[1] = y, set_bias(5);
  RACE("tower-product", "P-521", "mulx", "products in two chains", {"256 bits", product256, 1000}, {"128 bits", product128, 1000});
  RACE("tower-square", "P-521", "mulx", "squares in two chains", {"six small squarings; 256 bits", six256, 1000},
       {"four small products; 256 bits", four256, 1000}, {"direct; 256 bits", direct256, 1000},
       {"six small squarings; 128 bits", six128, 1000}, {"four small products; 128 bits", four128, 1000}, {"direct; 128 bits", direct128, 1000});
}
