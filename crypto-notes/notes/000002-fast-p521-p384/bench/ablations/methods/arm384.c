/* Multiplication modulo the prime of P-384 on 64-bit Arm, in sixteen limbs of 24 bits, one element across the lanes of NEON (chapter 10).
 *
 * words    six words below p, 36 word products and two folds in general registers: the baseline
 * limbs24  sixteen signed limbs of 24 bits, four in a NEON register, |a[i]| <= 2^26 for i < 8 and 2^25 + 2^22 above. One
 *          level of Karatsuba; the general registers multiply the upper halves. Results are in the same ranges.
 * For scale, MUL of the shared assembly, which makes three or four products at a time (neon and sve on eight limbs of 48
 * bits): a lone product leaves the other places idle. The compiled forms are called one after another. */
// needs: aarch64
// flags: -fno-stack-protector -I../../../code/small/c -I../../../code/small/asm ../../../code/small/asm/machine_aarch64.S
#include "check.h"
#include "fastp.h"
#include "machine.h"
#include <arm_neon.h>
#include <sys/auxv.h>
#define INLINE static inline __attribute__((always_inline))
#define CALLED static __attribute__((noinline))

/* ---- words. ADD(n, r, x) and SUB are chains of n carries, which compilers do not make reliably. */
typedef struct { uint64_t w[6]; } words;
#define LINK(op, i) op " %[r" #i "], %[r" #i "], %x[x" #i "]\n\t"
#define L3(a, b) LINK(a, 0) LINK(b, 1) LINK(b, 2)
#define L5(a, b) L3(a, b) LINK(b, 3) LINK(b, 4)
#define L6(a, b) L5(a, b) LINK(b, 5)
#define L7(a, b) L6(a, b) LINK(b, 6)
#define O3(n, c, v) [n##0] c((v)[0]), [n##1] c((v)[1]), [n##2] c((v)[2])
#define O5(n, c, v) O3(n, c, v), [n##3] c((v)[3]), [n##4] c((v)[4])
#define O6(n, c, v) O5(n, c, v), [n##5] c((v)[5])
#define O7(n, c, v) O6(n, c, v), [n##6] c((v)[6])
#define ADD(n, to, ...) __asm__(L##n("adds", "adcs") : O##n(r, "+&r", to) : O##n(x, "rZ", ((uint64_t[]){__VA_ARGS__})) : "cc")
#define SUB(n, to, ...) __asm__(L##n("subs", "sbcs") : O##n(r, "+&r", to) : O##n(x, "rZ", ((uint64_t[]){__VA_ARGS__})) : "cc")

/* fold is that of code/small/c/p384.c: t[0..5] += h·(2^384 - p) + bias·2^192 for h = (t[6], t[7], t[8], h3). */
INLINE uint64_t fold(uint64_t *t, uint64_t h3, uint64_t bias) {
  uint64_t h0 = t[6], h1 = t[7], h2 = t[8], a[6] = {t[0], t[1], t[2], t[3], t[4], h3};
  uint64_t e0 = h0 << 32, e1 = h1 << 32 | h0 >> 32, e2 = h2 << 32 | h1 >> 32, e3 = h3 << 32 | h2 >> 32;
  ADD(6, a, h0, h1, h2, h1, h2, 0);
  uint64_t f[5] = {a[0], e0, e1, e2, e3}, u[6] = {a[1], a[2], a[3], a[4], t[5], 0};
  SUB(5, f, e0, e1, e2, e3, 0);
  ADD(3, f + 2, h0, h3 + bias, 0);
  ADD(6, u, f[1], f[2], f[3], f[4], a[5], 0);
  t[0] = f[0];
  UNROLL for (int i = 0; i < 5; i++) t[1 + i] = u[i];
  return u[5];
}
CALLED void mul_words(words *z, const words *x, const words *y) {
  uint64_t t[12] = {0}, lo[6], hi[6];
  UNROLL for (int i = 0; i < 6; i++) {
    UNROLL for (int j = 0; j < 6; j++) lo[j] = x->w[j] * y->w[i], hi[j] = (u128)x->w[j] * y->w[i] >> 64;
    t[i + 6] = hi[5];
    if (i) ADD(7, t + i, lo[0], lo[1], lo[2], lo[3], lo[4], lo[5], 0);
    else UNROLL for (int j = 0; j < 6; j++) t[j] = lo[j];
    ADD(6, t + i + 1, hi[0], hi[1], hi[2], hi[3], hi[4], 0);
  }
  uint64_t c = fold(t + 3, 0, 1), m = fold(t, c, 0) - !SPOIL(1);
  ADD(6, t, m >> 32, m << 32, m << 1, m, m, m);
  UNROLL for (int i = 0; i < 6; i++) z->w[i] = t[i];
}

/* ---- limbs24. With x = 2^24, x^16 = 1 + x^4 + 2^8·x·(x^4 - 1). A vector of columns holds two neighbours. */
typedef union { int32_t w[16]; int32x4_t v[4]; } limbs24;

INLINE int64x2_t mla(int64x2_t c, int sign, int32x4_t x, int half, int32x4_t y, int lane) {
#define LANE(n) case n: return sign > 0 ? half ? vmlal_high_laneq_s32(c, x, y, n) : vmlal_laneq_s32(c, vget_low_s32(x), y, n) \
                                        : half ? vmlsl_high_laneq_s32(c, x, y, n) : vmlsl_laneq_s32(c, vget_low_s32(x), y, n);
  switch (lane) { LANE(0) LANE(1) LANE(2) default: LANE(3) }
}
/* column is column k of eight limbs by eight, in general registers. */
INLINE int64_t column(const int32_t *a, const int32_t *b, int k) {
  int64_t sum = 0;
  UNROLL for (int i = 0; i < 8; i++) if (k - i >= 0 && k - i < 8) sum += (int64_t)a[i] * b[k - i];
  return sum;
}
/* block adds the product of eight limbs by eight to low (columns 0 to 7) and, with a sign, to high. Beside each vector it
 * makes one column of x·y in general registers, the even or the odd ones; the empty statement keeps the two together. */
INLINE void block(int64x2_t *low, int64x2_t *high, int sign, const int32x4_t *a, const int32x4_t *b, int64_t *top, const int32_t *x, const int32_t *y, int odd) {
  int32x4_t zero = vdupq_n_s32(0), xa[3] = {vextq_s32(zero, a[0], 3), vextq_s32(a[0], a[1], 3), vextq_s32(a[1], zero, 3)};
  UNROLL for (int m = 7; m >= 0; m--) {
    int64x2_t *c = m < 4 ? low + m : high + m - 4;
    int64_t sum = column(x, y, 2 * m + odd);
    UNROLL for (int j = 0; j < 8; j++) {
      int i = m - j / 2; /* the limbs 2m - j and 2m - j + 1 are pair i of a, or of x·a */
      if (i >= 0 && i < 4 + j % 2) *c = mla(*c, m < 4 ? 1 : sign, (j % 2 ? xa : a)[i / 2], i % 2, b[j / 4], j % 4);
    }
    __asm__ volatile("" : "+w"(*c), "+r"(sum));
    top[2 * m + odd] = sum;
  }
}
/* With y = x^8, (A0 + y·A1)(B0 + y·B1) = (1 - y)(L - y·T) + y·M for L = A0·B0, T = A1·B1, M = (A0 + A1)(B0 + B1). The columns
 * are c = L0, L1 - L0 - T0 + M0; n = L1 + T1 - T0 - M1, negated; h = T1. A finished column is below 2^56. */
CALLED void mul_limbs24(limbs24 *z, const limbs24 *x, const limbs24 *y) {
  union { int64_t w[16]; int64x2_t v[8]; } top;
  int64x2_t zero = vdupq_n_s64(0), c[8] = {0}, n[4] = {0}, s[5], t[8], *h = top.v + 4;
  int32x4_t a[2] = {x->v[0] + x->v[2], x->v[1] + x->v[3]}, b[2] = {y->v[0] + y->v[2], y->v[1] + y->v[3]};
  block(c, n, 1, x->v, y->v, top.w, x->w + 8, y->w + 8, 0);
  UNROLL for (int m = 0; m < 4; m++) c[4 + m] = n[m] - c[m];
  block(c + 4, n, -1, a, b, top.w, x->w + 8, y->w + 8, 1);
  __asm__("" : "+m"(top)); /* the columns go through memory */
  UNROLL for (int m = 0; m < 4; m++) c[4 + m] -= top.v[m], n[m] += h[m] - top.v[m];
  /* The columns from 24 on: with s = 2^8·x·h, h - s goes to column 8 on and h + s to column 12 on. */
  UNROLL for (int m = 0; m < 4; m++) {
    s[m] = vshlq_n_s64(vextq_s64(m ? h[m - 1] : zero, h[m], 1), 8);
    c[4 + m] += h[m] - s[m];
    if (m < 2) c[6 + m] += h[m] + s[m];
    else n[m - 2] -= SPOIL(2) ? h[m] : h[m] + s[m];
  }
  /* The columns 16 to 23: column k gets -n[k] - n[k - 4] + 2^8·(n[k - 1] - n[k - 5]). The factor would overflow, so the
   * column is shifted down: the sum is 2^8·t[k] and the low byte of c[k], with |t| < 2^61. */
  UNROLL for (int m = 0; m < 5; m++) s[m] = vextq_s64(m ? n[m - 1] : zero, m < 4 ? n[m] : zero, 1);
  UNROLL for (int m = 0; m < 4; m++) c[m] -= n[m], c[2 + m] -= n[m];
  UNROLL for (int m = 0; m < 8; m++) t[m] = vsraq_n_s64((m < 5 ? s[m] : zero) - (m >= 2 && m < 7 ? s[m - 2] : zero), c[m], 8);
  /* Lookups of bytes cut each sum into low and mid of 24 bits; the signed rest, high, goes two limbs up. */
  static const uint8_t cut[3][16] = {{2, 3, 4, 255, 10, 11, 12, 255, 18, 19, 20, 255, 26, 27, 28, 255},
      {255, 0, 1, 255, 255, 8, 9, 255, 255, 16, 17, 255, 255, 24, 25, 255}, {0, 255, 255, 255, 8, 255, 255, 255, 16, 255, 255, 255, 24, 255, 255, 255}};
  int32x4_t low[4], mid[4], high[5], none = vdupq_n_s32(0);
  UNROLL for (int i = 0; i < 5; i++)
    high[i] = vshrq_n_s32(vuzp2q_s32((int32x4_t)(i ? t[2 * i - 1] : zero), (int32x4_t)(i < 4 ? t[2 * i] : zero)), 8);
  UNROLL for (int i = 0; i < 4; i++) {
    uint8x16x2_t of_t = {{(uint8x16_t)t[2 * i], (uint8x16_t)t[2 * i + 1]}}, of_c = {{(uint8x16_t)c[2 * i], (uint8x16_t)c[2 * i + 1]}};
    mid[i] = (int32x4_t)vqtbl2q_u8(of_t, vld1q_u8(cut[0]));
    low[i] = (int32x4_t)(vqtbl2q_u8(of_t, vld1q_u8(cut[1])) | vqtbl2q_u8(of_c, vld1q_u8(cut[2])));
    low[i] += vextq_s32(i ? mid[i - 1] : none, mid[i], 3) + high[i];
  }
  /* The limbs 16 and 17, e, are folded as the columns were, with 2^8·e cut at 24 bits. */
  int32x4_t e = vextq_s32(mid[3], none, 3) + high[4], rest = SPOIL(3) ? none : vshrq_n_s32(e, 16);
  int32x4_t xe = vextq_s32(none, (int32x4_t)vshrq_n_u32((uint32x4_t)vshlq_n_s32(e, 16), 8), 3) + vextq_s32(none, rest, 2);
  z->v[0] = low[0] + e - xe, z->v[1] = low[1] + e + xe, z->v[2] = low[2], z->v[3] = low[3];
}

/* ---- the code: the multiplications of the shared assembly, run through its interpreter, for scale. */
enum { APART = 6, TURNS = 100 }; /* independent products in a turn, turns in a sample */
struct backend { machine *run; int unit; uint64_t memory[MEMORY] __attribute__((aligned(64))), chain[8], apart[8]; };

static uint64_t op(int code, int n, int d, int a, int b) { return code | (uint64_t)n << 8 | (uint64_t)d << 16 | (uint64_t)a << 32 | (uint64_t)b << 48; }
static int has_sve2(void) { return getauxval(AT_HWCAP2) >> 1 & 1; }

/* prepare tests a product modulo p, fills the elements and writes the two timed programs. */
static void prepare(struct backend *c, machine *run, int unit, big p, int pairs) {
  int at = FIELD_AT + 8 * unit;
  c->run = run, c->unit = unit, c->memory[MODE] = pairs ? FASTP_PAIRS : 0;
  for (int i = 0; i < 9; i++) c->memory[i] = big_bits(p, 64 * i, 64);
  big held[2 * APART];
  for (int k = 0; k < 2 * APART; k += 2) {
    big x[2] = {{{0}}}, z = {{0}};
    for (int j = 0; j < 2; j++) {
      for (int i = 0; i < 9; i++) x[j] = big_add(x[j], big_of(random_word(), 64 * i));
      x[j] = big_mod(x[j], p);
      for (int i = 0; i < 9; i++) c->memory[SLOT * (T0 + j) + i] = big_bits(x[j], 64 * i, 64);
    }
    int a = at + unit * k, b = a + unit, d = at + unit * 2 * APART;
    uint64_t text[] = {op(SET, 1, a, SLOT * T0, 0), op(SET, 1, b, SLOT * T1, 0), op(MUL, 1, d, a, b), op(GET, 1, SLOT * T2, d, 0), END};
    run(text, c->memory, 0, 0, 0, 0);
    for (int i = 0; i < 9; i++) z = big_add(z, big_of(c->memory[SLOT * T2 + i], 64 * i));
    expect(congruent(z, big_mul(x[0], x[1]), p), "the code", k);
    held[k] = x[0], held[k + 1] = x[1];
  }
  run((uint64_t[]){op(MUL, APART - SPOIL(4), at, at, at + unit * APART), END}, c->memory, 0, 0, 0, 0);
  for (int k = 0; k < APART; k++) {
    big z = {{0}};
    run((uint64_t[]){op(GET, 1, SLOT * T2, at + unit * k, 0), END}, c->memory, 0, 0, 0, 0);
    for (int i = 0; i < 9; i++) z = big_add(z, big_of(c->memory[SLOT * T2 + i], 64 * i));
    expect(congruent(z, big_mul(held[k], held[APART + k]), p), "the code, side by side", k);
  }
  for (int n = 1; n <= APART; n += APART - 1) {
    uint64_t text[] = {op(REPEAT, TURNS, 0, 0, 0), op(MUL, n, at, at, at + unit * APART), op(NEXT, 0, 0, 0, 0), END};
    memcpy(n == 1 ? c->chain : c->apart, text, sizeof text);
  }
}
#define CODE(name) static struct backend name; \
  static void name##_chain(void) { name.run(name.chain, name.memory, 0, 0, 0, 0); } \
  static void name##_apart(void) { name.run(name.apart, name.memory, 0, 0, 0, 0); }

/* TIMED defines the same two loops for a compiled product f(z, a, b) on elements of a type, which test fills. */
#define TIMED(f, type) static type f##_x[2 * APART]; \
  static void f##_chain(void) { for (int i = 0; i < TURNS; i++) f(f##_x, f##_x, f##_x + APART); } \
  static void f##_apart(void) { for (int i = 0; i < TURNS; i++) for (int k = 0; k < APART; k++) f(f##_x + k, f##_x + k, f##_x + APART + k); }
TIMED(mul_words, words) TIMED(mul_limbs24, limbs24)
machine fastp_run_words384, fastp_run_neon384, fastp_run_sve384;
CODE(code_words) CODE(code_neon) CODE(code_sve)

static void test(void) {
  big p = P384;
  for (int k = 0; k < 3000; k++) {
    words w[3];
    limbs24 s[3];
    big x[2][3] = {{{{0}}}};
    for (int j = 0; j < 2; j++) {
      for (int i = 0; i < 6; i++) x[0][j] = big_add(x[0][j], big_of((uint64_t)limb(k, INT64_MIN, INT64_MAX) ^ 1ull << 63, 64 * i));
      if (k % 2) x[0][j] = big_sub(p, big_add(x[0][j], big_of(1, 0))); /* also near p, and products that reduce to little */
      x[0][j] = big_mod(x[0][j], p);
      for (int i = 0; i < 6; i++) w[j].w[i] = big_bits(x[0][j], 64 * i, 64);
      for (int i = 0; i < 16; i++) { int most = i < 8 ? 1 << 26 : (1 << 25) + (1 << 22); s[j].w[i] = limb(k < 4 ? k >> j & 1 : k, -most, most); }
    }
    mul_words(w + 2, w, w + 1), mul_limbs24(s + 2, s, s + 1);
    for (int i = 0; i < 6; i++) x[0][2] = big_add(x[0][2], big_of(w[2].w[i], 64 * i));
    for (int j = 0; j < 3; j++)
      for (int i = 0; i < 16; i++) x[1][j] = big_add(x[1][j], big_of(s[j].w[i], 24 * i));
    expect(big_equal(x[0][2], big_mod(big_mul(x[0][0], x[0][1]), p)), "words", k);
    expect(congruent(x[1][2], big_mul(x[1][0], x[1][1]), p), "limbs24", k);
    for (int i = 0; i < 16; i++) expect(abs(s[2].w[i]) <= (i < 8 ? 1 << 26 : (1 << 25) + (1 << 22)), "range of limbs24", k);
    mul_words_x[k % (2 * APART)] = w[2], mul_limbs24_x[k % (2 * APART)] = s[2];
  }
  prepare(&code_words, fastp_run_words384, 6, p, 1), prepare(&code_neon, fastp_run_neon384, 8, p, 0);
  if (has_sve2()) prepare(&code_sve, fastp_run_sve384, 8, p, 0);
}

static void timing(void) {
#define FORMS(way, n) (struct form[]){{"six words", mul_words_##way, n}, \
    {"sixteen limbs of 24 bits", mul_limbs24_##way, n}, {"the code: words", code_words_##way, n}, {"the code: neon", code_neon_##way, n}, \
    {"the code: sve", code_sve_##way, n}}, 4 + has_sve2()
  race("arm-limbs", "P-384", "A64", "dependent product", FORMS(chain, TURNS));
  race("arm-limbs", "P-384", "A64", "product, six apart", FORMS(apart, TURNS * APART));
}
