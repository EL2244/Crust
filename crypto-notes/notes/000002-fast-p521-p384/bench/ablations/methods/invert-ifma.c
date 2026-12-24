/* Inversions with AVX-512: the update on 30-bit limbs in the two halves of 512 bits, and with IFMA, whose multiplier is unsigned,
 * with the signs of the matrix in masks or with offset entries; two quotients from one run; pairs of inversions. */
// needs: x86_64 avx512ifma avx512vl bmi2
// flags: -mavx512f -mavx512vl -mavx512dq -mavx512ifma -mbmi2 -fwrapv -Wno-psabi
#include <immintrin.h>
typedef __m512i v8;
#define MORE_NUMBERS \
  struct { v8 x[9], lo[2], hi[2], t[2], sum, next; v4 spare[2]; } halves; \
  struct { v4 x[11], c[2], sum, t, top, old; __mmask8 minus[2]; u64 flip; } masks4; \
  struct { v8 x[11], c[2], sum, t, top, old; __mmask8 minus[2]; u64 flip; } masks8; \
  struct { v4 x[11], c[2], carry, t, top; } offset;
#include "invert.h"
#define SWAP8(x) _mm512_shuffle_epi32(x, 0x4e)
#define LOWER(x) _mm512_castsi512_si256(x)
#define UPPER(x) _mm512_extracti64x4_epi64(x, 1)

/* Two limbs of 30 bits of f, g, d, e in 512 bits: limb j in the lower half, limb h + j in the upper one, 2 h limbs in all. The halves
 * form the sums S[p] and S[h + p] of the form 'lanes' side by side, with arithmetic shifts. The first two results of the upper half
 * join the last two sums of the lower half, whose small signed carry goes to the new limb h: it lies in [-8, 2^30 + 8]. */
#define L s->halves
#define HALF(m) ((BITS(m) / 30 + 2) / 2)
INLINE v8 mul32x8(v8 a, v8 b) { v8 r; __asm__("vpmuldq %2, %1, %0" : "=v"(r) : "v"(a), "v"(b)); return r; }
INLINE void halves_start(numbers *s, int m, const u64 *x, const u64 *e) {
  int h = HALF(m);
  UNROLL for (int j = 0; j < h; j++)
    L.x[j] = (v8){bits(modulus[m], 30 * j, 30), bits(x, 30 * j, 30), 0, bits(e, 30 * j, 30),
                  bits(modulus[m], 30 * (h + j), 30), bits(x, 30 * (h + j), 30), 0, bits(e, 30 * (h + j), 30)};
}
INLINE void halves_prepare(numbers *s, int m, matrix p, int scale) {
  v8 a[2] = {_mm512_broadcast_i64x2((__m128i){p.u, p.r}), _mm512_broadcast_i64x2((__m128i){p.v, p.q})};
  UNROLL for (int k = 0; k < 2; k++) L.lo[k] = a[k] << (60 - scale) & (i64)ones(30), L.hi[k] = a[k] >> (scale - 30);
}
INLINE v8 times_m(v8 t, int m, int j, int lower) { /* t times the limbs j and h + j of M */
  i64 a = lower ? signed_limb30(m, j) : 0, b = signed_limb30(m, HALF(m) + j);
  return a || b ? mul32x8(t, (v8){0, 0, a, a, 0, 0, b, b}) : (v8){0};
}
INLINE void halves_piece(numbers *s, int m, int p, int last) {
  int h = HALF(m);
  i64 mask = ones(30), inverse = reciprocal(lack[m][0]) & mask;
  v8 sum = {0};
  if (p) sum = L.next + (L.sum >> 30);
  if (p < h) {
    v8 x = L.x[p], y = SWAP8(x);
    sum += mul32x8(x, L.lo[0]) + mul32x8(y, L.lo[1]), L.next = mul32x8(x, L.hi[0]) + mul32x8(y, L.hi[1]);
    if (p) sum += times_m(L.t[0], m, p, 1);
  } else sum += _mm512_zextsi256_si512(L.spare[0]);
  if (p > 1) sum += times_m(L.t[1], m, p - 1, 1);
  if (p < 2) {
    v4 t = LOWER(sum) & (v4){0, 0, mask, mask};
    if (inverse != 1) t = _mm256_mul_epu32(t, _mm256_set1_epi64x(inverse)) & mask;
    L.t[p] = _mm512_broadcast_i64x4(t), sum += times_m(L.t[p], m, 0, inverse != 1), L.spare[p] = UPPER(sum) & mask;
  } else L.x[p - 2] = sum & mask;
  if (p == h) { /* the last sums: masked in the lower half, the signed top limb in the upper one */
    sum = (sum >> 30) + _mm512_zextsi256_si512(L.spare[1]);
    L.x[h - 1] = sum & (v8){mask, mask, mask, mask, -1, -1, -1, -1};
    if (!SPOIL(10)) L.x[0] += _mm512_inserti64x4((v8){0}, LOWER(sum) >> 30, 1);
  }
  L.sum = sum;
  PINV(L.sum);
}
INLINE void halves_low(numbers *s, u128 *f, u128 *g) {
  v8 low = L.x[0] | L.x[1] << 30;
  *f = (u128)L.x[2][0] << 60 | low[0], *g = (u128)L.x[2][1] << 60 | low[1];
}
INLINE void halves_result(numbers *s, int m, u64 *w, int which) {
  int h = HALF(m);
  i64 carry = 0;
  UNROLL for (int j = 0; j < 2 * h; j++) carry += L.x[j % h][j / h * 4 + 2], put(w, j < 2 * h - 1 ? carry & (i64)ones(30) : carry, 30 * j, j == 2 * h - 1), carry >>= 30;
}
static const form halves = {halves_start, halves_prepare, halves_piece, halves_low, halves_result, {8, 10}, {5, 5}, 1};
#undef L

/* Limbs of 52 bits in [0, 2^52), the signed top one held 2^51 larger. The matrix of up to 51 steps, scaled to 2^52, is negated, so that its
 * entries are even and lie in [-2^52, 2^52); all four numbers change sign with each update. An entry U is multiplied as U mod 2^52,
 * and for U < 0 the other factor is subtracted one limb higher under a mask. The multiple of M is t C - t 2^bits; for C = 1 the low
 * limb is dropped and comes back by one limb product with 2. In 512 bits the lanes are f, g, d, e, 0, 0, d', e': two quotients. */
#define MASKS(name, vec, lanes, P, swap) \
  INLINE vec name##_de(i64 k) { return __builtin_shufflevector((v8){0, 0, k, k, 0, 0, k, k}, (v8){0}, lanes); } \
  INLINE void name##_start(numbers *s, int m, const u64 *x, const u64 *e) { \
    int n = BITS(m) / 52 + 1; \
    UNROLL for (int j = 0; j < n; j++) { \
      v8 all = {bits(modulus[m], 52 * j, 52), bits(x, 52 * j, 52), 0, bits(e, 52 * j, 52), 0, 0, 0, bits(e + 10, 52 * j, 52)}; \
      s->name.x[j] = __builtin_shufflevector(all, all, lanes) + (j == n - 1 ? (i64)1 << 51 : 0); \
    } \
    s->name.flip = 0; \
  } \
  INLINE void name##_prepare(numbers *s, int m, matrix p, int scale) { \
    vec a = -P##_broadcast_i64x2((__m128i){p.u, p.r}), b = -P##_broadcast_i64x2((__m128i){p.v, p.q}); \
    s->name.c[0] = a, s->name.c[1] = b, s->name.minus[0] = P##_movepi64_mask(a), s->name.minus[1] = P##_movepi64_mask(b); \
    s->name.top = ((i64)1 << 51) - ((a + b) >> 1), s->name.flip = ~s->name.flip; \
  } \
  INLINE void name##_piece(numbers *s, int m, int j, int last) { \
    int n = BITS(m) / 52 + 1; \
    vec sum = {0}, zero = {0}, *c = s->name.c, x = s->name.old, power = name##_de((i64)1 << BITS(m) % 52); \
    if (j) { \
      sum = P##_madd52hi_epu64(P##_madd52hi_epu64(zero, c[0], x), c[1], swap(x)); \
      sum = P##_mask_sub_epi64(sum, s->name.minus[0], sum, x); \
      sum = P##_mask_sub_epi64(sum, s->name.minus[!SPOIL(11)], sum, swap(x)); \
      if (m != p521 && bits(lack[m], 52 * j - 52, 52)) sum = P##_madd52hi_epu64(sum, s->name.t, name##_de(bits(lack[m], 52 * j - 52, 52))); \
    } \
    if (j < n) x = s->name.old = s->name.x[j], sum = P##_madd52lo_epu64(P##_madd52lo_epu64(sum, c[0], x), c[1], swap(x)); \
    if (!j) s->name.t = sum; \
    if (!j && m != p521) s->name.t = P##_madd52lo_epu64(zero, sum, name##_de(-reciprocal(lack[m][0]) & ones(52))); \
    if (m != p521 && bits(lack[m], 52 * j, 52)) sum = P##_madd52lo_epu64(sum, s->name.t, name##_de(bits(lack[m], 52 * j, 52))); \
    if (m == p521 && j == n - 1) sum = P##_madd52lo_epu64(sum, s->name.t, power); \
    if (m == p521 && j == n) sum = P##_madd52hi_epu64(sum, s->name.t, power); \
    if (m != p521 && j == n - 1) sum -= P##_madd52lo_epu64(zero, s->name.t, power); \
    if (m != p521 && j == n) sum -= P##_madd52hi_epu64(zero, s->name.t, power); \
    if (j) sum += s->name.sum >> 52; \
    if (j == n) sum += s->name.top; \
    if (j) s->name.x[j - 1] = sum & (j < n ? (i64)ones(52) : -1); \
    s->name.sum = sum; \
    PINV(s->name.sum); \
  } \
  INLINE void name##_low(numbers *s, u128 *f, u128 *g) { \
    u128 flip = (i128)(i64)s->name.flip; \
    *f = (((u128)s->name.x[1][0] << 52 | s->name.x[0][0]) ^ flip) - flip, *g = (((u128)s->name.x[1][1] << 52 | s->name.x[0][1]) ^ flip) - flip; \
  } \
  INLINE void name##_result(numbers *s, int m, u64 *w, int which) { \
    int n = BITS(m) / 52 + 1; \
    UNROLL for (int j = 0; j < n; j++) put(w, s->name.x[j][2 + 4 * which] - (j == n - 1 ? (i64)1 << 51 : 0), 52 * j, j == n - 1); \
    u128 c = s->name.flip & 1; \
    UNROLL for (int i = 0; i < 10; i++, c >>= 64) w[i] = c += w[i] ^ s->name.flip; \
  } \
  static const form name = {name##_start, name##_prepare, name##_piece, name##_low, name##_result, {9, 12}, {4, 5}, sizeof(vec) / 32};
#define FOUR 0, 1, 2, 3
#define EIGHT 0, 1, 2, 3, 4, 5, 6, 7
MASKS(masks4, v4, FOUR, _mm256, SWAP)
MASKS(masks8, v8, EIGHT, _mm512, SWAP8)

/* Limbs of W = 51 or 50 bits for batches of up to W steps, in [0, 2^W), the signed top one held 2^W larger. An entry c in (-2^W, 2^W] is held
 * as 2^W - c, which needs no mask: the new number is a + b - ((2^W - c0) a + (2^W - c1) b + t C - t 2^bits)/2^W. */
#define L s->offset
#define LO _mm256_madd52lo_epu64
#define HI _mm256_madd52hi_epu64
INLINE void offset_start(numbers *s, int m, const u64 *x, const u64 *e, int W) {
  int n = BITS(m) / W + 1;
  UNROLL for (int j = 0; j < n; j++)
    L.x[j] = (v4){bits(modulus[m], W * j, W), bits(x, W * j, W), 0, bits(e, W * j, W)} + (j == n - 1 ? (i64)1 << W : 0);
}
INLINE void offset_prepare(numbers *s, int m, matrix p, int scale, int W) {
  v4 a = TWICE(p.u, p.r) >> (scale - W), b = TWICE(p.v, p.q) >> (scale - W);
  L.c[0] = ((i64)1 << W) - a, L.c[1] = ((i64)1 << W) - b, L.top = ((i64)1 << W) - a - (SPOIL(12) ? a : b);
}
INLINE void offset_piece(numbers *s, int m, int j, int last, int W) { /* column j of the products gives limb j - 1 */
  int n = BITS(m) / W + 1, r = BITS(m) % W;
  v4 sum = {0}, zero = {0}, x;
  if (j) {
    x = L.x[j - 1], sum = HI(HI(sum, L.c[0], x), L.c[1], SWAP(x));
    if (bits(lack[m], W * j - W, W) > 1) sum = HI(sum, L.t, masks4_de(bits(lack[m], W * j - W, W)));
    sum <<= 52 - W;
  }
  if (j < n) sum = LO(LO(sum, L.c[0], L.x[j]), L.c[1], SWAP(L.x[j]));
  if (!j) L.t = LO(zero, sum, masks4_de(-reciprocal(lack[m][0]) & ones(52))) & (i64)ones(W);
  if (bits(lack[m], W * j, W)) sum = LO(sum, L.t, masks4_de(bits(lack[m], W * j, W)));
  if (j == n - 1) sum -= L.t << r & (i64)ones(W);
  if (j == n) sum -= (L.t >> (W - r)) + L.top;
  sum = -sum;
  if (j) sum += x + SWAP(x) + L.carry, L.x[j - 1] = sum & (j < n ? (i64)ones(W) : -1);
  L.carry = sum >> W;
  PINV(L.carry);
}
INLINE void offset_low(numbers *s, u128 *f, u128 *g, int W) { *f = (u128)L.x[1][0] << W | L.x[0][0], *g = (u128)L.x[1][1] << W | L.x[0][1]; }
INLINE void offset_result(numbers *s, int m, u64 *w, int W) {
  int n = BITS(m) / W + 1;
  UNROLL for (int j = 0; j < n; j++) put(w, L.x[j][2] - (j == n - 1 ? (i64)1 << W : 0), W * j, j == n - 1);
}
#define OFFSET(W) \
  INLINE void start##W(numbers *s, int m, const u64 *x, const u64 *e) { offset_start(s, m, x, e, W); } \
  INLINE void prepare##W(numbers *s, int m, matrix p, int scale) { offset_prepare(s, m, p, scale, W); } \
  INLINE void piece##W(numbers *s, int m, int j, int last) { offset_piece(s, m, j, last, W); } \
  INLINE void low##W(numbers *s, u128 *f, u128 *g) { offset_low(s, f, g, W); } \
  INLINE void result##W(numbers *s, int m, u64 *w, int which) { offset_result(s, m, w, W); } \
  static const form offset##W = {start##W, prepare##W, piece##W, low##W, result##W, {9, 12}, {4, 5}, 1};
OFFSET(51) OFFSET(50)

/* name, engine, form, cut, and the steps of the two inner batches on P-384 and on P-521 */
#define ALL(X) X(in_lanes, one_chain, lanes, 26, 26, 26, 25, 25) X(in_halves, one_chain, halves, 26, 26, 26, 25, 25) \
  X(in_words, one_chain, words, 26, 26, 26, 25, 25) X(in_masks, one_chain, masks4, 26, 25, 25, 25, 25) \
  X(in_offset, one_chain, offset51, 26, 25, 25, 25, 25) X(two_quotients, one_chain, masks8, 26, 25, 25, 25, 25) \
  X(chains_offset, two_chains, offset51, 26, 25, 25, 25, 25) X(wide_offset, wide_lanes, offset50, 25, 25, 25, 25, 25)
#define MAKE(name, ...) ROUTINE(name, __VA_ARGS__) TIMED(name)
ALL(MAKE)
#define FORMS(X) X(halves, 60, 1) X(masks4, 52, 2) X(masks8, 52, 2) X(offset51, 52, 2) X(offset50, 50, 1)
FORMS(UPDATES)

static void test(void) {
  FORMS(TEST_FORM)
#define TEST(name, E, F, ...) test_routine(#name, name, E.ways, E.three, F.quotients);
  ALL(TEST)
}
static void timing(void) {
  for (timed = p384; timed <= p521; timed += 2) {
    const char *curve = timed ? "P-521" : "P-384";
    RACE("update-width", curve, "AVX-512", "inversion", {"30-bit limbs; 256 bits", time_in_lanes, 10}, {"30-bit limbs; halves of 512 bits", time_in_halves, 10},
         {"words; signs kept aside", time_in_words, 10});
    RACE("update-signs", curve, "IFMA", "inversion", {"52-bit limbs; masks", time_in_masks, 10}, {"51-bit limbs; offset entries", time_in_offset, 10},
         {"30-bit limbs", time_in_lanes, 10});
    RACE("quotients", curve, "IFMA", "call", {"one quotient; 256 bits", time_in_masks, 10}, {"two quotients; 512 bits", time_two_quotients, 10});
    RACE("pair-ifma", curve, "IFMA", "call", {"one inversion", time_in_offset, 10}, {"modulo p; then modulo n", both_in_offset, 10},
         {"a pair; two chains", time_chains_offset, 10}, {"a pair; 32-bit lanes; 256 bits", time_wide_offset, 10});
  }
}
