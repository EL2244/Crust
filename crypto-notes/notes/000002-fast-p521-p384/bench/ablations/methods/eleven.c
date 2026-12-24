// needs: x86_64 avx512ifma avx512vl avx512bw avx512vbmi
// flags: -mavx512f -mavx512vl -mavx512bw -mavx512ifma -mavx512vbmi
/* P-521 with IFMA, four elements in 256 bits, on eleven limbs in ring order: limb f stands at bit 379 f modulo 521, has
 * weight t^f with t^11 = 2, and 47 or 48 bits. A unit is 2^w + 2^13 - 1 for a limb of w bits.
 *
 * Schoolbook products, for factors of up to 15 units (a) and 7 units (b), with results below 2^w + 2^12:
 *   rows      with b stored as the pair [2b, b], row f multiplies limb f of a by the eleven entries from 11 - f on.
 *             All rows are the same code, and the product is a loop.
 *   bytes     the shifts of merge and carry by vpmultishiftqb, which on Intel's cores has another port than the multiply-adds.
 *   negated   and-not in place of the mask complements all 521 bits, which gives minus the product, in limbs above -2^12
 *             that need a bias before they are multiplied.
 * Changes of limbs by multiply-adds, times any power 2^k:
 *   from_ten  from ten limbs of 52 bits (right in those bits only) and a sign; the limbs come out exact.
 *   to_ten    from limbs of up to 15 units to ten columns, not carried.
 *   fifth     division by 2^5 within the eleven limbs, for exact limbs. */
#include "check.h"
#include <immintrin.h>
#define FOR(i, from, to) _Pragma("GCC unroll 22") for (int i = from; i < (to); i++)
#define INLINE static inline __attribute__((always_inline))
#define CALLED static __attribute__((noinline))
#define MASK(w) (((uint64_t)1 << (w)) - 1)
#define AT(f) (379 * (f) % 521)
#define UP(f) (((f) + 7) % 11)                               /* the next limb in bit order */
#define WIDTH(f) ((AT(UP(f)) - AT(f) + 521) % 521)
typedef uint64_t V __attribute__((vector_size(32)));
#define LO(a, x, y) (V) _mm256_madd52lo_epu64((__m256i)(a), (__m256i)(x), (__m256i)(y))
#define HI(a, x, y) (V) _mm256_madd52hi_epu64((__m256i)(a), (__m256i)(x), (__m256i)(y))
#define ALL(x) ((V){0} + (uint64_t)(x))
enum { PLAIN, BYTES, NEGATED };

/* Byte i of the result starts at bit from + 8 i of x, modulo 64. */
INLINE V bytes(V x, int from, uint32_t keep) {
  uint64_t control = 0;
  FOR(i, 0, 8) control |= (uint64_t)((from + 8 * i) & 63) << 8 * i;
  if (!~keep) return (V)_mm256_multishift_epi64_epi8((__m256i)ALL(control), (__m256i)x);
  __mmask32 mask = keep;
  __asm__("" : "+k"(mask));                                  /* or the mask becomes a blend */
  return (V)_mm256_maskz_multishift_epi64_epi8(mask, (__m256i)ALL(control), (__m256i)x);
}
INLINE void finish(V *r, V *low, V *high, int how) {
  V c[11];
  FOR(f, 0, 11) c[UP(f)] = low[UP(f)] + (how == BYTES ? bytes(high[f], WIDTH(f) - 52 + SPOIL(1), ~0u) : high[f] << (52 - WIDTH(f)));
  FOR(f, 0, 11) {                                            /* columns are below 2^63, so that a carry has two bytes */
    V over = how == BYTES ? bytes(c[f], WIDTH(f), SPOIL(2) ? 0x01010101 : 0x03030303) : c[f] >> WIDTH(f), m = ALL(MASK(WIDTH(UP(f))));
    r[UP(f)] = how == NEGATED ? (~c[UP(f)] & m) - over : (c[UP(f)] & m) + over;
  }
}
INLINE void pair(V *p, const V *b) { FOR(k, 0, 11) p[k] = b[k] + b[k], p[11 + k] = b[k]; }
INLINE void straight(V *r, const V *a, const V *p, int how) {
  V low[11] = {0}, high[11] = {0};
  FOR(f, 0, 11) FOR(k, 0, 11) low[k] = LO(low[k], a[f], p[11 + k - f]), high[k] = HI(high[k], a[f], p[11 + k - f]);
  finish(r, low, high, how);
}
CALLED void product(V *r, const V *a, const V *b) { V p[22]; pair(p, b), straight(r, a, p, PLAIN); }
CALLED void product_bytes(V *r, const V *a, const V *b) { V p[22]; pair(p, b), straight(r, a, p, BYTES); }
CALLED void product_negated(V *r, const V *a, const V *b) { V p[22]; pair(p, b), straight(r, a, p, NEGATED); }
CALLED void product_stored(V *r, const V *a, const V *p) { straight(r, a, p, PLAIN); }
CALLED void product_rows(V *r, const V *a, const V *b) {
  V p[22], low[11] = {0}, high[11] = {0};
  pair(p, b);
  _Pragma("GCC unroll 1") for (const V *row = p + 11; row > p + SPOIL(3); row--, a++)
    FOR(k, 0, 11) low[k] = LO(low[k], *a, row[k]), high[k] = HI(high[k], *a, row[k]);
  finish(r, low, high, PLAIN);
}

/* The bits from s > 0 bits into limb q on are hi(x_q, 2^(52 - s)) + lo(x_(q+1), 2^(52 - s)). Bit 520 is zero. */
INLINE void from_ten(V *r, const V *x, V sign, int k, int by_shifts) {
  FOR(f, 0, 11) {
    int from = (AT(f) - k + 521) % 521, q = from / 52 - (from == 520), s = from - 52 * q, up = 52 - s + (q == 9 && !SPOIL(4));
    V next = x[(q + 1) % 10], y;
    if (by_shifts) y = (x[q] & MASK(52)) >> s | next << up;
    else y = s ? HI(ALL(0), x[q], ALL(1ull << (52 - s))) : x[q], y = up < WIDTH(f) ? LO(y, next, ALL(1ull << up)) : y;
    r[f] = (y ^ sign) & MASK(WIDTH(f));
  }
}
/* A limb that lands s bits into column q adds lo(x, 2^s) there and hi(x, 2^s) to the next. Column 9 has 53 bits: what lands in it is cut at
 * half its value, in c[10], and a limb that lands at its first bit fits. */
INLINE void to_ten(V *r, const V *x, int k, int by_shifts) {
  V c[11] = {0};
  FOR(f, 0, 11) {
    int to = (AT(f) + k) % 521, q = to / 52 - (to == 520), s = to - 52 * q, n = (q + 1) % 10;
    if (q == 9 && s) q = 10, s -= !SPOIL(5);
    if (q == 9) c[9] += x[f];
    else if (by_shifts) c[q] += x[f] << s & MASK(52), c[n] += x[f] >> (52 - s);
    else c[q] = LO(c[q], x[f], ALL(1ull << s)), c[n] = HI(c[n], x[f], ALL(1ull << s));
  }
  c[9] += c[10] + c[10];
  FOR(q, 0, 10) r[q] = c[q];
}
INLINE void fifth(V *r, const V *x) { FOR(f, 0, 11) r[f] = LO(x[f] >> 5, x[UP(f)] & 31, ALL(1ull << (WIDTH(f) - 5 - SPOIL(6)))); }

static big value(const V *x, int lane) {
  big r = {{0}};
  for (int f = 0; f < 11; f++) r = big_add(r, big_of((int64_t)x[f][lane], AT(f)));
  return r;
}
static void fill(V *x, int t, int units) {
  for (int f = 0; f < 11; f++) for (int l = 0; l < 4; l++) x[f][l] = limb(t, 0, units ? units * (MASK(WIDTH(f)) + (1 << 13)) : MASK(WIDTH(f)));
}
#define POWERS(call) do { enum { k = 0 }; call; } while (0); do { enum { k = 1 }; call; } while (0); do { enum { k = 261 }; call; } while (0); \
  do { enum { k = 520 }; call; } while (0); do { enum { k = 468 }; call; } while (0); do { enum { k = 380 }; call; } while (0)
static void changes(int t, int k, const V *x, const V *ten, V sign, const V *r, const V *c) {
  for (int l = 0; l < 4; l++) {
    big a = {{0}}, b = {{0}};
    for (int q = 0; q < 10; q++) a = big_add(a, big_of(ten[q][l] & MASK(52), 52 * q + k)), b = big_add(b, big_of(c[q][l], 52 * q));
    expect(congruent(value(r, l), sign[l] ? big_neg(a) : a, P521), "from ten", t);
    expect(congruent(b, big_mul(value(x, l), big_of(1, k)), P521), "to ten", t);
  }
}
static int within(uint64_t plain, int64_t negated, int f) { return plain < MASK(WIDTH(f)) + (1 << 12) && negated > -(1 << 12) && negated <= (int64_t)MASK(WIDTH(f)); }
static void test(void) {
  int reached = 0;
  for (int t = 0; t < 200; t++) {                            /* the carry alone, on columns at their ends */
    V low[11], high[11] = {0}, r[3][11];
    for (int f = 0; f < 11; f++) for (int l = 0; l < 4; l++) low[f][l] = limb(t, 0, MASK(WIDTH(f) + 12));
    finish(r[0], low, high, PLAIN), finish(r[1], low, high, BYTES), finish(r[2], low, high, NEGATED);
    expect(!memcmp(r[0], r[1], sizeof r[0]), "carry by bytes", t);
    for (int l = 0; l < 4; l++) {
      expect(congruent(value(r[0], l), value(low, l), P521) && congruent(value(r[2], l), big_neg(value(low, l)), P521), "carry", t);
      for (int f = 0; f < 11; f++)
        expect(within(r[0][f][l], r[2][f][l], f), "carry, range", t), reached |= (r[0][f][l] == MASK(WIDTH(f)) + MASK(12)) | ((int64_t)r[2][f][l] == -(int64_t)MASK(12)) << 1;
    }
  }
  expect(reached == 3, "the ends are reached", 0);
  for (int t = 0; t < 500; t++) {
    V a[11], b[11], p[22], r[5][11], ten[10], sign, c[10];
    fill(a, t, 15), fill(b, t, 7), pair(p, b);
    product(r[0], a, b), product_bytes(r[1], a, b), product_stored(r[2], a, p), product_rows(r[3], a, b), product_negated(r[4], a, b);
    for (int l = 0; l < 4; l++) {
      big want = big_mul(value(a, l), value(b, l));
      expect(congruent(value(r[0], l), want, P521), "product", t), expect(congruent(value(r[4], l), big_neg(want), P521), "negated", t);
      for (int f = 0; f < 11; f++) expect(within(r[0][f][l], r[4][f][l], f), "range", t);
    }
    for (int j = 1; j < 4; j++) expect(!memcmp(r[j], r[0], sizeof r[0]), j == 1 ? "bytes" : j == 2 ? "stored" : "rows", t);
    for (int l = 0; l < 4; l++) {
      sign[l] = -(random_word() & 1);
      for (int q = 0; q < 10; q++) ten[q][l] = limb(t, 0, MASK(52)) | random_word() << 52;
    }
    POWERS((from_ten(r[0], ten, sign, k, 0), to_ten(c, a, k, 0), changes(t, k, a, ten, sign, r[0], c)));
    POWERS((from_ten(r[0], ten, sign, k, 1), to_ten(c, a, k, 1), changes(t, k, a, ten, sign, r[0], c)));
    fill(a, t, 0), fifth(r[0], a);
    for (int l = 0; l < 4; l++) expect(congruent(big_mul(value(r[0], l), big_of(32, 0)), value(a, l), P521), "fifth", t);
  }
}

static V x[8][11], y[8][22], z[8][11];
#define TIMED(name, call) static void name(void) { for (int n = 0; n < 100; n++) for (int i = 0; i < 8; i++) { call; __asm__ volatile("" ::: "memory"); } }
TIMED(t_plain, product(z[i], x[i], y[i] + 11)) TIMED(t_bytes, product_bytes(z[i], x[i], y[i] + 11))
TIMED(t_stored, product_stored(z[i], x[i], y[i])) TIMED(t_rows, product_rows(z[i], x[i], y[i] + 11))
TIMED(t_from_s, from_ten(z[i], x[i], x[i][10], 1, 1)) TIMED(t_from_m, from_ten(z[i], x[i], x[i][10], 1, 0))
TIMED(t_to_s, to_ten(z[i], x[i], 520, 1)) TIMED(t_to_m, to_ten(z[i], x[i], 520, 0))
static void timing(void) {
  for (int i = 0; i < 8; i++) fill(x[i], 4, 1), fill(z[i], 4, 1), pair(y[i], z[i]);
  RACE("schoolbook", "P-521", "IFMA-256", "four products", {"straight-line", t_plain, 800}, {"doubled factor stored", t_stored, 800},
       {"loop over rows", t_rows, 800}, {"shifts by vpmultishiftqb", t_bytes, 800});
  RACE("limbs", "P-521", "IFMA-256", "ten to eleven", {"shifts and masks", t_from_s, 800}, {"multiply-adds", t_from_m, 800});
  RACE("limbs", "P-521", "IFMA-256", "eleven to ten", {"shifts and masks", t_to_s, 800}, {"multiply-adds", t_to_m, 800});
}
