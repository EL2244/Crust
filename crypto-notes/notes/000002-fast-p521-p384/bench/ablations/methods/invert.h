/* Constant-time inversion by divsteps (chapter 7) with exchangeable parts: an engine runs the steps of one or two
 * inversions, and a form of the update applies the matrix of the previous batch to f, g, d and e between the steps.
 * A batch has two inner batches. An inner batch starts from the low 'cut' bits of f and g, runs at most cut steps and
 * gives its matrix scaled to 2^cut. All parameters are constants where the functions are inlined. */
#include "check.h"
#include <immintrin.h>

#define INLINE static inline __attribute__((always_inline))
#define UNROLL _Pragma("GCC unroll 64")
#define PIN(x) __asm__ volatile("" : "+r"(x))   /* keeps the work on x between the steps where it is written */
#define PINV(x) __asm__ volatile("" : "+v"(x))
typedef uint64_t u64;
typedef int64_t i64;
typedef struct { i64 u, v, q, r; } matrix;

/* The moduli M = 2^bits - C. */
enum { p384, n384, p521, n521 };
static const u64 modulus[4][10] = {
  {0xffffffff, 0xffffffff00000000, -2, -1, -1, -1},
  {0xecec196accc52973, 0x581a0db248b0a77a, 0xc7634d81f4372ddf, -1, -1, -1},
  {-1, -1, -1, -1, -1, -1, -1, -1, 0x1ff},
  {0xbb6fb71e91386409, 0x3bb5c9b8899c47ae, 0x7fcc0148f709a5d0, 0x51868783bf2f966b, -6, -1, -1, -1, 0x1ff}};
static const u64 lack[4][10] = {
  {0xffffffff00000001, 0xffffffff, 1}, {0x1313e695333ad68d, 0xa7e5f24db74f5885, 0x389cb27e0bc8d220}, {1},
  {0x449048e16ec79bf7, 0xc44a36477663b851, 0x8033feb708f65a2f, 0xae79787c40d06994, 5}};
#define BITS(m) (m < p521 ? 384 : 521)

INLINE u64 ones(int n) { return ((u64)1 << n) - 1; }
/* bits gives n < 64 bits of a number of ten words; put adds a signed limb to one. */
INLINE u64 bits(const u64 *x, int at, int n) {
  return at >= 576 ? 0 : (x[at / 64] >> at % 64 | x[at / 64 + 1] << 1 << (63 - at % 64)) & ones(n);
}
INLINE void put(u64 *w, i64 limb, int at, int top) { /* the limb is below the bits above it, or is the top one */
  w[at / 64] |= (u64)limb << at % 64;
  if (at / 64 < 9) w[at / 64 + 1] |= limb >> 1 >> (63 - at % 64);
  UNROLL for (int i = at / 64 + 2; top && i < 10; i++) w[i] = limb >> 63;
}
INLINE u64 reciprocal(u64 c) { /* of an odd constant, modulo 2^64 */
  u64 y = c;
  UNROLL for (int i = 0; i < 5; i++) y *= 2 - c * y;
  return y;
}
/* finish sets z to the residue of w, negated under the mask, for |w| < 32 M in two's complement. */
INLINE void finish(u64 *z, u64 *w, u64 negate, int m) {
  int n = BITS(m) / 64, s = BITS(m) % 64;
  u64 t[9] = {0};
  u128 c = negate & 1;
  UNROLL for (int i = 0; i <= n; i++, c >>= 64)
    w[i] = c += (u128)(w[i] ^ negate) + (modulus[m][i] << 5 | (i ? modulus[m][i - 1] >> 59 : 0));
  u64 high = w[n] >> s;
  w[n] &= ones(s), c = 0;
  UNROLL for (int i = 0; i <= n; i++, c >>= 64) w[i] = c += (u128)high * lack[m][i] + w[i]; /* below 2 M */
  c = 0;
  UNROLL for (int i = 0; i <= n; i++, c = c >> 64 & 1) t[i] = c = (u128)w[i] - modulus[m][i] - c;
  u64 keep = -(u64)c;
  PIN(keep);
  UNROLL for (int i = 0; i <= n; i++) z[i] = t[i] ^ ((t[i] ^ w[i]) & keep);
}

/* A form of the update. start sets (f, g, d, e) = (M, x, 0, e). prepare takes a matrix scaled to 2^scale, with entries
 * in (-2^scale, 2^scale] and |u| + |v|, |q| + |r| <= 2^scale. The pieces, in order, replace (f, g) and (d, e) by the matrix
 * times them over 2^scale, the second pair modulo M; of the last update only d is used. After the early pieces, low gives
 * the 3 cut low bits, or more, of the new f and g. result gives d, or a second quotient, in ten words. |d|, |e| grow by at most M in an update. */
typedef union numbers numbers;
typedef struct {
  void (*start)(numbers *, int m, const u64 *x, const u64 *e);
  void (*prepare)(numbers *, int m, matrix, int scale);
  void (*piece)(numbers *, int m, int i, int last);
  void (*low)(numbers *, u128 *f, u128 *g);
  void (*result)(numbers *, int m, u64 *w, int which);
  int pieces[2], early[2], quotients; /* the first two for 384 and for 521 bits */
} form;

typedef __m256i v4;
union numbers {
  struct { i64 x[4][9], a[2], b[2], t[2], carry[2]; } limbs;
  struct { u64 x[4][11], a[2], b[2], flip[2], start[2], sign[2], t[2], carry[2]; } words;
  struct { v4 x[18], lo[2], hi[2], t[2], sum, next; } lanes;
#ifdef MORE_NUMBERS
  MORE_NUMBERS
#endif
};

/* Signed limbs of 60 bits, as in the portable code of the C implementation: signed products, the whole modulus. */
#define L s->limbs
INLINE void limbs_start(numbers *s, int m, const u64 *x, const u64 *e) {
  UNROLL for (int j = 0; j < 9; j++)
    L.x[0][j] = bits(modulus[m], 60 * j, 60), L.x[1][j] = bits(x, 60 * j, 60), L.x[2][j] = 0, L.x[3][j] = bits(e, 60 * j, 60);
}
INLINE void limbs_prepare(numbers *s, int m, matrix p, int scale) {
  L.a[0] = (u64)p.u << (60 - scale), L.b[0] = (u64)p.v << (60 - scale), L.a[1] = (u64)p.q << (60 - scale), L.b[1] = (u64)p.r << (60 - scale);
}
INLINE void limbs_piece(numbers *s, int m, int i, int last) {
  int n = BITS(m) / 60 + 1, de = i >= n, j = i % n;
  if (last && !de) return;
  i64 x = L.x[2 * de][j], y = L.x[2 * de + 1][j];
  UNROLL for (int k = 0; k < 2 - last; k++) {
    i128 sum = (i128)L.a[k] * x + (i128)L.b[k] * y + (j ? L.carry[k] : 0);
    if (de && !j) L.t[k] = (u64)sum * -reciprocal(modulus[m][0]) & ones(60);
    if (de) sum += (u128)L.t[k] * bits(modulus[m], 60 * j, 60);
    if (j) L.x[2 * de + k][j - 1] = (u64)sum & ones(60);
    L.carry[k] = sum >> 60;
    PIN(L.carry[k]);
    if (j == n - 1) L.x[2 * de + k][j] = L.carry[k];
  }
}
INLINE void limbs_low(numbers *s, u128 *f, u128 *g) { *f = (u128)L.x[0][1] << 60 | L.x[0][0], *g = (u128)L.x[1][1] << 60 | L.x[1][0]; }
INLINE void limbs_result(numbers *s, int m, u64 *w, int which) {
  int n = BITS(m) / 60 + 1;
  UNROLL for (int j = 0; j < n; j++) put(w, L.x[2][j], 60 * j, j == n - 1);
}
static const form limbs = {limbs_start, limbs_prepare, limbs_piece, limbs_low, limbs_result, {14, 18}, {7, 9}, 1};
#undef L

/* Words with the signs kept aside. A number is stored up to a sign, one for f and d and one for g and e, as 2^56 times
 * its value, and is read from byte 7. A row gives |a| X + |b| Y or |a| X - |b| Y, with -Y = ~Y + 1: unsigned products, but for
 * the small signed piece above the whole words. The multiple of M is t C - t 2^bits, or for C = 1 the low 56 bits l are dropped
 * and l 2^bits is added; with 'whole' it is t M. */
#define L s->words
INLINE u64 word(const u64 *x, int i) { u64 w; memcpy(&w, (const char *)x + 8 * i + 7, 8); return w; }
INLINE void words_start(numbers *s, int m, const u64 *x, const u64 *e) {
  const u64 zero[10] = {0}, *from[4] = {modulus[m], x, zero, e};
  UNROLL for (int k = 0; k < 4; k++) UNROLL for (int i = 0; i < 10; i++) L.x[k][i] = from[k][i] << 56 | (i ? from[k][i - 1] >> 8 : 0);
  L.sign[0] = L.sign[1] = 0;
}
INLINE void words_prepare(numbers *s, int m, matrix p, int scale) {
  i64 a[2] = {p.u, p.q}, b[2] = {p.v, p.r};
  u64 sf = L.sign[0], sg = L.sign[1];
  UNROLL for (int k = 0; k < 2; k++) {
    u64 sa = a[k] >> 63, sb = b[k] >> 63;
    L.a[k] = ((a[k] ^ sa) - sa) << (56 - scale), L.b[k] = ((b[k] ^ sb) - sb) << (56 - scale);
    L.sign[k] = sa ^ sf, L.flip[k] = sb ^ sg ^ L.sign[k], L.start[k] = SPOIL(1) ? 0 : L.b[k] & L.flip[k];
  }
}
INLINE void words_any(numbers *s, int m, int i, int last, int whole) {
  int n = BITS(m) / 64, de = i > n, j = i % (n + 1), unit = m == p521 && !whole;
  if (last && !de) return;
  u64 *X = L.x[2 * de], *Y = L.x[2 * de + 1], x = word(X, j), y = word(Y, j);
  UNROLL for (int k = 0; k < 2 - last; k++) {
    u64 *out = k ? Y : X;
    if (j < n) {
      u128 sum = (u128)L.a[k] * x + (u128)L.b[k] * (y ^ L.flip[k]) + (j ? L.carry[k] : L.start[k]);
      if (de && !j) L.t[k] = (u64)sum * (unit ? 1 : -reciprocal(whole ? modulus[m][0] : lack[m][0])) & ones(56);
      if (de && !unit) sum += (u128)L.t[k] * (whole ? modulus : lack)[m][j];
      out[j] = sum, L.carry[k] = sum >> 64;
      PIN(L.carry[k]);
    } else {
      i64 xt = n == 6 ? (int8_t)x : (int16_t)x, yt = n == 6 ? (int8_t)y : (int16_t)y;
      i128 sum = (i128)(i64)L.a[k] * xt + (i128)(i64)L.b[k] * (i64)(yt ^ L.flip[k]) + L.carry[k], t = de ? L.t[k] : 0;
      sum += whole ? t * modulus[m][n] : unit ? t << BITS(m) % 64 : -(t << BITS(m) % 64);
      out[n] = sum;
      if (n == 8) out[n + 1] = sum >> 64;
    }
  }
}
INLINE void words_piece(numbers *s, int m, int i, int last) { words_any(s, m, i, last, 0); }
INLINE void words_whole_piece(numbers *s, int m, int i, int last) { words_any(s, m, i, last, 1); }
INLINE void words_low(numbers *s, u128 *f, u128 *g) {
  u128 sf = (i128)(i64)L.sign[0], sg = (i128)(i64)L.sign[1];
  *f = ((((u128)word(L.x[0], 1) << 64 | word(L.x[0], 0)) ^ sf) - sf), *g = ((((u128)word(L.x[1], 1) << 64 | word(L.x[1], 0)) ^ sg) - sg);
}
INLINE void words_result(numbers *s, int m, u64 *w, int which) {
  int n = BITS(m) / 64;
  u128 c = L.sign[0] & 1;
  UNROLL for (int i = 0; i <= n; i++, c >>= 64) {
    u64 x = word(L.x[2], i);
    w[i] = c += (i < n ? x : n == 6 ? (int8_t)x : (int16_t)x) ^ L.sign[0];
  }
}
static const form words = {words_start, words_prepare, words_piece, words_low, words_result, {14, 18}, {7, 9}, 1};
static const form words_whole = {words_start, words_prepare, words_whole_piece, words_low, words_result, {14, 18}, {7, 9}, 1};
#undef L

/* Limbs of 30 bits in the lanes f, g, d, e of 256 bits, for a signed 32-bit multiplier. The matrix is scaled to 2^60 and split
 * as lo + 2^30 hi, so that the division drops two whole limbs. The limbs lie in [0, 2^30), but for the signed top one. Piece p forms
 *     S[p] = x[p] lo + x[p-1] hi + (the same with neighbouring lanes exchanged) + (t M)[p] + (S[p-1] >> 30),
 * each 2^62 larger, since AVX2 has no arithmetic shift of 64 bits. t = t0 + 2^30 t1 clears S[0] and S[1] in the lanes of d and e. */
#define L s->lanes
#define SWAP(x) _mm256_shuffle_epi32(x, 0x4e)
#define TWICE(a, b) _mm256_broadcastsi128_si256((__m128i){a, b})
INLINE i64 signed_limb30(int m, int j) { /* of M = 2^bits - C, with the limbs of C nearest to zero */
  i64 limb = j == BITS(m) / 30 ? (i64)1 << BITS(m) % 30 : 0, carry = 0;
  UNROLL for (int i = 0; i < 10; i++) {
    i64 c = bits(lack[m], 30 * i, 30) + carry;
    carry = c >> 29 != 0, limb -= i == j ? c - (carry << 30) : 0;
  }
  return limb;
}
INLINE v4 mul32(v4 a, v4 b) { /* clang can turn the intrinsic into a longer product */
  v4 r;
  __asm__("vpmuldq %2, %1, %0" : "=v"(r) : "v"(a), "v"(b));
  return r;
}
INLINE void lanes_start(numbers *s, int m, const u64 *x, const u64 *e) {
  int n = BITS(m) / 30 + 1;
  UNROLL for (int j = 0; j < n; j++) L.x[j] = (v4){bits(modulus[m], 30 * j, 30), bits(x, 30 * j, 30), 0, bits(e, 30 * j, 30)};
}
INLINE void lanes_prepare(numbers *s, int m, matrix p, int scale) {
  v4 a[2] = {TWICE(p.u, p.r), TWICE(p.v, p.q)};
  UNROLL for (int k = 0; k < 2; k++)
    L.lo[k] = _mm256_slli_epi64(a[k], 60 - scale) & (i64)ones(30), L.hi[k] = _mm256_srli_epi64(a[k], scale - 30);
}
INLINE v4 times30(v4 t, i64 k) { return k == 0 ? (v4){0} : k == -1 ? -t : mul32(t, _mm256_set1_epi64x(k)); }
INLINE void lanes_piece(numbers *s, int m, int p, int last) {
  int n = BITS(m) / 30 + 1;
  i64 bias = (i64)1 << 62, mask = ones(30), inverse = reciprocal(lack[m][0]) & mask;
  v4 sum = _mm256_set1_epi64x(bias);
  if (p) sum = L.next + _mm256_srli_epi64(L.sum, 30);
  if (p < n) {
    v4 x = L.x[p], y = SWAP(x);
    sum += mul32(x, L.lo[0]) + mul32(y, L.lo[1]);
    L.next = mul32(x, L.hi[0]) + mul32(y, L.hi[1]) + (bias - (bias >> 30));
    if (p) sum += times30(L.t[0], signed_limb30(m, p));
  }
  if (p > 1) sum += times30(L.t[1], signed_limb30(m, p - 1));
  if (p < 2 && inverse == 1) L.t[p] = sum & (v4){0, 0, mask, mask}; /* the shift drops these bits */
  else if (p < 2) L.t[p] = _mm256_mul_epu32(sum, (v4){0, 0, inverse, inverse}) & mask, sum += times30(L.t[p], signed_limb30(m, 0));
  else L.x[p - 2] = sum & mask;
  if (p == n) L.x[n - 1] = _mm256_srli_epi64(sum, SPOIL(2) ? 31 : 30); /* the multiplier reads the low half alone */
  L.sum = sum;
  PINV(L.sum);
}
INLINE void lanes_low(numbers *s, u128 *f, u128 *g) {
  v4 low = L.x[0] | L.x[1] << 30;
  *f = (u128)L.x[2][0] << 60 | low[0], *g = (u128)L.x[2][1] << 60 | low[1];
}
INLINE void lanes_result(numbers *s, int m, u64 *w, int which) {
  int n = BITS(m) / 30 + 1;
  UNROLL for (int j = 0; j < n; j++) put(w, j < n - 1 ? L.x[j][2] : (int32_t)L.x[j][2], 30 * j, j == n - 1);
}
static const form lanes = {lanes_start, lanes_prepare, lanes_piece, lanes_low, lanes_result, {14, 19}, {7, 9}, 1};
#undef L

/* An engine. begin loads the low parts of f and g. hand_over ends an inner batch: it gives the low results f1, g1 and the
 * matrix, or its second column, and starts the next one from f1 + u fh + v gh and g1 + q fh + r gh, where fh and gh are the
 * high parts. With one column these are f1 + v gamma and g1 + r gamma modulo 2^cut, for gamma = gh - fh g0/f0, held times 64. */
typedef struct { u64 A[2], B[2], c[2]; v4 a, g, z, minus; __m128i a1, g1, z1; } chains;
typedef struct { i64 f1, g1, fh, gh, gamma; matrix p; } ends;
typedef struct {
  void (*begin)(chains *, int cut, const i64 *f, const i64 *g);
  void (*step)(chains *, int j);
  void (*hand_over)(chains *, int cut, ends *);
  int ways, columns, centred, three; /* centred: low parts in [-2^(cut-1), 2^(cut-1)); three: the period-three rule */
} engine;

/* The half-delta step in ten instructions, on A = 64 f + 2^35 v and B = 128 g + 2^36 r (at the end; cut = 26). Where registers
 * are short, a compiler adds one that loads the constant 63. */
INLINE void ten(chains *s, int w) {
  u64 T, z, i;
  __asm__ volatile("lea 1(%[c]), %[i]\n\tbzhi %[B], %[A], %[T]\n\tsarx %[k], %[c], %[z]\n\tneg %[c]\n\tsar %[B]\n\t"
                   "cmp %[T], %[z]\n\tcmovnc %[i], %[c]\n\tcmovc %[B], %[A]\n\txor %[z], %[T]\n\tsub %[T], %[B]"
                   : [A] "+r"(s->A[w]), [B] "+r"(s->B[w]), [c] "+r"(s->c[w]), [T] "=&r"(T), [z] "=&r"(z), [i] "=&r"(i) : [k] "r"((u64)63) : "cc");
}
INLINE void ten_begin(chains *s, int w, i64 f, i64 g) { s->A[w] = 64 * f, s->B[w] = 128 * g + ((u64)1 << 62), s->c[w] = 0; }
INLINE void ten_hand_over(chains *s, int w, ends *e) {
  u64 A = s->A[w], B = s->B[w];
  e->p.v = (i64)(A + ((u64)1 << 34)) >> 35, e->p.r = (i64)(B + ((u64)!SPOIL(3) << 35)) >> 36;
  e->f1 = (i64)(A << 29) >> 35, e->g1 = (i64)(B << 28) >> 35;
  s->A[w] = (uint32_t)(A + e->p.v * e->gamma), s->B[w] = ((B + 2 * e->p.r * e->gamma) & (ones(26) << 7)) + ((u64)1 << 62);
}
INLINE void one_begin(chains *s, int cut, const i64 *f, const i64 *g) { ten_begin(s, 0, *f, *g); }
INLINE void one_step(chains *s, int j) { ten(s, 0); }
INLINE void one_hand_over(chains *s, int cut, ends *e) { ten_hand_over(s, 0, e); }
INLINE void two_begin(chains *s, int cut, const i64 *f, const i64 *g) { ten_begin(s, 0, f[0], g[0]), ten_begin(s, 1, f[1], g[1]); }
INLINE void two_step(chains *s, int j) { ten(s, 0), ten(s, 1); }
INLINE void two_hand_over(chains *s, int cut, ends *e) { ten_hand_over(s, 0, e), ten_hand_over(s, 1, e + 1); }
static const engine one_chain = {one_begin, one_step, one_hand_over, 1, 1, 0, 0}, two_chains = {two_begin, two_step, two_hand_over, 2, 1, 0, 0};

/* -1/f modulo 2^30: five bits, a cubic iteration to 15 and a quadratic one to 30 */
INLINE u64 minus_reciprocal(u64 f) {
  u64 w = 3 * f ^ -4, h = f * w;
  w *= h * (h + 3) + 3;
  return SPOIL(4) ? w : w * (2 + f * w);
}

/* divide sets z[w][i] = e[w][i]/x[w] modulo the modulus m + w, for each way w of the engine, in batches of k1 + k2 steps.
 * It leaves the number of steps in 'ran'. */
static int ran;
INLINE void divide(const engine *E, const form *F, int m, int cut, int k1, int k2, u64 (*z)[2][10], u64 (*x)[10], u64 (*e)[2][10]) {
  int large = m >= p521, bound = E->three ? (large ? 1377 : 1014) : (large ? 1199 - 50 * SPOIL(13) : 883), b, batches = (bound - 1) / (k1 + k2) + 1 - SPOIL(5);
  i64 f[2], g[2], centre = E->centred ? (i64)1 << (cut - 1) : 0, all = (i64)1 << 2 * cut;
  matrix p[2] = {{all, 0, 0, all}, {all, 0, 0, all}}, first[2];
  numbers s[2];
  chains c;
  ends end[2];
#define EACH UNROLL for (int w = 0; w < E->ways; w++)
#define LOW(x) (((x + centre) & ones(cut)) - centre)
  EACH F->start(s + w, m + w, x[w], e[w][0]), f[w] = LOW(modulus[m + w][0]), g[w] = LOW(x[w][0]);
  E->begin(&c, cut, f, g);
  for (b = 0; b < batches; b++) {
    EACH F->prepare(s + w, m + w, p[w], 2 * cut);
    UNROLL for (int half = 0; half < 2; half++) {
      int k = half ? k2 : k1, from = half ? F->early[large] : 0, count = half ? F->pieces[large] - from : F->early[large], span = half ? k : k - 10;
      u64 y[2];
      i64 f0[2], g0[2];
      EACH f0[w] = LOW(f[w]), g0[w] = LOW(g[w]), y[w] = minus_reciprocal(f0[w]);
      UNROLL for (int j = 0; j < k; j++) {
        E->step(&c, j);
        int i = (j * count + span - 1) / span; /* the pieces are spread evenly over the first span steps */
        if (i < count && i * span / count == j) EACH F->piece(s + w, m + w, from + i, 0);
        if (j == (half ? 8 : span)) EACH {
          u128 wf = (i128)f[w], wg = (i128)g[w];
          if (!half) F->low(s + w, &wf, &wg);
          end[w].fh = (wf + centre) >> cut, end[w].gh = (wg + centre) >> cut;
          end[w].gamma = (end[w].gh + g0[w] * y[w] * end[w].fh) << 6;
          if (E->columns == 1) PIN(end[w].gamma);
        }
      }
      E->hand_over(&c, cut, end);
      EACH {
        matrix a = first[w], *n = &end[w].p;
        if (E->columns == 1) /* 2^cut f1 = u f0 + v g0, and u has 28 bits at most */
          n->u = (i64)((n->v * g0[w] - ((u64)end[w].f1 << cut)) * y[w] << 36) >> 36, n->q = (i64)((n->r * g0[w] - ((u64)end[w].g1 << cut)) * y[w] << 36) >> 36;
        f[w] = end[w].f1 + (u64)n->u * end[w].fh + (u64)n->v * end[w].gh, g[w] = end[w].g1 + (u64)n->q * end[w].fh + (u64)n->r * end[w].gh;
        if (half) p[w] = (matrix){n->u * a.u + n->v * a.q, n->u * a.v + n->v * a.r, n->q * a.u + n->r * a.q, n->q * a.v + n->r * a.r};
        else first[w] = *n;
      }
    }
  }
  ran = b * (k1 + k2);
  EACH {
    F->prepare(s + w, m + w, p[w], 2 * cut);
    UNROLL for (int i = 0; i < F->pieces[large]; i++) F->piece(s + w, m + w, i, 1);
    UNROLL for (int i = 0; i < F->quotients; i++) {
      u64 d[10] = {0};
      F->result(s + w, m + w, d, i);
      finish(z[w][i], d, -(u64)(f[w] >> 1 & 1), m + w); /* f = 1 or -1, or d = 0 */
    }
  }
}

/* Half-delta steps of two inversions in the 32-bit lanes of 256 bits, with both columns (cut = 25). A half holds
 * A = (64 f, u, 0, v), G = (128 g, 2 q, 0, 2 r) and z = 2 c + 1 in each lane. Eight instructions, four deep. */
#define DWORDS(a, b, c, d) _mm256_setr_epi32(a, b, c, d, a, b, c, d)
#define BLEND(x, y, w) _mm256_castps_si256(_mm256_blendv_ps(_mm256_castsi256_ps(x), _mm256_castsi256_ps(y), _mm256_castsi256_ps(w)))
INLINE void wide_begin(chains *s, int cut, const i64 *f, const i64 *g) {
  s->a = _mm256_setr_epi32(64 * f[0], 1 << 25, 0, 0, 64 * f[1], 1 << 25, 0, 0), s->z = _mm256_set1_epi32(1);
  s->g = _mm256_setr_epi32(128 * g[0], 0, 0, 2 << 25, 128 * g[1], 0, 0, 2 << 25);
}
INLINE void wide_step(chains *s, int j) {
  v4 odd = _mm256_shuffle_epi8(s->g, _mm256_set1_epi32(0x00808080)), w = _mm256_sign_epi32(s->z, odd), h = _mm256_srai_epi32(s->g, 1);
  s->g = _mm256_add_epi32(h, _mm256_sign_epi32(s->a, w)), s->a = BLEND(s->a, h, w);
  s->z = _mm256_add_epi32(_mm256_max_epu32(s->z, w), _mm256_set1_epi32(2));
  PINV(s->g);
}
INLINE void wide_hand_over(chains *s, int cut, ends *e) {
  v4 high = (v4){e[0].fh, e[0].gh, e[1].fh, e[1].gh} << 6, a = s->a, g = s->g;
  v4 x = _mm256_mul_epu32(_mm256_shuffle_epi32(a, 0xf5), high), y = _mm256_mul_epu32(_mm256_shuffle_epi32(g, 0xf5), high);
  x = _mm256_srai_epi32(_mm256_slli_epi32(a + x + SWAP(x), SPOIL(6) ? 0 : 1), SPOIL(6) ? 0 : 1);
  s->a = _mm256_blend_epi32(DWORDS(0, 1 << 25, 0, 0), x, 0x11), s->g = _mm256_blend_epi32(DWORDS(0, 0, 0, 2 << 25), g + y + SWAP(y), 0x11);
  UNROLL for (int w = 0; w < 2; w++) {
    e[w].f1 = (int32_t)a[2 * w] >> 6, e[w].g1 = (int32_t)g[2 * w] >> 7;
    e[w].p = (matrix){a[2 * w] >> 32, a[2 * w + 1] >> 32, g[2 * w] >> 33, g[2 * w + 1] >> 33};
  }
}
static const engine wide_lanes = {wide_begin, wide_step, wide_hand_over, 2, 2, 1, 0};

/* An inversion as a function, for each curve: one modulo p or n, or a pair modulo p and n. */
#define ARGUMENTS u64 (*z)[2][10], u64 (*x)[10], u64 (*e)[2][10]
#define FOR(name, m, E, F, cut, k1, k2) \
  __attribute__((noinline, flatten)) static void name##m(ARGUMENTS) { if (E.ways == 1 || m % 2 == 0) divide(&E, &F, m, cut, k1, k2, z, x, e); }
#define ROUTINE(name, E, F, cut, a1, a2, b1, b2) \
  FOR(name, p384, E, F, cut, a1, a2) FOR(name, n384, E, F, cut, a1, a2) FOR(name, p521, E, F, cut, b1, b2) FOR(name, n521, E, F, cut, b1, b2) \
  static void name(int m, ARGUMENTS) { (m == p384 ? name##p384 : m == n384 ? name##n384 : m == p521 ? name##p521 : name##n521)(z, x, e); }

typedef void routine(int m, ARGUMENTS);
static big from_words(const u64 *w, int n) { big r = {{0}}; memcpy(r.w, w, 8 * n); return r; }
static void to_words(u64 *w, big a) { memcpy(w, a.w, 80); }
static big some(int m) { u64 w[9]; for (int i = 0; i < 9; i++) w[i] = random_word(); return big_mod(from_words(w, 9), from_words(modulus[m], 9)); }

/* test_routine divides by zero, by powers of two and their negatives, by inputs that need many steps and by random numbers.
 * These need fewer steps than the bounds of chapter 7, so the number of steps is compared with the bounds as well. */
static void test_routine(const char *name, routine *run, int ways, int three, int quotients) {
  static big slow[99];
  static int n;
  if (!n) {
    char line[999];
    FILE *in = fopen("../../../code/small/testdata/slow.txt", "r");
    while (in && fgets(line, sizeof line, in)) if (*line != '#') line[strcspn(line, "\n")] = 0, slow[n++] = big_hex(line);
    expect(n > 50, "slow.txt", n);
    for (int m = 0; m < 4; m++) {
      big M = from_words(modulus[m], 9);
      expect(big_equal(M, (big[]){P384, N384, P521, N521}[m]) && big_equal(big_add(M, from_words(lack[m], 9)), big_of(1, BITS(m))), "modulus", m);
    }
  }
  for (int m = 0; m < 4; m += ways)
    for (int i = 0; i < 1 + 2 * (BITS(m) / 5) + n + 40 && !failures; i++) {
      u64 z[2][2][10] = {0}, x[2][10], e[2][2][10];
      for (int w = 0; w < ways; w++) {
        big M = from_words(modulus[m + w], 9), power = big_of(1, 5 * ((i + 1) / 2) - 5 * !!i + w);
        int k = i - 1 - 2 * (BITS(m) / 5);
        to_words(x[w], !i ? big_of(0, 0) : k < 0 ? (i % 2 ? power : big_sub(M, power)) : k < n ? big_mod(slow[k], M) : some(m + w));
        for (int j = 0; j < 2; j++) to_words(e[w][j], i % 3 == j ? big_sub(M, big_of(1, 0)) : i % 3 == 2 ? some(m + w) : big_of(1, 0));
      }
      run(m, z, x, e);
      expect(ran >= (int[2][2]){{883, 1199}, {1014, 1377}}[three][m / 2], "steps", m);
      for (int w = 0; w < ways; w++)
        for (int j = 0; j < quotients; j++) {
          big M = from_words(modulus[m + w], 9), q = from_words(z[w][j], 9);
          expect(big_negative(big_sub(q, M)) && (i ? congruent(big_mul(q, from_words(x[w], 9)), from_words(e[w][j], 9), M) : big_equal(q, big_of(0, 0))), name, i);
        }
    }
}

/* test_engine compares the matrices of three inner batches with the rule; a wrong counter would change only the number of steps needed. */
INLINE void test_engine(const char *name, const engine *E, int cut, int k) {
  for (int i = 0; i < 20000 && !failures; i++) {
    i64 centre = E->centred ? (i64)1 << (cut - 1) : 0, c[2] = {0}, f0[2], g0[2];
    i128 f[2], g[2];
    chains s;
    ends e[2];
    EACH f[w] = ((i128)(i64)random_word() << 56 ^ random_word() >> 8) | 1, g[w] = ((i128)(i64)random_word() << 56 ^ random_word() >> 8) >> i % 60 << i % 60;
    EACH f0[w] = LOW(f[w]), g0[w] = LOW(g[w]);
    E->begin(&s, cut, f0, g0);
    for (int b = 0; b < 3; b++) {
      EACH e[w].fh = (f[w] + centre) >> cut, e[w].gh = (g[w] + centre) >> cut, e[w].gamma = (e[w].gh - (u64)LOW(g[w]) * reciprocal(LOW(f[w])) * e[w].fh) << 6;
      UNROLL for (int j = 0; j < k; j++) E->step(&s, j);
      E->hand_over(&s, cut, e);
      EACH {
        i64 v = 0, r = (i64)1 << cut; /* the second column: what the steps make of (0, 2^cut) */
        for (int j = 0; j < k; j++) {
          int odd = g[w] & 1, swap = odd && c[w] >= 0, sign = E->three ? (j % 3 == 2 ? 1 : -1) : swap ? -1 : 1;
          i128 next = (g[w] + odd * sign * f[w]) / 2, row = (r + odd * sign * v) / 2;
          f[w] = swap ? g[w] : f[w], v = swap ? r : v, g[w] = next, r = row;
          c[w] = swap ? -c[w] : c[w] + (!E->three || j % 3);
        }
        expect(e[w].p.v == v && e[w].p.r == r, name, i);
      }
    }
  }
}

/* test_form applies 27 matrices to d = 0 and e: with entries at the ends of their range, multiples of 'unit', or near the identity,
 * under which d and e grow. It also gives finish the ends of its range. */
typedef void updates(u64 *z, u64 (*e)[10], const matrix *p);
INLINE void apply(const form *F, int m, int scale, u64 *z, u64 (*e)[10], const matrix *p) {
  u64 d[10] = {0};
  numbers s;
  F->start(&s, m, e[0], e[0]);
  for (int b = 0; b < 27; b++) {
    F->prepare(&s, m, p[b], scale);
    UNROLL for (int j = 0; j < F->pieces[m >= p521]; j++) F->piece(&s, m, j, 0);
  }
  F->result(&s, m, d, 0);
  finish(z, d, 0, m);
}
static void test_form(const char *name, updates *run, int m, int scale, int unit) {
  for (int i = 0; i < 4; i++) {
    big M = from_words(modulus[m], 9), w = big_sub(big_mul(M, big_of(32, 0)), big_of(1, 0));
    u64 x[10], z[10] = {0};
    to_words(x, i & 1 ? big_neg(w) : w);
    finish(z, x, -(u64)(i >> 1), m);
    expect(big_equal(from_words(z, 9), big_mod(i == 1 || i == 2 ? big_neg(w) : w, M)), "finish", i);
  }
  for (int i = 0; i < 24 && !failures; i++) {
    big M = from_words(modulus[m], 9), D = big_of(0, 0), E = i % 2 ? big_sub(M, big_of(1, 0)) : some(m), power = big_of(1, 0);
    u64 e[2][10], z[10] = {0};
    i64 all = (i64)1 << scale, a[4];
    matrix p[27];
    to_words(e[0], E), to_words(e[1], E);
    for (int b = 0; b < 27; b++) {
      for (int k = 0; k < 4; k += 2) {
        int j = k + random_word() % 2;
        a[j] = limb(i, unit - all, all) & -unit, a[j ^ 1] = all - llabs(a[j]), a[j ^ 1] *= a[j] && random_word() & 1 ? -1 : 1;
      }
      if (i >= 20) a[0] = a[3] = all - unit, a[1] = a[2] = i & 2 ? unit : -unit;
      p[b] = (matrix){a[0], a[1], a[2], a[3]};
      big next = big_mod(big_add(big_mul(big_of(a[0], 0), D), big_mul(big_of(a[1], 0), E)), M);
      E = big_mod(big_add(big_mul(big_of(a[2], 0), D), big_mul(big_of(a[3], 0), E)), M), D = next;
      power = big_mod(big_mul(power, big_of(1, scale)), M);
    }
    run(z, e, p);
    expect(congruent(big_mul(from_words(z, 9), power), D, M), name, i);
  }
}
#define APPLY(F, m, scale) __attribute__((flatten)) static void apply_##F##m(u64 *z, u64 (*e)[10], const matrix *p) { apply(&F, m, scale, z, e, p); }
#define UPDATES(F, scale, unit) APPLY(F, p384, scale) APPLY(F, n384, scale) APPLY(F, p521, scale) APPLY(F, n521, scale)
#define TEST_FORM(F, scale, unit) \
  test_form(#F, apply_##F##p384, p384, scale, unit), test_form(#F, apply_##F##n384, n384, scale, unit), \
  test_form(#F, apply_##F##p521, p521, scale, unit), test_form(#F, apply_##F##n521, n521, scale, unit);

/* A sample is a chain of ten calls: modulo p, a pair modulo p and n, or (both) one modulo p and then one modulo n. */
static int timed;
static void ten_calls(routine *run, int both) {
  static u64 z[2][2][10], x[2][10] = {{3}, {5}}, e[2][2][10] = {{{7}, {7}}, {{9}, {9}}};
  for (int i = 0; i < 10; i++) {
    run(timed, z, x, e);
    if (both) run(timed + 1, z + 1, x + 1, e + 1);
    memcpy(x[0], z[0][0], 80), memcpy(x[1], z[1][0], 80), x[1][0] |= 1;
  }
  x[0][6] = x[0][7] = x[0][8] = x[1][6] = x[1][7] = x[1][8] = 0, x[0][5] >>= 1, x[1][5] >>= 1; /* fit for either curve */
}
#define TIMED(name) static void time_##name(void) { ten_calls(name, 0); } static void both_##name(void) { ten_calls(name, 1); }
