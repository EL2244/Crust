/* Three-way Karatsuba on pairs of limbs in double-precision floating point with AVX-512F, for public data only
 * (chapter 10): the product of two halves of P-521 elements, one in each lane, in 24 limb products and in 36,
 * and a squaring of whole elements by two such products.
 *
 * A half has six signed limbs at bits 0, 44, 87, 131, 174 and 218: three blocks, 87 bits apart, of a limb of 44 bits and
 * one of 43, which is stored times 2^44. A unit is 2^(w-1) + 2^10 for a limb of w bits, and factors of u and v units are
 * admitted for uv <= 49. The result has twelve columns, as 64-bit integers above constants. Rounding is to nearest. */
// needs: avx512f
// flags: -mavx512f -ffp-contract=off
#include "check.h"
#include <immintrin.h>

typedef double V __attribute__((vector_size(64)));
typedef uint64_t W __attribute__((vector_size(64)));
#define INLINE static inline __attribute__((always_inline))
#define FOR(i, from, to) _Pragma("GCC unroll 16") for (int i = from; i < (to); i++)
#define ALL(x) ((V)_mm512_set1_pd(x))
#define ALIGNED V slot; __asm__ volatile("" : "=m"(slot)) /* makes clang align the stack for its spills */
#define FMA(x, y, z) ((V)_mm512_fmadd_pd(x, y, z))

/* A chained column (doubles521.c). Its first subtraction adds from - h to the low sum. */
typedef struct { V h, from, l; int empty; } column;
INLINE void add(column *c, V u, V v) {
  V h = FMA(u, v, c->h), r = FMA(u, v, c->from - h);
  c->l = c->empty ? r : c->l + r, c->h = c->from = h, c->empty = 0;
}

/* The sum of n products of blocks x[i] y[-i], in four words at bits 0, 44, 87 and 131. The high sums round at the next
 * limb. The low sum of the top column has the unit of the high sum below, and starts it. */
INLINE void block(W *w, const V *x, const V *y, int n) {
  column top = {ALL(0x1.8p183), ALL(0x1.8p183 + 0x1.8p139), ALL(0), 1}, low = {ALL(0x1.8p96), ALL(0x1.8p96 + (SPOIL(1) ? 0x1p48 : 0x1.8p52)), ALL(0), 1};
  FOR(i, 0, n) add(&top, x[2 * i + 1], y[1 - 2 * i]), add(&low, x[2 * i], y[-2 * i]);
  column middle = {top.l, top.l, ALL(0), 1};
  FOR(i, 0, n) add(&middle, x[2 * i], y[1 - 2 * i]), add(&middle, x[2 * i + 1], y[-2 * i]);
  w[0] = (W)low.l, w[1] = (W)(low.h + middle.l), w[2] = (W)middle.h, w[3] = (W)top.h;
}

INLINE void schoolbook(W *r, const V *a, const V *b) {
  W w[5][4];
  FOR(k, 0, 5) block(w[k], a + 2 * (k > 2 ? k - 2 : 0), b + 2 * (k > 2 ? 2 : k), k > 2 ? 5 - k : k + 1);
  FOR(j, 0, 12) r[j] = j < 2 ? w[0][j] : j > 9 ? w[4][j - 8] : w[j / 2][j % 2] + w[j / 2 - 1][2 + j % 2];
}

/* With D_k = A_k B_k and K_ij = (A_i - A_j)(B_j - B_i), the blocks of the product are D_0, D_0 + D_1 + K_01,
 * D_0 + D_1 + D_2 + K_02, D_1 + D_2 + K_12 and D_2. */
INLINE void karatsuba(W *r, const V *a, const V *b) {
  static const int pair[3][2] = {{0, 1}, {0, 2}, {1, 2}};
  W d[3][4], k[3][4];
  FOR(n, 0, 3) {
    const int i = 2 * pair[n][0], j = 2 * pair[n][1];
    V x[2] = {a[i] - a[j], a[i + 1] - a[j + 1]}, y[2] = {b[j] - b[i], b[j + 1] - b[i + 1]};
    block(d[n], a + 2 * n, b + 2 * n, 1), block(k[n], x, y, 1);
  }
  FOR(c, 0, 2) {
    W f = d[0][c + 2] + d[1][c], first = d[0][c] + f, e = d[1][c + 2] + d[2][c], last = e + d[2][c + 2];
    r[c] = d[0][c], r[2 + c] = first + k[0][c], r[4 + c] = first + e + k[0][c + 2] + k[1][c];
    r[6 + c] = (SPOIL(2) ? first : f) + last + k[1][c + 2] + k[2][c], r[8 + c] = last + k[2][c + 2], r[10 + c] = d[2][c + 2];
  }
}

/* An element a_0 + a_1 y, y = 2^261, y^2 = 2, has its halves in two neighbouring lanes. With X = (a_0 + a_1)(a_0 + 2a_1)
 * in one lane and Y = a_0 a_1 in the other, its square is X - 3Y + 2Yy, in six columns a half. Limbs have two units. */
INLINE void square(W *r, const V *a, const V *b) {
  V x[6], y[6];
  W p[12];
  FOR(j, 0, 6) {
    V other = _mm512_permute_pd(a[j], 0x55);
    __mmask8 even = 0x55;
    __asm__("" : "+k"(even)); /* keeps clang from turning masks into shuffles */
    x[j] = _mm512_mask_add_pd(other, even, a[j], other), y[j] = _mm512_mask_add_pd(a[j], even, x[j], other);
  }
  karatsuba(p, x, y);
  FOR(j, 0, 6) {
    __m512i low = (__m512i)p[j], high = (__m512i)p[j + 6];
    W X = (W)_mm512_unpacklo_epi64(low, high), Y = (W)_mm512_unpackhi_epi64(low, high), turned = (W)_mm512_unpackhi_epi64(high, low);
    r[j] = X - Y - (Y + Y) + (turned << (W){2, 1, 2, 1, 2, 1, 2, 1 + SPOIL(4)});
  }
}

enum { COUNT = 8 };
static V A[COUNT][6], B[COUNT][6];
static W R[COUNT][12];
#define FORM(f) \
  __attribute__((noinline)) static void f##_plain(W *r, const V *a, const V *b) { ALIGNED; f(r, a, b); } \
  static void f##_run(void) { for (int n = 0; n < 120; n++) for (int i = 0; i < COUNT; i++) f##_plain(R[i], A[i], B[i]); }
FORM(schoolbook) FORM(karatsuba) FORM(square)

static int at(int j) { return 87 * (j / 2) + 44 * (j % 2); }
static big fill(V *a, int lane, int units, int test) {
  big r = {{0}};
  for (int j = 0; j < 6; j++) {
    int64_t most = units * ((1ll << (43 - j % 2)) + 1024), x = test % 4 == 3 ? 1ll << random_word() % 43 : limb(test, -most, most);
    a[j][lane] = x * (j % 2 ? 0x1p44 : 1), r = big_add(r, big_of(x, at(j)));
  }
  return r;
}
static void test(void) {
  void (*form[2])(W *, const V *, const V *) = {schoolbook_plain, karatsuba_plain};
  for (int k = 0; k < 2; k++) {
    W zero[12]; /* the constants are the result for zero */
    memset(A, 0, sizeof A), form[k](zero, A[0], A[0]);
    for (int t = 0; t < 4000; t++) {
      static const int u[3] = {1, 7, 49};
      big want[8];
      for (int l = 0; l < 8; l++) want[l] = big_mul(fill(A[0], l, u[t / 5 % 3] + SPOIL(3) * 200, t), fill(B[0], l, u[2 - t / 5 % 3], l % 2 ? t : t + 2));
      form[k](R[0], A[0], B[0]);
      for (int l = 0; l < 8; l++) {
        for (int j = 0; j < 12; j++) want[l] = big_sub(want[l], big_of((int64_t)(R[0][j][l] - zero[j][l]), at(j)));
        expect(big_equal(want[l], (big){{0}}), k ? "24 limb products" : "36 limb products", t);
      }
    }
  }
  W zero[6];
  memset(A, 0, sizeof A), square_plain(zero, A[0], A[0]);
  for (int t = 0; t < 1000; t++) {
    big a[4] = {{{0}}}, r[4] = {{{0}}};
    for (int l = 0; l < 8; l++) a[l / 2] = big_add(a[l / 2], big_mul(fill(A[0], l, 2, t), big_of(1, 261 * (l % 2))));
    square_plain(R[0], A[0], A[0]);
    for (int l = 0; l < 8; l++) for (int j = 0; j < 6; j++) r[l / 2] = big_add(r[l / 2], big_of((int64_t)(R[0][j][l] - zero[j][l]), at(j) + 261 * (l % 2)));
    for (int e = 0; e < 4; e++) expect(congruent(r[e], big_mul(a[e], a[e]), P521), "square", t);
  }
}

static void timing(void) {
  for (int i = 0; i < COUNT; i++) for (int l = 0; l < 8; l++) fill(A[i], l, 1, 4), fill(B[i], l, 1, 4);
  RACE("blocks", "P-521", "AVX-512F", "product of halves", {"36 limb products", schoolbook_run, 120 * COUNT * 8}, {"24 limb products", karatsuba_run, 120 * COUNT * 8});
}
