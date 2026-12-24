/* Square roots whose squarings leave rare carries out, checked by y² = f(x), beside exact forms of the same code and
 * fastp_decompress. roots test: all forms against fastp_decompress. roots time: one line for each form (race.h). */
#include "race.h"
#ifdef __x86_64__
#include <immintrin.h>
#ifdef __clang__
#pragma clang attribute push(__attribute__((target("bmi2,adx"))), apply_to = function)
#else
#pragma GCC target("bmi2,adx")
#endif
#endif
#include "squarings384.h"

/* The forms for P-521, in one lane of plain C or in two, four or eight. */
typedef void steps521(void *, long);
#define V uint64_t
#define LO(s, a, b) (s + ((a) * (b) & 0xfffffffffffff))
#define HI(s, a, b) (s + (uint64_t)((u128)((a) & 0xfffffffffffff) * ((b) & 0xfffffffffffff) >> 52))
#define NAME(f) f##1
#define HEAD static
#include "squarings521.h"
#ifdef __x86_64__
#define IFMA static __attribute__((target("avx512f,avx512vl,avx512ifma")))
#define V __v2du
#define LO(s, a, b) (V) _mm_madd52lo_epu64((__m128i)(s), (__m128i)(a), (__m128i)(b))
#define HI(s, a, b) (V) _mm_madd52hi_epu64((__m128i)(s), (__m128i)(a), (__m128i)(b))
#define PICK(x, y, a, b) __builtin_shufflevector(x, y, a, 2 + b)
#define PAIR(a, b) (V){a, b}
#define NAME(f) f##2
#define HEAD IFMA
#include "squarings521.h"
#define V __v4du
#define LO(s, a, b) (V) _mm256_madd52lo_epu64((__m256i)(s), (__m256i)(a), (__m256i)(b))
#define HI(s, a, b) (V) _mm256_madd52hi_epu64((__m256i)(s), (__m256i)(a), (__m256i)(b))
#define PICK(x, y, a, b) __builtin_shufflevector(x, y, a, 4 + b, 2 + a, 6 + b)
#define PAIR(a, b) (V){a, b, a, b}
#define NAME(f) f##4
#define HEAD IFMA
#include "squarings521.h"
#define V __v8du
#define LO(s, a, b) (V) _mm512_madd52lo_epu64((__m512i)(s), (__m512i)(a), (__m512i)(b))
#define HI(s, a, b) (V) _mm512_madd52hi_epu64((__m512i)(s), (__m512i)(a), (__m512i)(b))
#define PICK(x, y, a, b) __builtin_shufflevector(x, y, a, 8 + b, 2 + a, 10 + b, 4 + a, 12 + b, 6 + a, 14 + b)
#define PAIR(a, b) (V){a, b, a, b, a, b, a, b}
#define NAME(f) f##8
#define HEAD IFMA
#include "squarings521.h"
#define WIDE_FORMS(f) (steps521 *)f##2, (steps521 *)f##4, (steps521 *)f##8
#else
#define WIDE_FORMS(f) 0, 0, 0
#endif
enum { TEN, ELEVEN, HALVES };
static steps521 *const steps_of[3][4] = {
    {(steps521 *)ten1, WIDE_FORMS(ten)}, {(steps521 *)eleven1, WIDE_FORMS(eleven)}, {0, WIDE_FORMS(halves)}};
static int places(int form, int wide) { return 1 << wide >> (form == HALVES); } /* for points */

static fastp_curve curve;
static fastp_extra extra;
static fastp_work work;
static uint64_t p[9], b[9];
static int size, redone; /* redone counts the roots that failed their check */

static void words_of(uint64_t *w, const char *hex) {
  uint8_t bytes[66];
  for (int i = 0; i < size; i++) sscanf(hex + 2 * i, "%2hhx", bytes + i);
  fastp_set_bytes(w, bytes, size);
}

/* times sets z = x·y modulo p, for numbers below 2^bits. The result is below p, or on P-521 p for zero. */
static void times(uint64_t *z, const uint64_t *x, const uint64_t *y) {
  uint64_t t[18] = {0}, high[9];
  if (size == 48) return mul(z, x, y);
  for (int i = 0; i < 9; i++) {
    u128 c = 0;
    UNROLL for (int j = 0; j < 9; j++, c >>= 64) t[i + j] = (uint64_t)(c += (u128)x[i] * y[j] + t[i + j]);
    t[i + 9] = (uint64_t)c;
  }
  for (int i = 0; i < 9; i++) high[i] = t[8 + i] >> 9 | t[9 + i] << 55;
  t[8] &= 511;
  fastp_add(z, t, high);
  uint64_t top[9] = {z[8] >> 9};
  z[8] &= 511;
  fastp_add(z, z, top);
}

/* cubic reads a compressed point and sets f = x³ − 3x + b. It fails if the form is wrong. */
static int cubic(uint64_t *f, const uint8_t *compressed) {
  uint64_t x[9], t[9] = {0}, three[9] = {3};
  fastp_set_bytes(x, compressed + 1, size);
  if (compressed[0] >> 1 != 1 || !fastp_sub(t, x, p)) return 1;
  memset(t, 0, 72);
  times(t, x, x);
  if (fastp_sub(t, t, three)) fastp_add(t, t, p);
  times(t, t, x);
  fastp_add(t, t, b);
  fastp_reduce(f, t, p);
  return 0;
}

/* settle takes y, below 2^bits, for a root of f if y² = f. If y² = −f there is none, as −1 is no square. */
static int settle(uint8_t *point, const uint8_t *compressed, uint64_t *y, const uint64_t *f) {
  uint64_t square[9] = {0}, minus[9];
  times(square, y, y);
  fastp_sub(minus, p, f);
  if (!memcmp(square, minus, 72)) return 1;
  if (memcmp(square, f, 72)) return redone++, fastp_decompress(&curve, &extra, &work, point, compressed, 1);
  fastp_reduce(y, y, p);
  if ((y[0] ^ compressed[0]) & 1) fastp_sub(y, p, y);
  memcpy(point, compressed + 1, (size_t)size);
  fastp_store(point + size, y, size, ~(uint64_t)0);
  return 0;
}

/* roots384 completes count points side by side, by the chain of root in c/public.h: power i + 1 is power from, squared n
 * times, times power by. The products are exact. */
INLINE int roots384(uint8_t *points, const uint8_t *compressed, int count, int form) {
  static const struct { int from, n, by; } link[14] = {{0, 1, 0}, {1, 1, 0}, {2, 3, 2}, {3, 6, 3}, {4, 3, 2}, {5, 15, 5},
      {6, 2, 1}, {6, 30, 6}, {8, 60, 8}, {9, 120, 9}, {10, 15, 5}, {11, 33, 7}, {12, 64, 0}, {13, 30, -1}};
  uint64_t f[2][9], power[15][2][6];
  for (int i = 0; i < count; i++) {
    if (cubic(f[i], compressed + 49 * i)) return 1;
    memcpy(power[0][i], f[i], 48);
  }
  for (int k = 0; k < 14; k++) {
    memcpy(power[k + 1], power[link[k].from], 96);
    squarings384(power[k + 1], count, form, link[k].n);
    for (int i = 0; i < count && link[k].by >= 0; i++) mul(power[k + 1][i], power[k + 1][i], power[link[k].by][i]);
  }
  for (int i = 0; i < count; i++) {
    uint64_t y[9] = {0};
    memcpy(y, power[14][i], 48);
    if (settle(points + 96 * i, compressed + 49 * i, y, f[i])) return 1;
  }
  return 0;
}
#define FORMS384(X) X(1, EXACT) X(1, BRANCH) X(1, LOSSY) X(2, EXACT) X(2, BRANCH) X(2, LOSSY)
#define X(count, form)                                                                                                   \
  static int roots_##count##form(uint8_t *to, const uint8_t *from) { return roots384(to, from, count, form); }           \
  static void steps_##count##form(uint64_t (*x)[6], long n) { squarings384(x, count, form, n); }
FORMS384(X)
#undef X
#define X(count, form) {roots_##count##form, steps_##count##form},
static const struct { int (*roots)(uint8_t *, const uint8_t *); void (*steps)(uint64_t (*)[6], long); } by384[6] = {FORMS384(X)};

/* roots521 completes as many points as 2^wide lanes have places. On ten limbs it starts from ±2f: after 519 steps the factor
 * is 2 to the power 2^520 − 1, a multiple of 521, the order of 2. */
static int roots521(uint8_t *points, const uint8_t *compressed, int count, int form, int wide) {
  uint64_t f[8][9], x[11 * 8] __attribute__((aligned(64))) = {0}, mask = form == ELEVEN ? ~(uint64_t)0 : 0xfffffffffffff;
  int lanes = 1 << wide, width = form == ELEVEN ? 48 : 52, limbs = form == ELEVEN ? 11 : 10;
#define LIMB(i, k) x[form == HALVES ? lanes * (k % 5) + 2 * i + k / 5 : lanes * k + i]
  for (int i = 0; i < count; i++) {
    uint64_t a[10] = {0};
    if (cubic(f[i], compressed + 67 * i)) return 1;
    memcpy(a, f[i], 72);
    if (form != ELEVEN) {
      fastp_add(a, a, a);
      fastp_reduce(a, a, p);
      if (a[8] >> 8) fastp_sub(a, p, a);
    }
    for (int k = 0, at = 0; k < limbs; k++, at += width)
      LIMB(i, k) = (a[at / 64] >> at % 64 | a[at / 64 + 1] << 1 << (63 - at % 64)) & (((uint64_t)1 << width) - 1);
  }
  steps_of[form][wide](x, 519);
  for (int i = 0; i < count; i++) {
    uint64_t y[9], top[9] = {0};
    u128 c = 0;
    for (int j = 0, k = 0; j < 9; j++, c >>= 64) {
      for (; k < limbs && width * k < 64 * (j + 1); k++) c += (u128)(LIMB(i, k) & mask) << (width * k - 64 * j);
      y[j] = (uint64_t)c;
    }
    top[0] = y[8] >> 9, y[8] &= 511;
    fastp_add(y, y, top);
    fastp_reduce(y, y, p);
    if (settle(points + 132 * i, compressed + 67 * i, y, f[i])) return 1;
  }
  return 0;
}

/* A call is coded as count + 32·(form + 4·side), where side is the number of points side by side on P-384 and the
 * logarithm of the number of lanes on P-521; FURTHER is fastp_decompress. */
enum { FURTHER = 3, POOL = 256 };
static long coded(int count, int form, int side) { return count + 32 * (form + 4 * side); }
static int decompress(uint8_t *to, const uint8_t *from, long code) {
  int count = code & 31, form = code >> 5 & 3, side = (int)(code >> 7), each = size == 48 ? side : places(form, side);
  if (form == FURTHER) return fastp_decompress(&curve, &extra, &work, to, from, (size_t)count);
  for (int i = 0; i < count; i += each) {
    uint8_t *t = to + 2 * size * i;
    const uint8_t *f = from + (size + 1) * i;
    if (size == 48 ? by384[form + 3 * (side - 1)].roots(t, f) : roots521(t, f, count - i < each ? count - i : each, form, side))
      return 1;
  }
  return 0;
}

static uint8_t pool[(POOL + 16) * 67], keys[POOL][132], signatures[POOL][132], digest[66], out[16 * 132];

static void draw(uint8_t *k) {
  for (int i = 0; i < size; i++) k[i] = (uint8_t)random();
  k[0] &= size == 66 ? 1 : 255;
}

/* set_up makes the curve, compressed keys, and signatures whose R has an even y. */
static void set_up(int bits, unsigned cpu) {
  static const char *const hex[2][2] = {
      {"fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff",
       "b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef"},
      {"01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
       "0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00"}};
  size = (bits + 7) / 8;
  words_of(p, hex[bits == 521][0]), words_of(b, hex[bits == 521][1]);
  if (fastp_init(&curve, &work, bits, cpu) || fastp_extend(&curve, &extra)) abort();
  draw(digest);
  for (int i = 0; i < POOL + 16; i++) {
    uint8_t d[66], k[66], *A = keys[i % POOL], *to = pool + (size + 1) * i;
    do draw(d), draw(k);
    while (fastp_public_key(&curve, &work, out, k) || out[2 * size - 1] & 1 || fastp_public_key(&curve, &work, A, d) ||
           fastp_sign(&curve, &work, signatures[i % POOL], d, k, digest, 48));
    to[0] = 2 + (A[2 * size - 1] & 1), memcpy(to + 1, A, (size_t)size);
  }
}

/* The forms that this processor runs, as form and side. */
static int offered(int (*list)[2]) {
  int n = 0;
  for (int side = size == 48; side <= (size == 48 ? 2 : fastp_cpu() & FASTP_IFMA ? 3 : 0); side++)
    for (int form = 0; form < (side ? 3 : 2); form++) list[n][0] = form, list[n++][1] = side;
  return n;
}

/* edge returns a word of up to bits bits, mostly one at which carries start or stop. */
static uint64_t edge(int bits) {
  uint64_t any = (uint64_t)random() << 42 ^ (uint64_t)random() << 21 ^ (uint64_t)random(), all = ~(uint64_t)0 >> (64 - bits);
  uint64_t list[10] = {0, 1, all, all, all - 1, all >> 1, all / 2 + 1, all >> bits / 2, all << bits / 2, any};
  return list[random() % 10] & all;
}

/* residue sets z to the number with the limbs x[0], x[step], .. of a width modulo p, bit by bit. */
static void residue(uint64_t *z, const uint64_t *x, int limbs, int width, int step) {
  uint64_t power[9] = {1};
  memset(z, 0, 72);
  for (int k = 0; k < limbs; k++) {
    uint64_t at[9];
    memcpy(at, power, 72);
    for (int i = 0; i < 64; i++, fastp_add(at, at, at), fastp_reduce(at, at, p)) {
      if (x[step * k] >> i & 1) fastp_add(z, z, at), fastp_reduce(z, z, p);
      if (i < width) fastp_add(power, power, power), fastp_reduce(power, power, p);
    }
  }
}

/* edges384 reduces twelve words at their edges, and squares six. The exact forms have to be right. The lossy one may lack
 * the carries that it drops, of the weights 2^320, 2^384, 2^512 and 2^576, and nothing else. */
static int edges384(void) {
  uint64_t lost[16][9], want[9], got[9];
  int carried[2] = {0}, lacks = 0;
  for (int i = 0; i < 16; i++) residue(lost[i], (uint64_t[10]){0, 0, 0, 0, 0, i & 1, i >> 1 & 1, 0, i >> 2 & 1, i >> 3}, 10, 64, 1);
  for (int i = 0; i < 6000; i++) {
    uint64_t in[12], t[12], z[2][6];
    for (int k = 0; k < 12; k++) t[k] = in[k] = edge(64);
    residue(want, in, i % 2 ? 6 : 12, 64, 1);
    if (i % 2) times(want, want, want);
    else carried[0] += (int)fold(t + 3, 0, 0), carried[1] += (int)fold(t, 0, 0);
    for (int form = EXACT, j; form <= LOSSY; form++) {
      memcpy(t, in, 96), memcpy(z, in, 96);
      if (i % 2) by384[form + 3 * (i / 2 % 2)].steps(z, 1);
      else finish384(z[0], t, form);
      for (j = 0; j < (form == LOSSY ? 16 : 1); j++) {
        residue(got, z[0], 6, 64, 1), fastp_add(got, got, lost[j]), fastp_reduce(got, got, p);
        if (!memcmp(got, want, 72)) break;
      }
      if (j == (form == LOSSY ? 16 : 1)) return printf("P-384, form %d: wrong at an edge\n", form);
      lacks += j > 0;
    }
  }
  printf("P-384 at the edges: %d and %d carries out of the folds, %d lossy results wrong\n", carried[0], carried[1], lacks);
  return !carried[0] || !carried[1] || !lacks;
}

/* edges521 takes one step on limbs at their edges. Eleven limbs have to be right, and the other forms in lanes have to agree
 * with ten limbs in plain C, whose places rare-carries tests. */
static int edges521(int (*list)[2], int n) {
  for (int i = 0; i < 400 * n; i++) {
    int form = list[i % n][0], side = list[i % n][1], lanes = 1 << side, at = (int)(random() % places(form, side)), wrong = 0;
    uint64_t x[11 * 8] __attribute__((aligned(64))), one[11], want[9], got[9];
    for (int k = 0; k < 11 * 8; k++) x[k] = edge(form == ELEVEN ? 49 : 52);
    for (int k = 0; k < 11 - (form != ELEVEN); k++) one[k] = LIMB(at, k);
    steps_of[form][side](x, 1);
    if (form == ELEVEN) {
      residue(want, one, 11, 48, 1), times(want, want, want), fastp_reduce(want, want, p), residue(got, x + at, 11, 48, lanes);
      wrong = memcmp(got, want, 72);
      for (int k = 0; k < 11; k++) wrong |= x[lanes * k + at] >> 49 != 0;
    } else {
      ten1(one, 1);
      for (int k = 0; k < 10; k++) wrong |= (one[k] ^ LIMB(at, k)) << 12 != 0;
    }
    if (wrong) return printf("P-521, form %d, side %d: wrong at an edge\n", form, side);
  }
  return 0;
}

/* test compares each form with fastp_decompress: on points, on random x, of which half have no root, on refused forms, and on
 * the x of ../../../writeup/arguments/rare-carries/out/chosen.txt, whose root has to fail its check in the lossy forms. */
static int test(void) {
  static const char *const chosen[2] = {
      "cc9a6c6e4992d5e701abd6fa53208fa4f609a2febd7d0d0e6e92302c0a38a340a16d0004c08ef4fc3576f85afbcf3e32",
      "0169390b8b0699d5fafd52f6da9c2a03ae98d4d89b87af4bf8b61daea2aee9b7d2b96285a3be4180fb3bd3a29fd82e550a8d734c9cfb1d710025fbd4954f076aa672"};
  for (int bits = 384; bits <= 521; bits += 137) {
    int list[12][2];
    set_up(bits, fastp_cpu());
    if (bits == 384 ? edges384() : edges521(list, offered(list))) return 1;
    for (int j = 0, n = offered(list); j < n; j++) {
      int form = list[j][0], side = list[j][1], lossy = bits == 384 ? form == LOSSY : form != ELEVEN, wrong = 0, refused = 0, forced = 0;
      for (int i = 0; i < 600; i++) {
        uint8_t in[8 * 67], want[8 * 132], got[8 * 132], *one = in + (size + 1) * (i % 8);
        uint64_t x[9];
        memcpy(in, pool + (size + 1) * (i % POOL), sizeof in);
        if (i % 6 == 1) draw(one + 1);
        if (i % 6 == 2) one[0] = (uint8_t)(i / 6 % 8);
        if (i % 6 == 3) memset(one + 1, 0, (size_t)size), one[size] = (uint8_t)(i / 6);
        if (i % 6 == 4) memcpy(x, p, 72), x[0] += (uint64_t)(bits == 384) * 2 - (uint64_t)i / 6, fastp_store(one + 1, x, size, ~(uint64_t)0);
        if (i % 6 == 5) words_of(x, chosen[bits == 521]), fastp_store(one + 1, x, size, ~(uint64_t)0);
        redone = 0;
        int a = decompress(want, in, coded(8, FURTHER, 0)), c = decompress(got, in, coded(8, form, side));
        wrong += a != c || (!a && memcmp(want, got, 16 * (size_t)size)) || redone != (lossy && i % 6 == 5);
        refused += a, forced += redone;
      }
      printf("P-%d, form %d, side %d: %d of 600 wrong, %d refused, %d roots redone\n", bits, form, side, wrong, refused, forced);
      if (wrong) return 1;
    }
  }
  return 0;
}

static int time_roots(int i, long code) { return decompress(out, pool + (size + 1) * (i % POOL), code); }
static int time_verify(int i, long even) {
  return even ? fastp_verify_even(&curve, &extra, &work, keys[i % POOL], digest, 48, signatures[i % POOL])
              : fastp_verify(&curve, &work, keys[i % POOL], digest, 48, signatures[i % POOL]);
}
enum { LOOP = 500 };
static int time_steps(int i, long code) {
  static uint64_t x[11 * 8] __attribute__((aligned(64)));
  int form = code >> 5 & 3, side = (int)(code >> 7);
  for (int k = 0; k < 11 * 8; k++) x[k] = (uint64_t)(i + k + 1) * 0x9e3779b97f4a7c15 >> (size == 48 ? 0 : 16);
  if (size == 48) by384[form + 3 * (side - 1)].steps((uint64_t (*)[6])x, LOOP);
  else steps_of[form][side](x, LOOP);
  return 0;
}

static char *named(const char *format, const char *what, int a, int c) {
  char *s;
  if (asprintf(&s, format, what, a, c) < 0) abort();
  return s;
}

int main(int argc, char **argv) {
  static const char *const names[2][3] = {{"exact", "branch", "lossy"}, {"ten limbs", "eleven limbs", "halves"}};
  backend words[8];
  if (start_race(argc, argv)) return test();
  for (int bits = 384; bits <= 521; bits += 137)
    for (int w = 0, n = backends(words); w < n; w++) {
      int list[12][2], first = bits == 521; /* plain C for P-521 only stands in for IFMA in tests */
      if ((w && strcmp(words[w].name, "mulx") && strcmp(words[w].name, "words")) || (first && !(fastp_cpu() & FASTP_IFMA))) continue;
      set_up(bits, words[w].cpu);
      enter_form("verify", "verify", "verify", time_verify, 0, 1, "whole call");
      enter_form("verify", "verify_even", "verify", time_verify, 1, 1, "whole call");
      for (int count = 1; count <= 16; count *= 2) {
        char *base = named("%s of %d", "decompress", count, 0);
        enter_form("decompress", base, "verify", time_roots, coded(count, FURTHER, 0), count, "per point");
        for (int j = 2 * first, m = offered(list); j < m; j++) { /* lanes filled, and one or two points in four lanes */
          int form = list[j][0], side = list[j][1], each = first ? places(form, side) : side;
          if (count != each && !(first && side == 2 && count < each)) continue;
          enter_form("roots", named("%s in %d of %d", names[first][form], first ? 1 << side : side, count), base, time_roots,
              coded(count, form, side), count, "per point");
        }
      }
      for (int j = 2 * first, m = offered(list); j < m && !w; j++) {
        int form = list[j][0], side = list[j][1], each = first ? 1 << side : side;
        enter_form("squaring", named("%s in %d", names[first][form], each, 0), named("%s in %d", names[first][first], each, 0),
            time_steps, coded(0, form, side), LOOP, "one step on all lanes or elements; loop of 500");
      }
      race(bits, words[w].name, words[w].cpu);
    }
}
#if defined(__clang__) && defined(__x86_64__)
#pragma clang attribute pop
#endif
