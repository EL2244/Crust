/* What the programs of this folder share: plain arithmetic to test against, random words, planted faults and a timer. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
typedef __int128 i128;

/* SPOIL(n) is true in the build with -DFAULT=n, in which the test has to fail. */
#ifndef FAULT
#define FAULT 0
#endif
#define SPOIL(n) (FAULT == (n))

/* Integers of 1,536 bits in two's complement, by schoolbook methods. */
enum { WORDS = 48 };
typedef struct { uint32_t w[WORDS]; } big;

static big big_add(big a, big b) {
  uint64_t c = 0;
  for (int i = 0; i < WORDS; i++) c += (uint64_t)a.w[i] + b.w[i], a.w[i] = c, c >>= 32;
  return a;
}
static big big_neg(big a) {
  big one = {{1}};
  for (int i = 0; i < WORDS; i++) a.w[i] = ~a.w[i];
  return big_add(a, one);
}
static big big_sub(big a, big b) { return big_add(a, big_neg(b)); }
static int big_negative(big a) { return a.w[WORDS - 1] >> 31; }
static int big_equal(big a, big b) { return !memcmp(&a, &b, sizeof a); }
static big big_mul(big a, big b) {
  big r = {{0}};
  for (int i = 0; i < WORDS; i++) {
    uint64_t c = 0;
    for (int j = 0; a.w[i] && i + j < WORDS; j++) c += (uint64_t)a.w[i] * b.w[j] + r.w[i + j], r.w[i + j] = c, c >>= 32;
  }
  return r;
}
/* big_of gives v * 2^at. */
static big big_of(i128 v, int at) {
  big r, power = {{0}};
  for (int i = 0; i < WORDS; i++) r.w[i] = v >> (i < 4 ? 32 * i : 127);
  power.w[at / 32] = 1u << at % 32;
  return big_mul(power, r);
}
/* big_bits gives n <= 64 bits of a from bit at. */
static uint64_t big_bits(big a, int at, int n) {
  uint64_t r = 0;
  for (int i = 0; i < n; i++) r |= (uint64_t)(a.w[(at + i) / 32] >> (at + i) % 32 & 1) << i;
  return r;
}
/* big_mod gives a mod m in [0, m), for m > 0 and either sign of a. */
static big big_mod(big a, big m) {
  int negative = big_negative(a), top = WORDS;
  big r = {{0}}, minus = big_neg(m);
  if (negative) a = big_neg(a);
  while (top && !a.w[top - 1]) top--;
  for (int i = 32 * top - 1; i >= 0; i--) {
    r = big_add(r, r), r.w[0] |= a.w[i / 32] >> i % 32 & 1;
    big t = big_add(r, minus);
    if (!big_negative(t)) r = t;
  }
  return negative ? big_mod(big_sub(m, r), m) : r;
}
static int congruent(big a, big b, big m) { return big_equal(big_mod(big_sub(a, b), m), (big){{0}}); }
static big big_hex(const char *s) {
  big r = {{0}};
  for (int n = strlen(s), i = 0; i < n; i++) {
    int c = s[n - 1 - i];
    r.w[i / 8] |= (uint32_t)(c > '9' ? c - 'a' + 10 : c - '0') << i % 8 * 4;
  }
  return r;
}
#define P384 big_hex("fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff")
#define N384 big_hex("ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973")
#define P521 big_sub(big_of(1, 521), big_of(1, 0))
#define N521 big_hex("1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409")

static uint64_t random_word(void) {
  static uint64_t s = 88172645463325252;
  s ^= s << 13, s ^= s >> 7, s ^= s << 17;
  return s;
}
/* limb gives a number in [low, high]. The case of a test sets how: all limbs at the top, all at the bottom, each at
 * one of the two ends, near an end, or anywhere. */
static int64_t limb(int test, int64_t low, int64_t high) {
  uint64_t r = random_word(), span = (uint64_t)high - low;
  switch (test < 2 ? test : 2 + test % 3) {
  case 0: return high;
  case 1: return low;
  case 2: return r & 1 ? high : low;
  case 3: { uint64_t d = (r >> 8) % (span < 3 ? span + 1 : 3); return r & 1 ? high - d : low + d; }
  default: return low + (span + 1 ? r % (span + 1) : r);
  }
}

static int failures;
static void expect(int right, const char *what, int test) {
  if (!right && failures++ < 5) printf("wrong: %s, case %d\n", what, test);
}

/* The timer. A sample is one call of run, which does its operation 'times' times. The forms take turns. Each sample is
 * followed by a chain of dependent instructions of known latency, which gives the clock rate, and by independent
 * instructions, which take longer while another thread shares the core. */
struct form { const char *name; void (*run)(void); double times; };

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e9 + t.tv_nsec;
}
static void chain(void) { /* 30,000 cycles */
  uint64_t y = 3;
#ifdef __x86_64__
  for (int j = 0; j < 1250; j++) __asm__ volatile(".rept 8\n\timulq %0, %0\n\t.endr" : "+r"(y));
#else
  for (int j = 0; j < 1250; j++) __asm__ volatile(".rept 24\n\tadd %0, %0, %0\n\t.endr" : "+r"(y));
#endif
}
static void wide(void) {
  uint64_t a = 1, b = 1, c = 1, d = 1;
#ifdef __x86_64__
  for (int j = 0; j < 1000; j++) __asm__ volatile(".rept 8\n\tadd %0, %0; add %1, %1; add %2, %2; add %3, %3\n\t.endr" : "+r"(a), "+r"(b), "+r"(c), "+r"(d));
#endif
  (void)a, (void)b, (void)c, (void)d;
}
static int less(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : *(double *)a > *(double *)b; }

/* race prints a line for each form, with the first decile of the samples that found the core alone, or nothing if a
 * form has fewer than fifty. The first form is the baseline. */
static void race(const char *comparison, const char *curve, const char *backend, const char *op, const struct form *f, int n) {
  enum { SAMPLES = 1000 };
  static double t[16][3][SAMPLES], all[16 * SAMPLES];
  int kept[16] = {0};
  for (int i = -SAMPLES / 4; i < SAMPLES; i++)
    for (int k = 0; k < n; k++) {
      double a = now();
      f[k].run();
      double b = now();
      chain();
      double c = now();
      wide();
      if (i >= 0) t[k][0][i] = b - a, t[k][1][i] = c - b, t[k][2][i] = all[k * SAMPLES + i] = (now() - c) / (c - b);
    }
  qsort(all, n * SAMPLES, sizeof(double), less);
  for (int k = 0; k < n; k++) {
    for (int i = 0; i < SAMPLES; i++)
      if (t[k][2][i] < all[n * SAMPLES / 20] * 1.1 + 0.01) t[k][0][kept[k]] = t[k][0][i], t[k][1][kept[k]++] = t[k][1][i];
    if (kept[k] < 50) return;
  }
  for (int k = 0; k < n; k++) {
    for (int j = 0; j < 2; j++) qsort(t[k][j], kept[k], sizeof(double), less);
    double ns = t[k][0][kept[k] / 10] / f[k].times;
    printf("row|%s|%s|%s|%s|%s|%s|%.3f|%.3f\n", comparison, curve, backend, op, f[k].name, f[0].name, ns * 30000 / t[k][1][kept[k] / 10], ns);
  }
}
#define RACE(comparison, curve, backend, op, ...) \
  race(comparison, curve, backend, op, (struct form[]){__VA_ARGS__}, sizeof((struct form[]){__VA_ARGS__}) / sizeof(struct form))

/* Each program defines test and timing. It tests, and times if it has an argument. */
static void test(void), timing(void);
int main(int argc, char **argv) {
  (void)argv;
  test();
  if (failures) return 1;
  if (argc > 1) timing();
  return 0;
}
