/* What the tests of the machines share: plain arithmetic to compare with, and a main that calls test(steps) for each
 * field that the processor runs. Arguments: [seed [steps]]. */
#include "../c/curve.c"
#undef twice
#undef keep
#undef tree
#undef join
#include "choices.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static fastp_work work;
static fastp_curve storage;
static curve *const c = (curve *)&storage;
static unsigned all;                                  /* what the processor offers */
static __attribute__((aligned(64))) memory m, before; /* before: a copy from before the instruction under test */

#define FAIL(...) (printf("%s, P-%d: ", field_of(c)->name, c->bits), printf(__VA_ARGS__), printf("\n"), exit(1))

static uint64_t seed;
static uint64_t random_word(void) {
  seed ^= seed << 13;
  seed ^= seed >> 7;
  seed ^= seed << 17;
  return seed;
}
static int below(int n) { return (int)(random_word() % (uint64_t)n); }

/* Numbers of nine words. */
typedef struct {
  uint64_t w[9];
} number;
static const number nought, unity = {{1}};

static inline int bit(number a, int i) { return a.w[i / 64] >> i % 64 & 1; }
static inline int equal(number a, number b) { return !memcmp(&a, &b, sizeof a); }

static inline int less(number a, number b) {
  for (int i = 8; i >= 0; i--)
    if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
  return 0;
}

static inline number sum(number a, number b) {
  u128 carry = 0;
  for (int i = 0; i < 9; i++) {
    carry += (u128)a.w[i] + b.w[i];
    a.w[i] = (uint64_t)carry;
    carry >>= 64;
  }
  return a;
}

static inline number difference(number a, number b) {
  for (int i = 0; i < 9; i++) b.w[i] = ~b.w[i];
  return sum(sum(a, b), unity);
}

static inline number single_bit(int i) {
  number a = nought;
  a.w[i / 64] = (uint64_t)1 << i % 64;
  return a;
}

/* Arithmetic modulo q, bit by bit. Operands are below q, but for the second one of times. */
static inline number plus(number a, number b, number q) {
  a = sum(a, b);
  return less(a, q) ? a : difference(a, q);
}

static inline number minus(number a, number b, number q) { return plus(a, difference(q, b), q); }

static inline number times(number a, number b, number q) {
  number z = nought;
  int top = 575;
  while (top > 0 && !b.w[top / 64]) top -= 64;
  for (int i = top; i >= 0; i--) {
    z = plus(z, z, q);
    if (bit(b, i)) z = plus(z, a, q);
  }
  return z;
}

static inline number inverse(number a, number q) { /* a^(q − 2) */
  number z = unity, exponent = difference(q, sum(unity, unity));
  for (int i = 520; i >= 0; i--) {
    z = times(z, z, q);
    if (bit(exponent, i)) z = times(z, a, q);
  }
  return z;
}

static inline void to_bytes(uint8_t *b, number a, int n) {
  for (int i = 0; i < n; i++) b[n - 1 - i] = (uint8_t)(a.w[i / 8] >> i % 8 * 8);
}

/* edgy returns a residue at which carries and reductions are likely to go wrong. */
static inline number edgy(number q) {
  number a = nought, small = {{(uint64_t)below(3)}}, power = single_bit(below(c->bits));
  int kind = below(12), run = 1 + below(40);
  uint64_t piece = 0, fill = -(uint64_t)below(2);
  if (kind == 0) return small;
  if (kind == 1) return difference(q, sum(small, unity));
  if (kind == 2) return power;
  if (kind == 3) return difference(q, power);
  for (int i = 0; i < 36 && kind < 8; i++) { /* runs of zeros, ones or another piece of 16 bits */
    if (below(run) == 0) piece = below(3) ? -(uint64_t)below(2) : random_word();
    a.w[i / 4] |= (piece & 0xffff) << i % 4 * 16;
  }
  for (int i = 0; i < 18 && kind >= 8; i++) { /* halves of words next to zero */
    piece = below(kind - 6) ? fill : (uint64_t)(below(4) - 2);
    a.w[i / 2] |= (piece & 0xffffffff) << i % 2 * 32;
  }
  for (int i = c->bits; i < 576; i++) a.w[i / 64] &= ~((uint64_t)1 << i % 64);
  return less(a, q) ? a : difference(a, q);
}

/* Portable code and AArch64 store the limbs of INVERT under the alternating-bit mask. */
static inline int veils_limbs(void) { return c->field < KIND_MULX || (c->field >= KIND_NEON && c->field < KIND_NARROW); }

static inline number *slot(int i) { return (number *)SLOT_AT(&m, i); }
static inline int marks_digits(void) { return c->field < KIND_MULX || (c->field >= KIND_NEON && c->field < KIND_NARROW); }
static inline int at(int element) { return FIELD_AT + element * field_of(c)->unit; }

static inline uint64_t op(enum code code, int n, int d, int a, int b) {
  return code | (uint64_t)n << 8 | (uint64_t)d << 16 | (uint64_t)a << 32 | (uint64_t)b << 48;
}

/* A machine may not count on what the registers held. */
static inline __attribute__((always_inline)) void scramble(void) {
  static uint64_t junk[16] __attribute__((used));
  for (int i = 0; i < 16; i++) junk[i] = random_word();
#define TEN(m, p) m(p##0) m(p##1) m(p##2) m(p##3) m(p##4) m(p##5) m(p##6) m(p##7) m(p##8) m(p##9)
#if defined(__aarch64__)
#define V(i) __asm__ volatile("ldr q" #i ", [%0]" : : "r"(junk + i % 7) : "v" #i);
#define Z(i) __asm__ volatile(".arch_extension sve\n\tindex z" #i ".d, %0, %0" : : "r"(junk[i % 8]) : "v" #i);
#define P(i) __asm__ volatile(".arch_extension sve\n\tldr p" #i ", [%0]" : : "r"(junk + i % 4));
  TEN(V, ) TEN(V, 1) TEN(V, 2) V(30) V(31)
  if (all & FASTP_SVE2) { TEN(Z, ) TEN(Z, 1) TEN(Z, 2) Z(30) Z(31) TEN(P, ) P(10) P(11) P(12) P(13) P(14) P(15) }
#undef P
#elif defined(__x86_64__) && !defined(__AVX__)
#define Y(i) __asm__ volatile("vmovdqu (%0), %%ymm" #i : : "r"(junk + i % 5) : "xmm" #i);
#define W(i) __asm__ volatile("vmovdqu64 (%0), %%zmm" #i : : "r"(junk + i % 9) : "xmm" #i);
#define Z(i) __asm__ volatile("vmovdqu64 (%0), %%zmm" #i : : "r"(junk + i % 9));
#define K(i) __asm__ volatile("kmovq (%0), %%k" #i : : "r"(junk + i));
  if (c->field < KIND_MULX) return;
  if (all & FASTP_IFMA) { /* a load of ymm would clear the upper half */
    TEN(W, ) W(10) W(11) W(12) W(13) W(14) W(15)
    Z(16) Z(17) Z(18) Z(19) TEN(Z, 2) Z(30) Z(31) K(0) K(1) K(2) K(3) K(4) K(5) K(6) K(7)
  } else {
    TEN(Y, ) Y(10) Y(11) Y(12) Y(13) Y(14) Y(15)
  }
#endif
}

/* run_ops runs up to 15 words as a program. The bits at CPU, MODE and PACE vary, since machines take other paths by them. */
static inline int run_ops(int count, const uint64_t *ops, const uint64_t *tables, const uint8_t *in, uint8_t *out) {
  uint64_t program[16] = {END};
  memcpy(program, ops, 8 * (size_t)count);
  m.w[CPU] = before.w[CPU] = random_word() & all;
  m.w[MODE] = before.w[MODE] = m.w[CPU];
  m.w[PACE] = before.w[PACE] = random_word() & (PACED | WIDE | SPACED | PAIRED | WIDE_PAIR); /* not COLD */
  scramble();
  return field_of(c)->run(program, m.w, tables, in, in ? in + 72 : 0, out);
}
#define RUN_WITH(tables, in, out, ...)                                                                                 \
  run_ops(sizeof((uint64_t[]){__VA_ARGS__}) / 8, (uint64_t[]){__VA_ARGS__}, tables, in, out)
#define RUN(...) RUN_WITH(0, 0, 0, __VA_ARGS__)

/* unchanged fails if a word differs from before, apart from the scratch, the slots from the given one on, and the words
 * marked in may. */
static inline void unchanged(int from_slot, const char *may, const char *what) {
  for (int i = 0; i < MEMORY; i++) {
    int spare = i < SLOT * WORK && i % SLOT == 9; /* numbers have nine words */
    int free = (i >= SLOT * from_slot && i < DIGITS_AT && !spare) || (i >= SCRATCH_AT && i < FIELD_AT) || (may && may[i]);
    if (!free && m.w[i] != before.w[i]) FAIL("%s changed word %d", what, i);
  }
}

static void test(int steps);

int main(int argc, char **argv) {
  seed = argc > 1 ? strtoull(argv[1], 0, 10) : (uint64_t)time(0);
  if (!seed) return puts("the seed 0 gives only zeros"), 2;
  int steps = argc > 2 ? atoi(argv[2]) : 2000;
  all = fastp_cpu();
  unsigned cpu[CHOICES];
  int count = choices(cpu);
  printf("seed %llu\n", (unsigned long long)seed);
  for (int bits = 384; bits <= 521; bits += 137)
    for (int i = 0; i < count; i++) {
      fastp_init(&storage, &work, bits, cpu[i]);
      for (int j = 0; j < MEMORY; j++) m.w[j] = random_word();
      memcpy(m.w, c->constants, sizeof c->constants);
      test(steps);
      printf("%s (%u), P-%d: ok\n", field_of(c)->name, cpu[i], bits);
    }
  return 0;
}
