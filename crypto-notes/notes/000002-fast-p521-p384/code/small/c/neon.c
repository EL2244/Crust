/* The fields neon and sve of asm/machine_aarch64.S; words384 has the elements of p384.c. The C here writes and picks
 * entries of tables, and sees no key or nonce. Elements are signed limbs: two in a word for neon on P-521
 * (gen/neon521.go), else one (gen/sve.go). */
#include "machine.h"
#include <string.h>
#ifdef FASTP_ARM

machine fastp_run_neon384, fastp_run_neon521, fastp_run_sve384, fastp_run_sve521;

/* Public entries lie one after the other. Secret ones are all x, then all n, in groups of eight: half j of entry i of a
 * group is its half 8j + i. */
static void table(int words, const uint64_t *memory, vec x, vec n, uint64_t *t, int first, int size, int secret) {
  for (int i = 0; i < 2 * x.n; i++) {
    const uint64_t *e = memory + FIELD_AT + words * ((i % 2 ? n.at : x.at) + i / 2);
    int at = first + i / 2, half = i % 2 * words;
    for (int j = 0; j < words && !secret; j++) t[2 * words * at + half + j] = e[j];
    for (int j = 0; j < 2 * words && secret; j++) {
      uint64_t *to = t + half * size + at / 8 * 8 * words + 4 * j + at % 8 / 2, h = e[j / 2] >> j % 2 * 32;
      *to = at % 2 ? (uint32_t)*to | h << 32 : (uint32_t)h | *to >> 32 << 32;
    }
  }
}
void fastp_table384w(uint64_t *memory, vec x, vec n, uint64_t *t, int first, int size, int secret) {
  table(6, memory, x, n, t, first, size, secret);
}
static void table384(uint64_t *memory, vec x, vec n, uint64_t *t, int first, int size, int secret) {
  table(8, memory, x, n, t, first, size, secret);
}
static void table521(uint64_t *memory, vec x, vec n, uint64_t *t, int first, int size, int secret) {
  table(9, memory, x, n, t, first, size, secret);
}

/* negated returns −x if sign is all ones, and x if it is zero. */
static uint64_t negated(uint64_t x, uint64_t sign) { return (x ^ sign) - sign; }

/* A word has two limbs if halves, and else one. */
static void pick(int words, int halves, uint64_t *memory, vec x, vec n, const uint64_t *t, int size, int first) {
  for (int i = 0; i < x.n; i++) {
    const uint64_t *e = t + 2 * words * (digit(memory, first + i) >> 1 & (size - 1));
    uint64_t sign = -(digit(memory, first + i) & 1), *to = memory + FIELD_AT + words * (n.at + i);
    memcpy(memory + FIELD_AT + words * (x.at + i), e, 8 * (size_t)words);
    for (int j = 0; j < words; j++) {
      uint64_t w = e[words + j];
      to[j] = halves ? (uint32_t)negated(w, sign) | negated(w >> 32, sign) << 32 : negated(w, sign);
    }
  }
}
static void pick521(uint64_t *memory, vec x, vec n, const uint64_t *t, int size, int first) {
  pick(9, 1, memory, x, n, t, size, first);
}
static void pick384s(uint64_t *memory, vec x, vec n, const uint64_t *t, int size, int first) {
  pick(8, 0, memory, x, n, t, size, first);
}
static void pick521s(uint64_t *memory, vec x, vec n, const uint64_t *t, int size, int first) {
  pick(9, 0, memory, x, n, t, size, first);
}

const field fastp_sve384 = {"sve", IF_SVE(fastp_run_sve384), 8, 16, 8, LESS, table384, pick384s};
const field fastp_sve521 = {"sve", IF_SVE(fastp_run_sve521), 9, 18, 8, MINUS, table521, pick521s};
const field fastp_neon384 = {"neon", fastp_run_neon384, 8, 16, 8, LESS, table384, pick384s};
const field fastp_neon521 = {"neon", fastp_run_neon521, 9, 18, 8, MINUS, table521, pick521};
#endif
