/* The fields for AVX2, which multiplies the low 32 bits of two words (chapter 10). An element has signed limbs, two in
 * a word: word j·CAPACITY + i has the limbs j and j + planes of element i. ADD and SUB carry. Limbs lie in [−u, u],
 * since SCAN and pick negate; products and sums leave them in [−e, u], which gen/follow.go checks. The units read up
 * to three elements more than they are asked for, and write them back unchanged.
 *
 * P-384: x in 16 limbs at the bits 24k, u = 2^24 + 2^18, e = 2^10.
 * P-521: x in 18 limbs at the bits 29k, u = e = 2^28 + 2^8. */
#include "machine.h"
#ifdef FASTP_X86

static uint64_t halves(uint64_t low, uint64_t high) { return (uint32_t)low | high << 32; }

/* table lays public points out one after the other. For secret ones 32 bytes hold a low limb of four entries, then a
 * high one; a word is written in halves, by two entries. */
static inline void table(int planes, const uint64_t *memory, vec x, vec n, uint64_t *t, int first, int secret) {
  for (int i = 0, at = first; i < x.n; i++, at++)
    for (int k = 0; k < 2 * planes; k++) {
      uint64_t w = memory[FIELD_AT + k % planes * CAPACITY + (k < planes ? x.at : n.at) + i];
      if (!secret) {
        t[2 * planes * at + k] = w;
      } else {
        uint64_t *low = t + 4 * (at / 4 * 2 * planes + k) + at % 4 / 2, *high = low + 2;
        *low = at % 2 ? halves(*low, w) : halves(w, *low >> 32);
        *high = at % 2 ? halves(*high, w >> 32) : halves(w >> 32, *high >> 32);
      }
    }
}

static inline void pick(int planes, uint64_t *memory, vec x, vec n, const uint64_t *t, int size, int first) {
  for (int i = 0; i < x.n; i++) {
    const uint64_t *e = t + 2 * planes * (digit(memory, first + i) >> 1 & (size - 1));
    uint64_t sign = -(digit(memory, first + i) & 1);
    for (int k = 0; k < planes; k++) {
      uint64_t flipped = e[planes + k] ^ sign;
      memory[FIELD_AT + k * CAPACITY + x.at + i] = e[k];
      memory[FIELD_AT + k * CAPACITY + n.at + i] = halves(flipped - sign, (flipped >> 32) - sign);
    }
  }
}

#define FIELD(bits, planes)                                                                               \
  static void table##bits(uint64_t *memory, vec x, vec n, uint64_t *t, int first, int size, int secret) { \
    (void)size;                                                                                           \
    table(planes, memory, x, n, t, first, secret);                                                        \
  }                                                                                                       \
  static void pick##bits(uint64_t *memory, vec x, vec n, const uint64_t *t, int size, int first) {        \
    pick(planes, memory, x, n, t, size, first);                                                           \
  }                                                                                                       \
  machine fastp_run_avx2##bits;                                                                           \
  const field fastp_avx2##bits = {"avx2", IF_AVX2(IF_ASM##bits(fastp_run_avx2##bits)), 1, 2 * planes, 4, STEP, \
      table##bits, pick##bits};
FIELD(384, 8)
FIELD(521, 9)
#endif
