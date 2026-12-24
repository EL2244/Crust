/* The field for AVX-512 IFMA, which multiplies the low 52 bits of two words (chapter 10). Limb k of element i is word
 * k·CAPACITY + i. The units read up to three elements more than they are asked for.
 *
 * P-521: limbs of w = 48 (k < 4) or 47 bits, with limb k + 7 mod 11 above limb k (gen/ifma521.go), are at most
 * 2^(w+1) − 2, those of products and sums at most 2^w + 2^13.
 * P-384: limbs of 48 bits stay below 3·2^48, those of products and sums are at most 9·2^45, and those of the X that STEP
 * leaves at most 18·2^45. From these gen/graph.go checks the ranges in MUL, ADD, SUB, TWICE and STEP;
 * four rest on arguments (calls of argued in gen/). */
#include "machine.h"
#ifdef FASTP_X86

/* table lays public points out one after the other, and secret ones in groups of eight, limb by limb. An entry holds
 * the limbs as a product or a sum left them. */
static inline void table(int limbs, uint64_t *memory, vec x, vec n, uint64_t *t, int first, int secret) {
  for (int i = 0, at = first, step = secret ? 8 : 1; i < x.n; i++, at++) {
    uint64_t *to = t + (secret ? at / 8 * 16 * limbs + at % 8 : at * 2 * limbs);
    UNROLL for (int k = 0; k < limbs; k++) {
      to[k * step] = memory[FIELD_AT + k * CAPACITY + x.at + i];
      to[(limbs + k) * step] = memory[FIELD_AT + k * CAPACITY + n.at + i];
    }
  }
}

/* bias is the multiple of p from which SCAN subtracts, too: negation in gen/ifma.go. */
static inline void pick(int limbs, const uint64_t *bias, uint64_t *memory, vec x, vec n, const uint64_t *t,
    int size, int first) {
  for (int i = 0; i < x.n; i++) {
    const uint64_t *e = t + 2 * limbs * (digit(memory, first + i) >> 1 & (size - 1)),
        sign = -(uint64_t)(digit(memory, first + i) & 1);
    UNROLL for (int k = 0; k < limbs; k++) {
      memory[FIELD_AT + k * CAPACITY + x.at + i] = e[k];
      memory[FIELD_AT + k * CAPACITY + n.at + i] = (e[limbs + k] ^ sign) + ((bias[k] + 1) & sign);
    }
  }
}

/* 3p, where each limb but the last has borrowed 2·2^48 from the next, and 2p. */
static const uint64_t bias384[] = {0x20002fffffffd, 0x1fffffffffffe, 0x2fffcfffffffb, 0x2fffffffffffd,
    0x2fffffffffffd, 0x2fffffffffffd, 0x2fffffffffffd, 0x2fffffffffffd};
static const uint64_t bias521[] = {0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0xfffffffffffe,
    0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe};

#define FIELD(bits, limbs)                                                                                     \
  static void table##bits(uint64_t *memory, vec x, vec n, uint64_t *t, int first, int size, int secret) {      \
    (void)size;                                                                                                \
    table(limbs, memory, x, n, t, first, secret);                                                              \
  }                                                                                                            \
  static void pick##bits(uint64_t *memory, vec x, vec n, const uint64_t *t, int size, int first) {             \
    pick(limbs, bias##bits, memory, x, n, t, size, first);                                                     \
  }                                                                                                            \
  machine fastp_run_ifma##bits;                                                                                \
  const field fastp_ifma##bits = {"ifma", IF_IFMA(IF_ASM##bits(fastp_run_ifma##bits)), 1, 2 * limbs, 8, CHORDBY,  \
      table##bits, pick##bits};                                                                                \
  machine fastp_run_ifma128##bits;                                                                             \
  const field fastp_narrow##bits = {"ifma128", IF_IFMA(IF_ASM##bits(fastp_run_ifma128##bits)), 1, 2 * limbs, 8, \
      CHORDBY, table##bits, pick##bits};
FIELD(384, 8)
FIELD(521, 11)
#endif
