/* ML-DSA at the limits of four blocks for a polynomial of s, two blocks for SampleInBall in signing, and 1,024 attempts.
 * Since no known input reaches the first two, or the last with a generated key, the test overwrites the values that the
 * library marks as public. A key with each coefficient of t0 at a random end of its range reaches the last for some inputs,
 * with nothing overwritten. */
#include <stdio.h>
#include "calls.h"
#include "undo.h"

static enum { HONEST, SHORT, DRY, REFUSED, EXTREME } mode;
static uint64_t dry[25]; /* a state whose next block has only bytes that SampleInBall refuses */
static int entry, blocks, attempts, bad;
static unsigned target;
void fastpq_made_public(const void *p, size_t n) {
  size_t *count = (size_t *)p;
  uint64_t *word = (uint64_t *)p;
  attempts += n == 136;
  if (n == 136 && mode == DRY) { /* the state lies before its first block (neon) or after it, with its words evenly spaced */
    long way = (target & 255) == FASTPQ_NEON ? -1 : 1, at = 21 * way, step = 1;
    for (; word[at] != word[0]; at += way) {}
    for (; word[at + step] != word[1]; step++) {}
    for (int i = 0; i < 25; i++) word[at + i * step] = dry[i];
    memset(word, 255, 136);
  }
  if (n == sizeof *count && mode == SHORT && entry == 0)
    *count = *count < 256 ? *count : 255, entry -= ++blocks == 4;
  else if (n == sizeof *count && mode == SHORT)
    entry -= *count == 256;
  else if (n == sizeof *count && mode == REFUSED && attempts)
    *count = 1;
}
static int all(const void *p, size_t n, int byte) {
  while (n--)
    if (((const uint8_t *)p)[n] != byte) return 0;
  return 1;
}
static void extreme(uint8_t *t0, int k) { /* each coefficient has its 13 bits all set or all clear */
  uint8_t side[256];
  fill(side, 256, 0), memset(t0, 0, 416 * k);
  for (int i = 0; i < 13 * 256 * k; i++) t0[i / 8] |= (side[i / 104] >> i / 13 % 8 & 1) << i % 8;
}
#define EXPECT(c) (void)((c) || (bad = 1, printf("FAIL cpu %u set %d: %s\n", cpu, set, #c)))

/* For the inputs of number ROUND, found by counting, the key with extreme t0 has no signature in 1,024 attempts. */
#define LIMITS(N, K, ENTRIES, ROUND)                                                                    \
  static void limits##N(unsigned cpu) {                                                                 \
    enum { set = N };                                                                                   \
    static uint8_t seed[64], pk[PK##N], sk[SK##N + 8], sig[FASTPQ_MLDSA##N##_SIG];                          \
    static fastpq_mldsa##N##_signer key;                                                                \
    for (int n = 0; n < ENTRIES; n++) {                                                                 \
      fill(seed, 64, n), memset(sk, 7, sizeof sk), memset(&key, 7, sizeof key), mode = SHORT;           \
      entry = n, blocks = 0;                                                                            \
      EXPECT(!fastpq_mldsa##N##_keygen(cpu, pk, sk, seed)), EXPECT(blocks == 4), EXPECT(all(sk, SK##N, 0) && all(sk + SK##N, 8, 7)); \
      entry = n, blocks = 0;                                                                            \
      EXPECT(!fastpq_mldsa##N##_keygen_prepared(cpu, pk, &key, seed)), EXPECT(blocks == 4), EXPECT(all(&key, sizeof key, 0)); \
    }                                                                                                   \
    mode = HONEST;                                                                                      \
    EXPECT(fastpq_mldsa##N##_keygen(cpu, pk, sk, seed) && fastpq_mldsa##N##_prepare_sk(cpu, &key, sk)); \
    for (mode = DRY; mode <= EXTREME; mode++) {                                                         \
      if (mode == EXTREME)                                                                              \
        extreme(sk + SK##N - 416 * K, K), fill(seed, 64, ROUND), EXPECT(fastpq_mldsa##N##_prepare_sk(cpu, &key, sk)); \
      memset(sig, 7, sizeof sig), attempts = 0;                                                         \
      EXPECT(!fastpq_mldsa##N##_sign_mu(cpu, sig, sk, seed, seed)), EXPECT(attempts == (mode == DRY ? 1 : 1024)); \
      attempts = 0;                                                                                     \
      EXPECT(!fastpq_mldsa##N##_sign_prepared_mu(sig, &key, seed, seed)), EXPECT(attempts == (mode == DRY ? 1 : 1024)); \
      EXPECT(all(sig, sizeof sig, 7));                                                                  \
    }                                                                                                   \
  }
LIMITS(44, 4, 8, 0) LIMITS(65, 6, 11, 4330152) LIMITS(87, 8, 15, 8)

int main(void) {
  unsigned list[8], n = targets(list);
  (void)calls;
  memset(dry, 255, 136), undo(dry);
  for (unsigned t = 0; t < n; t++)
    target = list[t], limits44(list[t]), limits65(list[t]), limits87(list[t]);
  printf("limits on %u targets: %s\n", n, bad ? "failures" : "ok");
  return bad;
}
