/* A null pointer with length 0 gives the result for the empty string. */
#include "vectors.h"
static long bad;
#define CHECK(c) (void)((c) || (bad++, printf("FAIL cpu %u: %s\n", cpu, #c)))

#define DSA(N)                                                                                                        \
  static void dsa##N(unsigned cpu) {                                                                                  \
    static uint8_t pk[FASTPQ_MLDSA##N##_PK], sk[FASTPQ_MLDSA##N##_SK], sig[FASTPQ_MLDSA##N##_SIG], want[sizeof sig], seed[32]; \
    static fastpq_mldsa##N##_signer s;                                                                                \
    static fastpq_mldsa##N##_verifier v;                                                                              \
    CHECK(fastpq_mldsa##N##_keygen(cpu, pk, sk, seed));                                                               \
    CHECK(fastpq_mldsa##N##_prepare_sk(cpu, &s, sk) && fastpq_mldsa##N##_prepare_pk(cpu, &v, pk));                    \
    for (size_t n = 0; n < 2; n++)                                                                                    \
      for (size_t cn = 0; cn < 2; cn++) {                                                                             \
        const uint8_t *m = n ? seed : 0, *c = cn ? seed : 0;                                                          \
        CHECK(fastpq_mldsa##N##_sign(cpu, want, sk, seed, n, seed, cn, seed));                                        \
        CHECK(fastpq_mldsa##N##_sign(cpu, sig, sk, m, n, c, cn, seed) && !memcmp(sig, want, sizeof sig));             \
        CHECK(fastpq_mldsa##N##_sign_prepared(sig, &s, m, n, c, cn, seed) && !memcmp(sig, want, sizeof sig));         \
        CHECK(fastpq_mldsa##N##_verify(cpu, pk, sig, m, n, c, cn) && fastpq_mldsa##N##_verify_prepared(&v, sig, m, n, c, cn)); \
      }                                                                                                               \
  }
DSA(44) DSA(65) DSA(87)

static void hashes(unsigned cpu) {
  static const uint8_t shake256[4] = {0x46, 0xb9, 0xdd, 0x2b};
  uint8_t tr[64] = {1}, mu[64], want[64];
  fastpq_sha3 h;
  CHECK(fastpq_mldsa_mu(cpu, mu, tr, 0, 0, 0, 0, 0) && fastpq_mldsa_mu(cpu, want, tr, 0, tr, 0, tr, 0) && !memcmp(mu, want, 64));
  fastpq_shake256_init(cpu, &h), fastpq_sha3_absorb(&h, 0, 0), fastpq_sha3_squeeze(&h, 0, 0), fastpq_sha3_squeeze(&h, mu, 4);
  CHECK(!memcmp(mu, shake256, 4));
}

int main(void) {
  unsigned cpu[16];
  (void)run_files;
  for (int i = targets(cpu); i-- > 0;)
    dsa44(cpu[i]), dsa65(cpu[i]), dsa87(cpu[i]), hashes(cpu[i]);
  printf("%ld failures\n", bad);
  return bad != 0;
}
