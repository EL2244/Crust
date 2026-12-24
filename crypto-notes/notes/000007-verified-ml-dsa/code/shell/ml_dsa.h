/* ML-DSA-44, -65 and -87 (FIPS 204). N stands for the set. Functions return 0 on success and -1 on failure; then signatures and secret keys
   are zero and public keys are filled with 0x55, since a public key of zeros accepts forgeries. Without coins from the kernel the process aborts.
   A call may overwrite 32 KiB of stack (on the generated C 128 KiB, at 87 160 KiB). It fails near the end of a thread's stack, without
   memory, or if signals cannot be blocked; verify then fails on a valid signature too.
   The rules for callers are in ../README.md.

   keygen            Algorithm 1. The seed is written to seed unless that is null; it is as secret as sk, also after a failure.
   keygen_from_seed  Algorithm 6, for a stored seed of this set.
   sign              Algorithm 2. The context has at most 255 bytes, the message fewer than 2^31 - 257.
   sign_mu           The same on mu = H(H(pk, 64) || M', 64), formed by the caller.
   verify            Algorithm 3: 0 if the signature is valid. */
#ifndef ML_DSA_H
#define ML_DSA_H
#include <stddef.h>
#include <stdint.h>
/* DETERMINISTIC: rnd is zero. QUICK: early abort; the time of a rejected attempt shows c~ and the first test that failed. */
enum { MLDSA_DETERMINISTIC = 1, MLDSA_QUICK = 2 };
#define MLDSA_API __attribute__((warn_unused_result)) int
#define MLDSA_SET(N, PK, SK, SIG)                                                                                                       \
  enum { MLDSA##N##_PK = PK, MLDSA##N##_SK = SK, MLDSA##N##_SIG = SIG };                                                                \
  MLDSA_API mldsa##N##_keygen(uint8_t pk[PK], uint8_t sk[SK], uint8_t *seed);                                                           \
  MLDSA_API mldsa##N##_keygen_from_seed(uint8_t pk[PK], uint8_t sk[SK], const uint8_t seed[32]);                                        \
  MLDSA_API mldsa##N##_sign(uint8_t sig[SIG], const uint8_t *m, size_t mlen, const uint8_t *ctx, size_t ctxlen, const uint8_t sk[SK],   \
                            unsigned flags);                                                                                            \
  MLDSA_API mldsa##N##_sign_mu(uint8_t sig[SIG], const uint8_t mu[64], const uint8_t sk[SK], unsigned flags);                           \
  MLDSA_API mldsa##N##_verify(const uint8_t *sig, size_t siglen, const uint8_t *m, size_t mlen, const uint8_t *ctx, size_t ctxlen,      \
                              const uint8_t pk[PK]);
MLDSA_SET(44, 1312, 2560, 2420)
MLDSA_SET(65, 1952, 4032, 3309)
MLDSA_SET(87, 2592, 4896, 4627)
#endif
