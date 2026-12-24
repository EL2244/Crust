/* The reference is AWS-LC, below its EVP layer so that keys reach the algorithms as they are, or the portable target.
 * Every result is added to the digest of the results. Functions return 1 on success. */
static fastpq_sha3 results;
static int result(int ok, const uint8_t *a, size_t n, const uint8_t *b, size_t m) {
  fastpq_sha3_absorb(&results, (uint8_t[]){(uint8_t)ok}, 1);
  if (ok)
    fastpq_sha3_absorb(&results, a, n), fastpq_sha3_absorb(&results, b, m);
  return ok;
}
static void (*const starts[])(unsigned, fastpq_sha3 *) = {fastpq_sha3_224_init, fastpq_sha3_256_init, fastpq_sha3_384_init,
                                                          fastpq_sha3_512_init, fastpq_shake128_init, fastpq_shake256_init};
enum { SHA3_256 = 1, SHAKE128 = 4, SHAKE256 };
typedef const uint8_t *in;
typedef uint8_t *out;

#ifdef AWSLC
#include <openssl/digest.h>
#include "crypto/fipsmodule/ml_dsa/ml_dsa.h"
#include "crypto/fipsmodule/ml_kem/ml_kem.h"
#define SIZE(n) &(size_t){n}
static void hash(int kind, out o, size_t n, in a, size_t an, in b, size_t bn) {
  const EVP_MD *(*const md[])(void) = {EVP_sha3_224, EVP_sha3_256, EVP_sha3_384, EVP_sha3_512, EVP_shake128, EVP_shake256};
  EVP_MD_CTX *h = EVP_MD_CTX_new();
  if (!EVP_DigestInit_ex(h, md[kind](), 0) || !EVP_DigestUpdate(h, a, an) || !EVP_DigestUpdate(h, b, bn) ||
      !(kind < SHAKE128 ? EVP_DigestFinal_ex(h, o, 0) : EVP_DigestFinalXOF(h, o, n)))
    abort();
  EVP_MD_CTX_free(h);
}
#define KEM_KEYGEN(N, ek, dk, seed) ml_kem_##N##_keypair_deterministic(ek, SIZE(EK), dk, SIZE(DK), seed)
#define KEM_ENCAPS(N, ct, key, ek, m) result(ml_kem_##N##_encapsulate_deterministic(ct, SIZE(CT), key, SIZE(32), ek, m) == 0, ct, CT, key, 32)
#define KEM_DECAPS(N, key, ct, dk) result(ml_kem_##N##_decapsulate(key, SIZE(32), ct, dk) == 0, key, 32, 0, 0)
#define DSA_KEYGEN(N, pk, sk, seed) ml_dsa_##N##_keypair_internal(pk, sk, seed)
#define DSA_SIGN(N, sig, sk, mu, rnd) (ml_dsa_extmu_##N##_sign_internal(sk, sig, SIZE(SIG), mu, 64, 0, 0, rnd) == 1)
#define DSA_VERIFY(N, pk, sig, mu) result(ml_dsa_extmu_##N##_verify_internal(pk, sig, SIG, mu, 64, 0, 0) == 1, 0, 0, 0, 0)
#else
static void hash(int kind, out o, size_t n, in a, size_t an, in b, size_t bn) {
  fastpq_sha3 h;
  starts[kind](0, &h), fastpq_sha3_absorb(&h, a, an), fastpq_sha3_absorb(&h, b, bn), fastpq_sha3_squeeze(&h, o, n);
}
#define KEM_KEYGEN(N, ek, dk, seed) fastpq_mlkem##N##_keygen(0, ek, dk, seed)
#define KEM_ENCAPS(N, ct, key, ek, m) result(fastpq_mlkem##N##_encaps(0, ct, key, ek, m), ct, CT, key, 32)
#define KEM_DECAPS(N, key, ct, dk) result(fastpq_mlkem##N##_decaps(0, key, ct, dk), key, 32, 0, 0)
#define DSA_KEYGEN(N, pk, sk, seed) fastpq_mldsa##N##_keygen(0, pk, sk, seed)
#define DSA_SIGN(N, sig, sk, mu, rnd) fastpq_mldsa##N##_sign_mu(0, sig, sk, mu, rnd)
#define DSA_VERIFY(N, pk, sig, mu) result(fastpq_mldsa##N##_verify_mu(0, pk, sig, mu), 0, 0, 0, 0)
#endif
