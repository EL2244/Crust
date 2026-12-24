#include <oqs/oqs.h>
#include "../bytes_plug.h"
static B next_random; /* handed to the library by its public hook */
static void given(uint8_t *o, size_t n) { memcpy(o, next_random, n); }
__attribute__((constructor)) static void init(void) {
  OQS_init();
  OQS_randombytes_custom_algorithm(given);
}
#define K(k)                                                                                                           \
  static int kem_kg##k(uint8_t *ek, uint8_t *dk, B s) { return OQS_KEM_ml_kem_##k##_keypair_derand(ek, dk, s); }       \
  static int kem_en##k(uint8_t *ct, uint8_t *ss, B ek, B m) {                                                          \
    return OQS_KEM_ml_kem_##k##_encaps_derand(ct, ss, ek, m);                                                          \
  }                                                                                                                    \
  static int kem_de##k(uint8_t *ss, B ct, B dk) { return OQS_KEM_ml_kem_##k##_decaps(ss, ct, dk); }
#define S(s)                                                                                                           \
  static int dsa_kg##s(uint8_t *pk, uint8_t *sk, B seed) {                                                             \
    next_random = seed;                                                                                                \
    return OQS_SIG_ml_dsa_##s##_keypair(pk, sk);                                                                       \
  }                                                                                                                    \
  static int dsa_sg##s(uint8_t *sig, B m, size_t ml, B c, size_t cl, B r, B sk) {                                      \
    size_t n;                                                                                                          \
    next_random = r;                                                                                                   \
    return OQS_SIG_ml_dsa_##s##_sign_with_ctx_str(sig, &n, m, ml, c, cl, sk);                                          \
  }                                                                                                                    \
  static int dsa_vf##s(B sig, size_t sl, B m, size_t ml, B c, size_t cl, B pk) {                                       \
    return OQS_SIG_ml_dsa_##s##_verify_with_ctx_str(m, ml, sig, sl, c, cl, pk);                                        \
  }
#ifndef ONLY_DSA
K(512)
K(768) K(1024) KEM_ALL
#endif
#ifndef ONLY_KEM
    S(44) S(65) S(87) DSA_ALL
#endif
