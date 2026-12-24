/* formosa-libjade: the committed assembly, by its exported functions */
#include "../bytes_plug.h"
#include "mldsa44.h"
#include "mldsa65.h"
#include "mldsa87.h"
#include "mlkem1024.h"
#include "mlkem512.h"
#include "mlkem768.h"
#define J(k, f) jade_kem_mlkem_mlkem##k##_amd64_avx2_##f
#define K(k)                                                                                                           \
  static int kem_kg##k(uint8_t *ek, uint8_t *dk, B s) { return J(k, keypair_derand)(ek, dk, s); }                      \
  static int kem_en##k(uint8_t *ct, uint8_t *ss, B ek, B m) { return J(k, enc_derand)(ct, ss, ek, m); }                \
  static int kem_de##k(uint8_t *ss, B ct, B dk) { return J(k, dec)(ss, ct, dk); }
#define S(s)                                                                                                           \
  static int dsa_kg##s(uint8_t *pk, uint8_t *sk, B seed) {                                                             \
    ml_dsa_##s##_keygen(pk, sk, seed);                                                                                 \
    return 0;                                                                                                          \
  }                                                                                                                    \
  static int dsa_sg##s(uint8_t *sig, B m, size_t ml, B c, size_t cl, B r, B sk) {                                      \
    uint64_t x[2] = {(uint64_t)c, cl};                                                                                             \
    return ml_dsa_##s##_sign(sig, sk, x, (uint64_t)m, ml, r);                                                                           \
  }                                                                                                                    \
  static int dsa_vf##s(B sig, size_t sl, B m, size_t ml, B c, size_t cl, B pk) {                                       \
    uint64_t x[2] = {(uint64_t)c, cl};                                                                                                   \
    (void)sl;                                                                                                          \
    return ml_dsa_##s##_verify(pk, x, (uint64_t)m, ml, sig);                                                                         \
  }
K(512) K(768) K(1024) KEM_ALL
S(44) S(65) S(87) DSA_ALL
int plug_ok(void) { return __builtin_cpu_supports("avx2") && __builtin_cpu_supports("bmi2") && __builtin_cpu_supports("popcnt"); }
