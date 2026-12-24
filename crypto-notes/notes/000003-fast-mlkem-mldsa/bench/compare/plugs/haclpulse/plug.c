#include "../bytes_plug.h"
#include "Hacl.h"
#define U(p) ((uint8_t *)(p))
#define K(k)                                                                                                           \
  static int kem_kg##k(uint8_t *ek, uint8_t *dk, B s) { return Hacl_MLKEM##k##_keypair(ek, dk, U(s), U(s) + 32), 0; }  \
  static int kem_en##k(uint8_t *ct, uint8_t *ss, B ek, B m) { return Hacl_MLKEM##k##_enc(ct, ss, U(ek), U(m)), 0; }    \
  static int kem_de##k(uint8_t *ss, B ct, B dk) { return Hacl_MLKEM##k##_dec(ss, U(ct), U(dk)), 0; }
K(512) K(768) K(1024) KEM_ALL
#define S(s)                                                                                                           \
  static int dsa_kg##s(uint8_t *pk, uint8_t *sk, B seed) { return Hacl_MLDSA##s##_keypair(pk, sk, U(seed)), 0; }       \
  static int dsa_sg##s(uint8_t *sig, B m, size_t ml, B c, size_t cl, B r, B sk) {                                      \
    return cl > 255 || !Hacl_MLDSA##s##_sign(sig, U(sk), U(m), ml, U(c), cl, U(r));                                    \
  }                                                                                                                    \
  static int dsa_vf##s(B sig, size_t sl, B m, size_t ml, B c, size_t cl, B pk) {                                       \
    (void)sl;                                                                                                          \
    return cl > 255 || !Hacl_MLDSA##s##_verify(U(pk), U(m), ml, U(c), cl, U(sig));                                     \
  }
S(44) S(65) S(87) DSA_ALL
