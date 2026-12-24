/* NSS's freebl layer (blapi.h, a private export): the code under PK11, without PKCS #11 sessions and objects. */
#define USE_UTIL_DIRECTLY
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "blapi.h"
#include "secoid.h"
#include "secitem.h"
typedef const uint8_t *B;
static const uint8_t zero[32];
#define IT(p, n) {siBuffer, (unsigned char *)(p), (unsigned)(n)}
static int cpu(void) {
#ifdef __AVX2__
  if (!__builtin_cpu_supports("avx2") || !__builtin_cpu_supports("bmi2"))
    return 0;
#endif
  return 1;
}
int plug_ok(void) {
  if (!cpu())
    return 0;
  if (SECOID_Init() || BL_Init() || RNG_RNGInit())
    return 0;
  RNG_SystemInfoForRNG();
  return 1;
}
int sign_expands_each_call = 1;
static void *cpy(B p, size_t n) {
  void *h = malloc(n);
  memcpy(h, p, n);
  return h;
}

typedef struct {
  MLDSAPrivateKey k;
  MLDSAPublicKey p;
} DK;
static int dsasign(MLDSAPrivateKey *k, B m, size_t ml, B c, size_t cl, B rnd, uint8_t *o, size_t sl) {
  if (memcmp(rnd, zero, 32))
    return -1; /* rnd = 0 is the deterministic variant */
  MLDSAContext *x;
  SECItem cx = IT(c, cl), d = IT(m, ml), s = IT(o, sl);
  if (MLDSA_SignInit(k, CKH_DETERMINISTIC_REQUIRED, &cx, &x))
    return 0;
  int r = !MLDSA_SignUpdate(x, &d) && !MLDSA_SignFinal(x, &s);
  MLDSA_DestroyContext(x);
  return r;
}
#define DSA(S, PK, SK, SG)                                                                                             \
  void *fromseed##S(B s) {                                                                                             \
    DK *h = malloc(sizeof *h);                                                                                         \
    SECItem i = IT(s, 32);                                                                                             \
    if (MLDSA_NewKey(CKP_ML_DSA_##S, &i, &h->k, &h->p)) {                                                              \
      free(h);                                                                                                         \
      return 0;                                                                                                        \
    }                                                                                                                  \
    return h;                                                                                                          \
  }                                                                                                                    \
  void *import##S(B sk, size_t n) {                                                                                    \
    if (n != SK)                                                                                                       \
      return 0;                                                                                                        \
    DK *h = malloc(sizeof *h);                                                                                         \
    h->k.paramSet = CKP_ML_DSA_##S;                                                                                    \
    memcpy(h->k.keyVal, sk, n);                                                                                        \
    h->k.keyValLen = n;                                                                                                \
    h->k.seedLen = 0;                                                                                                  \
    return h;                                                                                                          \
  }                                                                                                                    \
  void free##S(void *h) { PORT_ZFree(h, sizeof(MLDSAPrivateKey)); }                                                    \
  void pkof##S(void *h, uint8_t *o) { memcpy(o, ((DK *)h)->p.keyVal, PK); }                                            \
  int keygen##S(B s, uint8_t *pk, uint8_t *sk) {                                                                       \
    DK *h = fromseed##S(s);                                                                                            \
    if (!h)                                                                                                            \
      return 0;                                                                                                        \
    memcpy(pk, h->p.keyVal, PK);                                                                                       \
    memcpy(sk, h->k.keyVal, SK);                                                                                       \
    free##S(h);                                                                                                        \
    return 1;                                                                                                          \
  }                                                                                                                    \
  int sign##S(void *h, B m, size_t ml, B c, size_t cl, B rnd, uint8_t *o) {                                            \
    return dsasign(h, m, ml, c, cl, rnd, o, SG);                                                                       \
  }                                                                                                                    \
  int sign1##S(B sk, size_t n, B m, size_t ml, B c, size_t cl, B rnd, uint8_t *o) {                                    \
    if (n != SK)                                                                                                       \
      return 0;                                                                                                        \
    MLDSAPrivateKey k;                                                                                                 \
    k.paramSet = CKP_ML_DSA_##S;                                                                                       \
    memcpy(k.keyVal, sk, n);                                                                                           \
    k.keyValLen = n;                                                                                                   \
    k.seedLen = 0;                                                                                                     \
    int r = dsasign(&k, m, ml, c, cl, rnd, o, SG);                                                                     \
    PORT_SafeZero(k.keyVal, SK);                                                                                       \
    return r;                                                                                                          \
  }                                                                                                                    \
  int verify##S(B p, size_t pl, B m, size_t ml, B c, size_t cl, B sg, size_t sl) {                                     \
    if (pl != PK)                                                                                                      \
      return 0;                                                                                                        \
    MLDSAPublicKey k;                                                                                                  \
    k.paramSet = CKP_ML_DSA_##S;                                                                                       \
    memcpy(k.keyVal, p, pl);                                                                                           \
    k.keyValLen = pl;                                                                                                  \
    MLDSAContext *x;                                                                                                   \
    SECItem cx = IT(c, cl), d = IT(m, ml), s = IT(sg, sl);                                                             \
    if (MLDSA_VerifyInit(&k, &cx, &x))                                                                                 \
      return 0;                                                                                                        \
    int r = !MLDSA_VerifyUpdate(x, &d) && !MLDSA_VerifyFinal(x, &s);                                                   \
    MLDSA_DestroyContext(x);                                                                                           \
    return r;                                                                                                          \
  }
DSA(44, 1312, 2560, 2420)
DSA(65, 1952, 4032, 3309) DSA(87, 2592, 4896, 4627)

#define KEM(K, EK, DKL, CT)                                                                                            \
  int kem_keygen##K(B s, uint8_t *ek, uint8_t *dk) {                                                                   \
    SECItem i = IT(s, 64), a = IT(dk, DKL), b = IT(ek, EK);                                                            \
    return !Kyber_NewKey(params_ml_kem##K, &i, &a, &b);                                                                \
  }                                                                                                                    \
  int kem_enc1##K(B ek, size_t n, B m, uint8_t *ct, uint8_t *ss) {                                                     \
    SECItem i = IT(m, 32), p = IT(ek, n), c = IT(ct, CT), s = IT(ss, 32);                                              \
    return !Kyber_Encapsulate(params_ml_kem##K##_test_mode, &i, &p, &c, &s);                                           \
  } /* the mode that takes m */                                                                                        \
  int kem_dec1##K(B dk, size_t n, B ct, size_t cl, uint8_t *ss) {                                                      \
    SECItem k = IT(dk, n), c = IT(ct, cl), s = IT(ss, 32);                                                             \
    return !Kyber_Decapsulate(params_ml_kem##K, &k, &c, &s);                                                           \
  }                                                                                                                    \
  void *kem_ek##K(B p, size_t n) { return n == EK ? cpy(p, n) : 0; }                                                   \
  void kem_ekfree##K(void *h) { free(h); }                                                                             \
  int kem_enc##K(void *h, B m, uint8_t *ct, uint8_t *ss) { return kem_enc1##K(h, EK, m, ct, ss); }                     \
  void *kem_dk##K(B p, size_t n) { return n == DKL ? cpy(p, n) : 0; }                                                  \
  void kem_dkfree##K(void *h) { PORT_ZFree(h, DKL); }                                                                  \
  int kem_dec##K(void *h, B ct, size_t cl, uint8_t *ss) { return kem_dec1##K(h, DKL, ct, cl, ss); }                    \
  int kem_kgdec##K(B s, uint8_t *ek, B ct, size_t cl, uint8_t *ss) {                                                   \
    uint8_t dk[DKL];                                                                                                   \
    int r = kem_keygen##K(s, ek, dk) && kem_dec1##K(dk, DKL, ct, cl, ss);                                              \
    PORT_SafeZero(dk, DKL);                                                                                            \
    return r;                                                                                                          \
  }
    KEM(768, 1184, 2400, 1088) KEM(1024, 1568, 3168, 1568)
