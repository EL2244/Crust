/* pq.h over BoringSSL. Scratch objects (static, one thread) are reused between calls; keys are always parsed from the
 * bytes given. */
#include <stdlib.h>
#include <string.h>
#include <openssl/bytestring.h>
#include <openssl/mem.h>
#include <openssl/mldsa.h>
#include <openssl/mlkem.h>
/* not public: only to give the seed of ML-KEM key generation, m and rnd */
#include "crypto/fipsmodule/bcm_interface.h"
using namespace bssl;
typedef const uint8_t *B;

template <class T> static T *mk() { return (T *)malloc(sizeof(T)); }
template <class T> static void wipe(T *k) {
  OPENSSL_cleanse(k, sizeof *k);
  free(k);
}
extern "C" {
/* ML-DSA: private keys come from the seed only, and are held unpacked. */
#define DSA(S)                                                                                                         \
  typedef MLDSA##S##_private_key SK##S;                                                                                \
  typedef MLDSA##S##_public_key PK##S;                                                                                 \
  void *fromseed##S(B s) {                                                                                             \
    SK##S *k = mk<SK##S>();                                                                                            \
    if (MLDSA##S##_private_key_from_seed(k, s, 32))                                                                    \
      return k;                                                                                                        \
    free(k);                                                                                                           \
    return 0;                                                                                                          \
  }                                                                                                                    \
  void free##S(SK##S *k) { wipe(k); }                                                                                  \
  void pkof##S(SK##S *k, uint8_t *o) {                                                                                 \
    static PK##S p;                                                                                                    \
    CBB c;                                                                                                             \
    CBB_init_fixed(&c, o, MLDSA##S##_PUBLIC_KEY_BYTES);                                                                \
    MLDSA##S##_public_from_private(&p, k);                                                                             \
    MLDSA##S##_marshal_public_key(&c, &p);                                                                             \
  }                                                                                                                    \
  int sign##S(SK##S *k, B m, size_t ml, B c, size_t cl, B rnd, uint8_t *o) {                                           \
    if (cl > 255)                                                                                                      \
      return 0;                                                                                                        \
    const uint8_t p[2] = {0, (uint8_t)cl};                                                                             \
    return bcm_success(BCM_mldsa##S##_sign_internal(o, k, m, ml, p, 2, c, cl, rnd));                                   \
  }                                                                                                                    \
  int prepverify##S(PK##S *k, B m, size_t ml, B c, size_t cl, B s, size_t sl) {                                        \
    return MLDSA##S##_verify(k, s, sl, m, ml, c, cl);                                                                  \
  }                                                                                                                    \
  int verify##S(B pk, size_t pl, B m, size_t ml, B c, size_t cl, B s, size_t sl) {                                     \
    PK##S k;                                                                                                           \
    CBS x;                                                                                                             \
    CBS_init(&x, pk, pl);                                                                                              \
    return MLDSA##S##_parse_public_key(&k, &x) && MLDSA##S##_verify(&k, s, sl, m, ml, c, cl);                          \
  }                                                                                                                    \
  void *prep##S(B pk, size_t pl) {                                                                                     \
    PK##S *k = mk<PK##S>();                                                                                            \
    CBS x;                                                                                                             \
    CBS_init(&x, pk, pl);                                                                                              \
    if (MLDSA##S##_parse_public_key(k, &x))                                                                            \
      return k;                                                                                                        \
    free(k);                                                                                                           \
    return 0;                                                                                                          \
  }                                                                                                                    \
  void prepfree##S(void *k) { free(k); }
DSA(44)
DSA(65) DSA(87)

/* ML-KEM: private keys come from the seed only; both parsed keys hold the expanded matrix. */
#define KEM(K)                                                                                                         \
  typedef MLKEM##K##_private_key DK##K;                                                                                \
  typedef MLKEM##K##_public_key EK##K;                                                                                 \
  int kem_keygen##K(B s, uint8_t *ek, uint8_t *dk) {                                                                   \
    DK##K k;                                                                                                           \
    BCM_mlkem##K##_generate_key_external_seed(ek, &k, s);                                                              \
    return 1;                                                                                                          \
  }                                                                                                                    \
  void *kem_ek##K(B p, size_t n) {                                                                                     \
    EK##K *k = mk<EK##K>();                                                                                            \
    CBS x;                                                                                                             \
    CBS_init(&x, p, n);                                                                                                \
    if (MLKEM##K##_parse_public_key(k, &x))                                                                            \
      return k;                                                                                                        \
    free(k);                                                                                                           \
    return 0;                                                                                                          \
  }                                                                                                                    \
  void kem_ekfree##K(void *k) { free(k); }                                                                             \
  int kem_enc##K(EK##K *k, B m, uint8_t *ct, uint8_t *ss) {                                                            \
    BCM_mlkem##K##_encap_external_entropy(ct, ss, k, m);                                                               \
    return 1;                                                                                                          \
  }                                                                                                                    \
  int kem_enc1##K(B p, size_t n, B m, uint8_t *ct, uint8_t *ss) {                                                      \
    EK##K k;                                                                                                           \
    CBS x;                                                                                                             \
    CBS_init(&x, p, n);                                                                                                \
    return MLKEM##K##_parse_public_key(&k, &x) && kem_enc##K(&k, m, ct, ss);                                           \
  }                                                                                                                    \
  void *kem_prep##K(B p, size_t n) { return kem_ek##K(p, n); }                                                         \
  void kem_pfree##K(void *k) { free(k); }                                                                              \
  int kem_penc##K(EK##K *k, B m, uint8_t *ct, uint8_t *ss) { return kem_enc##K(k, m, ct, ss); }                        \
  void *kem_dkseed##K(B s) {                                                                                           \
    DK##K *k = mk<DK##K>();                                                                                            \
    if (MLKEM##K##_private_key_from_seed(k, s, 64))                                                                    \
      return k;                                                                                                        \
    free(k);                                                                                                           \
    return 0;                                                                                                          \
  }                                                                                                                    \
  void kem_dkfree##K(DK##K *k) { wipe(k); }                                                                            \
  int kem_dec##K(DK##K *k, B ct, size_t n, uint8_t *ss) { return MLKEM##K##_decap(ss, ct, n, k); }                     \
  int kem_kgdec##K(B s, uint8_t *ek, B ct, size_t n, uint8_t *ss) {                                                    \
    DK##K k;                                                                                                           \
    BCM_mlkem##K##_generate_key_external_seed(ek, &k, s);                                                              \
    return MLKEM##K##_decap(ss, ct, n, &k);                                                                            \
  }
    KEM(768) KEM(1024)
}
