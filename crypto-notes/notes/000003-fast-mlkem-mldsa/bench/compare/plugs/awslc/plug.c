/* pq.h over AWS-LC's C API. Scratch objects (static, one thread) are reused between calls; keys are always parsed from
 * the bytes given. */
#include <stdlib.h>
#include <string.h>
#include <openssl/digest.h>
#include <openssl/evp.h>
#include <openssl/experimental/kem_deterministic_api.h>
#include <openssl/nid.h>
/* not public: only for ML-DSA signing with a given rnd */
#include "crypto/fipsmodule/evp/internal.h"
#include "crypto/fipsmodule/ml_dsa/ml_dsa.h"
#include "crypto/fipsmodule/pqdsa/internal.h"
typedef const uint8_t *B;

/* ML-DSA. The EVP_PKEY holds the encoded keys; every signature and verification expands them. */
void sign_expands_each_call(void) {}
static size_t pre(uint8_t *p, B c, size_t cl) {
  p[0] = 0;
  p[1] = cl;
  memcpy(p + 2, c, cl);
  return cl + 2;
}
static int dver(int nid, B pk, size_t pl, B m, size_t ml, B c, size_t cl, B s, size_t sl) {
  EVP_PKEY *k = EVP_PKEY_pqdsa_new_raw_public_key(nid, pk, pl);
  if (!k)
    return 0;
  EVP_MD_CTX x;
  EVP_PKEY_CTX *p;
  EVP_MD_CTX_init(&x);
  int r = EVP_DigestVerifyInit(&x, &p, 0, 0, k) && (!cl || EVP_PKEY_CTX_set1_signature_context_string(p, c, cl)) &&
          EVP_DigestVerify(&x, s, sl, m, ml);
  EVP_MD_CTX_cleanup(&x);
  EVP_PKEY_free(k);
  return r;
}
/* parsed key: tr = H(pk) is kept, and the signature is checked against mu by EVP_PKEY_verify (external mu) */
typedef struct {
  EVP_PKEY_CTX *p;
  EVP_MD_CTX *h;
  uint8_t tr[64];
} PV;
static void dpfree(PV *v) {
  EVP_PKEY_CTX_free(v->p);
  EVP_MD_CTX_free(v->h);
  free(v);
}
static void *dprep(int nid, B pk, size_t pl) {
  EVP_PKEY *k = EVP_PKEY_pqdsa_new_raw_public_key(nid, pk, pl);
  if (!k)
    return 0;
  PV *v = malloc(sizeof *v);
  v->p = EVP_PKEY_CTX_new(k, 0);
  EVP_PKEY_free(k);
  v->h = EVP_MD_CTX_new();
  if (EVP_PKEY_verify_init(v->p) && EVP_DigestInit_ex(v->h, EVP_shake256(), 0) && EVP_DigestUpdate(v->h, pk, pl) &&
      EVP_DigestFinalXOF(v->h, v->tr, 64))
    return v;
  dpfree(v);
  return 0;
}
static int dpver(PV *v, B m, size_t ml, B c, size_t cl, B s, size_t sl) {
  uint8_t p[257], mu[64];
  if (cl > 255)
    return 0;
  return EVP_DigestInit_ex(v->h, EVP_shake256(), 0) && EVP_DigestUpdate(v->h, v->tr, 64) &&
         EVP_DigestUpdate(v->h, p, pre(p, c, cl)) && EVP_DigestUpdate(v->h, m, ml) &&
         EVP_DigestFinalXOF(v->h, mu, 64) && EVP_PKEY_verify(v->p, s, sl, mu, 64);
}
#define DSA(S)                                                                                                         \
  void *fromseed##S(B s) { return EVP_PKEY_pqdsa_new_raw_private_key(NID_MLDSA##S, s, 32); }                           \
  void *import##S(B k, size_t n) {                                                                                     \
    return n == MLDSA##S##_PRIVATE_KEY_BYTES ? EVP_PKEY_pqdsa_new_raw_private_key(NID_MLDSA##S, k, n) : 0;             \
  }                                                                                                                    \
  void free##S(void *k) { EVP_PKEY_free(k); }                                                                          \
  void pkof##S(void *k, uint8_t *o) {                                                                                  \
    size_t n = MLDSA##S##_PUBLIC_KEY_BYTES;                                                                            \
    EVP_PKEY_get_raw_public_key(k, o, &n);                                                                             \
  }                                                                                                                    \
  int keygen##S(B s, uint8_t *pk, uint8_t *sk) {                                                                       \
    EVP_PKEY *k = fromseed##S(s);                                                                                      \
    size_t n = MLDSA##S##_PRIVATE_KEY_BYTES;                                                                           \
    if (!k)                                                                                                            \
      return 0;                                                                                                        \
    pkof##S(k, pk);                                                                                                    \
    int r = EVP_PKEY_get_raw_private_key(k, sk, &n);                                                                   \
    EVP_PKEY_free(k);                                                                                                  \
    return r;                                                                                                          \
  }                                                                                                                    \
  int sign##S(void *k, B m, size_t ml, B c, size_t cl, B rnd, uint8_t *o) {                                            \
    uint8_t p[257];                                                                                                    \
    size_t n = MLDSA##S##_SIGNATURE_BYTES;                                                                             \
    if (cl > 255)                                                                                                      \
      return 0;                                                                                                        \
    return ml_dsa_##S##_sign_internal(((EVP_PKEY *)k)->pkey.pqdsa_key->private_key, o, &n, m, ml, p, pre(p, c, cl),    \
                                      rnd);                                                                            \
  }                                                                                                                    \
  int verify##S(B pk, size_t pl, B m, size_t ml, B c, size_t cl, B s, size_t sl) {                                     \
    return dver(NID_MLDSA##S, pk, pl, m, ml, c, cl, s, sl);                                                            \
  }                                                                                                                    \
  void *prep##S(B pk, size_t pl) { return dprep(NID_MLDSA##S, pk, pl); }                                               \
  void prepfree##S(void *v) { dpfree(v); }                                                                             \
  int prepverify##S(void *v, B m, size_t ml, B c, size_t cl, B s, size_t sl) { return dpver(v, m, ml, c, cl, s, sl); }
DSA(44)
DSA(65) DSA(87)

    /* ML-KEM. A handle is the EVP_PKEY_CTX over the encoded key. */
    static void *kctx(EVP_PKEY *k) {
  if (!k)
    return 0;
  EVP_PKEY_CTX *c = EVP_PKEY_CTX_new(k, 0);
  EVP_PKEY_free(k);
  return c;
}
static EVP_PKEY *kgen(EVP_PKEY_CTX **c, int nid, B seed, uint8_t *ek, size_t el) {
  size_t n = 64;
  EVP_PKEY *k = 0;
  if (!*c) {
    *c = EVP_PKEY_CTX_new_id(EVP_PKEY_KEM, 0);
    EVP_PKEY_CTX_kem_set_params(*c, nid);
    EVP_PKEY_keygen_init(*c);
  }
  if (EVP_PKEY_keygen_deterministic(*c, &k, seed, &n) && EVP_PKEY_get_raw_public_key(k, ek, &el))
    return k;
  EVP_PKEY_free(k);
  return 0;
}
#define KEM(K, EK, DK, CT)                                                                                             \
  static EVP_PKEY_CTX *g##K;                                                                                           \
  int kem_keygen##K(B s, uint8_t *ek, uint8_t *dk) {                                                                   \
    EVP_PKEY *k = kgen(&g##K, NID_MLKEM##K, s, ek, EK);                                                                \
    size_t n = DK;                                                                                                     \
    int r = k && EVP_PKEY_get_raw_private_key(k, dk, &n);                                                              \
    EVP_PKEY_free(k);                                                                                                  \
    return r;                                                                                                          \
  }                                                                                                                    \
  void *kem_ek##K(B p, size_t n) { return kctx(EVP_PKEY_kem_new_raw_public_key(NID_MLKEM##K, p, n)); }                 \
  void kem_ekfree##K(void *c) { EVP_PKEY_CTX_free(c); }                                                                \
  int kem_enc##K(void *c, B m, uint8_t *ct, uint8_t *ss) {                                                             \
    size_t a = CT, b = 32, n = 32;                                                                                     \
    return EVP_PKEY_encapsulate_deterministic(c, ct, &a, ss, &b, m, &n);                                               \
  }                                                                                                                    \
  void *kem_dk##K(B p, size_t n) { return kctx(EVP_PKEY_kem_new_raw_secret_key(NID_MLKEM##K, p, n)); }                 \
  void kem_dkfree##K(void *c) { EVP_PKEY_CTX_free(c); }                                                                \
  int kem_dec##K(void *c, B ct, size_t n, uint8_t *ss) {                                                               \
    size_t b = 32;                                                                                                     \
    return EVP_PKEY_decapsulate(c, ss, &b, ct, n);                                                                     \
  }                                                                                                                    \
  int kem_kgdec##K(B s, uint8_t *ek, B ct, size_t n, uint8_t *ss) {                                                    \
    void *c = kctx(kgen(&g##K, NID_MLKEM##K, s, ek, EK));                                                              \
    int r = c && kem_dec##K(c, ct, n, ss);                                                                             \
    EVP_PKEY_CTX_free(c);                                                                                              \
    return r;                                                                                                          \
  }
KEM(512, 800, 1632, 768) KEM(768, 1184, 2400, 1088) KEM(1024, 1568, 3168, 1568)
