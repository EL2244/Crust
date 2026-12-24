/* NSS through its public PK11 API (session objects on the internal slot, no database). */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "nss.h"
#include "pk11pub.h"
#include "keyhi.h"
#include "secoid.h"
#include "pkcs11n.h"
typedef const uint8_t *B;
static PK11SlotInfo *slot;
static CK_BBOOL no = CK_FALSE;
static CK_OBJECT_CLASS priv = CKO_PRIVATE_KEY;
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
  if (!slot && NSS_NoDB_Init(NULL) == SECSuccess)
    slot = PK11_GetInternalSlot();
  return !!slot;
}
int sign_expands_each_call = 1, kem_enc_random = 1;
#define IT(p, n) {siBuffer, (unsigned char *)(p), (unsigned)(n)}
#define AT(t, p, n) {t, (void *)(p), n}
#define HEAD(kt)                                                                                                       \
  AT(CKA_CLASS, &priv, sizeof priv), AT(CKA_KEY_TYPE, &kt, sizeof kt), AT(CKA_TOKEN, &no, 1), AT(CKA_PRIVATE, &no, 1), \
      AT(CKA_SENSITIVE, &no, 1)
static SECKEYPrivateKey *mk(CK_ATTRIBUTE *t, int n) {
  SECKEYPrivateKey *k = PK11_CreatePrivateKeyFromTemplate(slot, t, n, NULL);
  if (k)
    SECKEY_CacheStaticFlags(k);
  return k;
}
static void pkfree(void *h) {
  SECKEY_DestroyPublicKey(h);
  free(h);
}
static void *pkkeep(SECKEYPublicKey *k, SECItem *v) { /* imported public key, own copy of the bytes */
  SECKEYPublicKey *h = malloc(sizeof *h + v->len);
  memcpy(h + 1, v->data, v->len);
  v->data = (void *)(h + 1);
  *h = *k;
  if (PK11_ImportPublicKey(slot, h, PR_FALSE) == CK_INVALID_HANDLE) {
    free(h);
    return 0;
  }
  return h;
}
static int secret(PK11SymKey *s, uint8_t *o, unsigned n) {
  int r = 0;
  if (!s)
    return 0;
  if (PK11_ExtractKeyValue(s) == SECSuccess) {
    SECItem *v = PK11_GetKeyData(s);
    if (v && v->len == n) {
      memcpy(o, v->data, n);
      r = 1;
    }
  }
  PK11_FreeSymKey(s);
  return r;
}

static const uint8_t zero[32];
    static SECKEYPrivateKey *pqsk(CK_KEY_TYPE kt, CK_ULONG ps, CK_ATTRIBUTE_TYPE a, B v, size_t n) {
  CK_ATTRIBUTE t[] = {HEAD(kt), AT(CKA_PARAMETER_SET, &ps, sizeof ps), AT(a, v, n)};
  return mk(t, 7);
}
static int value(SECKEYPrivateKey *k, uint8_t *o, size_t off, size_t n) {
  SECItem v = IT(0, 0);
  if (PK11_ReadRawAttribute(PK11_TypePrivKey, k, CKA_VALUE, &v) != SECSuccess)
    return 0;
  memcpy(o, v.data + off, n);
  SECITEM_ZfreeItem(&v, PR_FALSE);
  return 1;
}
static SECKEYPublicKey dsapk(SECOidTag t, B p, size_t pl) {
  SECKEYPublicKey k = {0};
  k.keyType = mldsaKey;
  k.u.mldsa.paramSet = t;
  k.u.mldsa.publicValue = (SECItem)IT(p, pl);
  return k;
}
static int dsasign(void *h, B m, size_t ml, B c, size_t cl, B rnd, uint8_t *o, size_t sl) {
  if (memcmp(rnd, zero, 32))
    return -1; /* rnd = 0 is the deterministic variant; no other rnd can be given */
  CK_SIGN_ADDITIONAL_CONTEXT a = {CKH_DETERMINISTIC_REQUIRED, (void *)c, cl};
  SECItem p = IT(&a, sizeof a), s = IT(o, sl), d = IT(m, ml);
  return PK11_SignWithMechanism(h, CKM_ML_DSA, &p, &s, &d) == SECSuccess;
}
static int dsaver(void *h, B m, size_t ml, B c, size_t cl, B sg, size_t sl) {
  CK_SIGN_ADDITIONAL_CONTEXT a = {CKH_HEDGE_PREFERRED, (void *)c, cl};
  SECItem p = IT(&a, sizeof a), s = IT(sg, sl), d = IT(m, ml);
  return PK11_VerifyWithMechanism(h, CKM_ML_DSA, cl ? &p : NULL, &s, &d, NULL) == SECSuccess;
}
#define DSA(S, PK, SK, SG)                                                                                             \
  void *fromseed##S(B s) { return pqsk(CKK_ML_DSA, CKP_ML_DSA_##S, CKA_SEED, s, 32); }                                 \
  void *import##S(B sk, size_t n) { return pqsk(CKK_ML_DSA, CKP_ML_DSA_##S, CKA_VALUE, sk, n); }                       \
  void free##S(void *h) { SECKEY_DestroyPrivateKey(h); }                                                               \
  void pkof##S(void *h, uint8_t *o) {                                                                                  \
    SECKEYPublicKey *p = SECKEY_ConvertToPublicKey(h);                                                                 \
    if (p) {                                                                                                           \
      memcpy(o, p->u.mldsa.publicValue.data, PK);                                                                      \
      SECKEY_DestroyPublicKey(p);                                                                                      \
    }                                                                                                                  \
  }                                                                                                                    \
  int keygen##S(B s, uint8_t *pk, uint8_t *sk) {                                                                       \
    void *h = fromseed##S(s);                                                                                          \
    if (!h)                                                                                                            \
      return 0;                                                                                                        \
    pkof##S(h, pk);                                                                                                    \
    int r = value(h, sk, 0, SK);                                                                                       \
    free##S(h);                                                                                                        \
    return r;                                                                                                          \
  }                                                                                                                    \
  int sign##S(void *h, B m, size_t ml, B c, size_t cl, B rnd, uint8_t *o) {                                            \
    return dsasign(h, m, ml, c, cl, rnd, o, SG);                                                                       \
  }                                                                                                                    \
  int sign1##S(B sk, size_t n, B m, size_t ml, B c, size_t cl, B rnd, uint8_t *o) {                                    \
    void *h = import##S(sk, n);                                                                                        \
    if (!h)                                                                                                            \
      return 0;                                                                                                        \
    int r = dsasign(h, m, ml, c, cl, rnd, o, SG);                                                                      \
    free##S(h);                                                                                                        \
    return r;                                                                                                          \
  }                                                                                                                    \
  int verify##S(B p, size_t pl, B m, size_t ml, B c, size_t cl, B sg, size_t sl) {                                     \
    SECKEYPublicKey k = dsapk(SEC_OID_ML_DSA_##S, p, pl);                                                              \
    if (PK11_ImportPublicKey(slot, &k, PR_FALSE) == CK_INVALID_HANDLE)                                                 \
      return 0;                                                                                                        \
    int r = dsaver(&k, m, ml, c, cl, sg, sl);                                                                          \
    SECKEY_DestroyPublicKey(&k);                                                                                       \
    return r;                                                                                                          \
  }                                                                                                                    \
  void *prep##S(B p, size_t pl) {                                                                                      \
    SECKEYPublicKey k = dsapk(SEC_OID_ML_DSA_##S, p, pl);                                                              \
    return pkkeep(&k, &k.u.mldsa.publicValue);                                                                         \
  }                                                                                                                    \
  void prepfree##S(void *h) { pkfree(h); }                                                                             \
  int prepverify##S(void *h, B m, size_t ml, B c, size_t cl, B sg, size_t sl) {                                        \
    return dsaver(h, m, ml, c, cl, sg, sl);                                                                            \
  }
DSA(44, 1312, 2560, 2420)
DSA(65, 1952, 4032, 3309) DSA(87, 2592, 4896, 4627)

#define FL (PK11_ATTR_SESSION | PK11_ATTR_INSENSITIVE | PK11_ATTR_PUBLIC)
#define KEM(K, EK, DK, CT)                                                                                             \
  int kem_keygen##K(B s, uint8_t *ek, uint8_t *dk) {                                                                   \
    SECKEYPrivateKey *h = pqsk(CKK_ML_KEM, CKP_ML_KEM_##K, CKA_SEED, s, 64);                                           \
    if (!h)                                                                                                            \
      return 0;                                                                                                        \
    int r = value(h, dk, 0, DK);                                                                                       \
    memcpy(ek, dk + EK - 32, EK);                                                                                      \
    SECKEY_DestroyPrivateKey(h);                                                                                       \
    return r;                                                                                                          \
  } /* ek is a field of dk */                                                                                          \
  void *kem_ek##K(B p, size_t pl) {                                                                                    \
    SECKEYPublicKey k = {0};                                                                                           \
    k.keyType = kyberKey;                                                                                              \
    k.u.kyber.params = params_ml_kem##K;                                                                               \
    k.u.kyber.publicValue = (SECItem)IT(p, pl);                                                                        \
    return pkkeep(&k, &k.u.kyber.publicValue);                                                                         \
  }                                                                                                                    \
  void kem_ekfree##K(void *h) { pkfree(h); }                                                                           \
  int kem_enc##K(void *h, B m, uint8_t *ct, uint8_t *ss) {                                                             \
    PK11SymKey *s = 0;                                                                                                 \
    SECItem *c = 0;                                                                                                    \
    if (PK11_Encapsulate(h, CKM_GENERIC_SECRET_KEY_GEN, FL, 0, &s, &c) != SECSuccess)                                  \
      return 0;                                                                                                        \
    memcpy(ct, c->data, CT);                                                                                           \
    SECITEM_FreeItem(c, PR_TRUE);                                                                                      \
    return secret(s, ss, 32);                                                                                          \
  }                                                                                                                    \
  void *kem_dk##K(B dk, size_t n) { return pqsk(CKK_ML_KEM, CKP_ML_KEM_##K, CKA_VALUE, dk, n); }                       \
  void kem_dkfree##K(void *h) { SECKEY_DestroyPrivateKey(h); }                                                         \
  int kem_dec##K(void *h, B ct, size_t cl, uint8_t *ss) {                                                              \
    PK11SymKey *s = 0;                                                                                                 \
    SECItem c = IT(ct, cl);                                                                                            \
    return PK11_Decapsulate(h, &c, CKM_GENERIC_SECRET_KEY_GEN, FL, 0, &s) == SECSuccess && secret(s, ss, 32);          \
  }                                                                                                                    \
  int kem_kgdec##K(B s, uint8_t *ek, B ct, size_t cl, uint8_t *ss) {                                                   \
    SECKEYPrivateKey *h = pqsk(CKK_ML_KEM, CKP_ML_KEM_##K, CKA_SEED, s, 64);                                           \
    if (!h)                                                                                                            \
      return 0;                                                                                                        \
    int r = value(h, ek, EK - 32, EK) && kem_dec##K(h, ct, cl, ss);                                                    \
    SECKEY_DestroyPrivateKey(h);                                                                                       \
    return r;                                                                                                          \
  }
    KEM(768, 1184, 2400, 1088) KEM(1024, 1568, 3168, 1568)
