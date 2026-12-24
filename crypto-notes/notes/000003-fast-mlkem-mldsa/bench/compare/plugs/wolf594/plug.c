/* pq.h plug over wolfSSL's wolfCrypt. */
#include <wolfssl/options.h>
#include <wolfssl/wolfcrypt/settings.h>
#include <wolfssl/wolfcrypt/random.h>
#include <wolfssl/wolfcrypt/wc_mlkem.h>
#ifdef HAVE_DILITHIUM
#include <wolfssl/wolfcrypt/dilithium.h>
#endif
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef const uint8_t *B;
#define X __attribute__((visibility("default")))
static WC_RNG rng;
static int ready;
static void init(void) {
  ready = 1;
  wolfCrypt_Init();
#ifdef WC_RNG_SEED_CB
  wc_SetSeed_Cb(wc_GenerateSeed);
#endif
  if (wc_InitRng(&rng))
    abort();
}
#ifdef VZERO /* no dirty upper vector halves on entry: the generator's SHA-NI code is SSE-encoded */
#define I                                                                                                              \
  __asm__ volatile("vzeroupper" ::                                                                                     \
                       : "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10",      \
                         "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");                                                 \
  if (!ready)                                                                                                          \
  init()
#else
#define I                                                                                                              \
  if (!ready)                                                                                                          \
  init()
#endif
#ifdef NEED_X86
X int plug_ok(void) {
  __builtin_cpu_init();
  return !!__builtin_cpu_supports(NEED_X86);
}
#endif
#ifdef NEED_HWCAP
#include <sys/auxv.h>
X int plug_ok(void) {
  return (getauxval(AT_HWCAP) & (NEED_HWCAP)) == (NEED_HWCAP) &&
         (getauxval(AT_HWCAP2) & (NEED_HWCAP2)) == (NEED_HWCAP2);
}
#endif
/* KEM_SEED_ONLY: the decapsulation handle comes from key generation, the only way to obtain a handle
 * that holds the matrix */
#ifdef KEM_SEED_ONLY
#define DK(K, t)                                                                                                       \
  X void *kem_dkseed##K(B sd) {                                                                                        \
    I;                                                                                                                 \
    MlKemKey *k = wc_MlKemKey_New(t, 0, INVALID_DEVID);                                                                \
    if (k && !wc_MlKemKey_MakeKeyWithRandom(k, sd, 64))                                                                \
      return k;                                                                                                        \
    wc_MlKemKey_Delete(k, 0);                                                                                          \
    return 0;                                                                                                          \
  }
#else
#define DK(K, t)                                                                                                       \
  X void *kem_dk##K(B p, size_t n) {                                                                                   \
    I;                                                                                                                 \
    MlKemKey *k = wc_MlKemKey_New(t, 0, INVALID_DEVID);                                                                \
    if (k && !wc_MlKemKey_DecodePrivateKey(k, p, n))                                                                   \
      return k;                                                                                                        \
    wc_MlKemKey_Delete(k, 0);                                                                                          \
    return 0;                                                                                                          \
  }
#endif
#define KEM(K, t, EK)                                                                                                  \
  DK(K, t)                                                                                                             \
  X int kem_dec1##K(B p, size_t n, B ct, size_t cl, uint8_t *ss) {                                                     \
    I;                                                                                                                 \
    MlKemKey k;                                                                                                        \
    int z = !wc_MlKemKey_Init(&k, t, 0, INVALID_DEVID) && !wc_MlKemKey_DecodePrivateKey(&k, p, n) &&                   \
            !wc_MlKemKey_Decapsulate(&k, ss, ct, cl);                                                                  \
    wc_MlKemKey_Free(&k);                                                                                              \
    return z;                                                                                                          \
  }                                                                                                                    \
  X int kem_keygen##K(B sd, uint8_t *ek, uint8_t *dk) {                                                                \
    I;                                                                                                                 \
    MlKemKey k;                                                                                                        \
    int z = !wc_MlKemKey_Init(&k, t, 0, INVALID_DEVID) && !wc_MlKemKey_MakeKeyWithRandom(&k, sd, 64) &&                \
            !wc_MlKemKey_EncodePrivateKey(&k, dk, 2 * EK + 32);                                                        \
    memcpy(ek, dk + EK - 32, EK); /* dk holds ek */                                                                    \
    wc_MlKemKey_Free(&k);                                                                                              \
    return z;                                                                                                          \
  }                                                                                                                    \
  X void *kem_ek##K(B p, size_t n) {                                                                                   \
    I;                                                                                                                 \
    MlKemKey *k = wc_MlKemKey_New(t, 0, INVALID_DEVID);                                                                \
    if (k && !wc_MlKemKey_DecodePublicKey(k, p, n))                                                                    \
      return k;                                                                                                        \
    wc_MlKemKey_Delete(k, 0);                                                                                          \
    return 0;                                                                                                          \
  }                                                                                                                    \
  X void *kem_prep##K(B p, size_t n) { return kem_ek##K(p, n); }                                                       \
  X void kem_ekfree##K(void *h) { wc_MlKemKey_Delete(h, 0); }                                                          \
  X void kem_pfree##K(void *h) { wc_MlKemKey_Delete(h, 0); }                                                           \
  X void kem_dkfree##K(void *h) { wc_MlKemKey_Delete(h, 0); }                                                          \
  X int kem_enc##K(void *h, B m, uint8_t *ct, uint8_t *ss) {                                                           \
    return !wc_MlKemKey_EncapsulateWithRandom(h, ct, ss, m, 32);                                                       \
  }                                                                                                                    \
  X int kem_penc##K(void *h, B m, uint8_t *ct, uint8_t *ss) {                                                          \
    return !wc_MlKemKey_EncapsulateWithRandom(h, ct, ss, m, 32);                                                       \
  }                                                                                                                    \
  X int kem_dec##K(void *h, B ct, size_t cl, uint8_t *ss) { return !wc_MlKemKey_Decapsulate(h, ss, ct, cl); }          \
  X int kem_enc1##K(B p, size_t n, B m, uint8_t *ct, uint8_t *ss) {                                                    \
    I;                                                                                                                 \
    MlKemKey k;                                                                                                        \
    int z = !wc_MlKemKey_Init(&k, t, 0, INVALID_DEVID) && !wc_MlKemKey_DecodePublicKey(&k, p, n) &&                    \
            !wc_MlKemKey_EncapsulateWithRandom(&k, ct, ss, m, 32);                                                     \
    wc_MlKemKey_Free(&k);                                                                                              \
    return z;                                                                                                          \
  }                                                                                                                    \
  X int kem_kgdec##K(B sd, uint8_t *ek, B ct, size_t cl, uint8_t *ss) {                                                \
    I;                                                                                                                 \
    MlKemKey k;                                                                                                        \
    int z = !wc_MlKemKey_Init(&k, t, 0, INVALID_DEVID) && !wc_MlKemKey_MakeKeyWithRandom(&k, sd, 64) &&                \
            !wc_MlKemKey_EncodePublicKey(&k, ek, EK) && !wc_MlKemKey_Decapsulate(&k, ss, ct, cl);                      \
    wc_MlKemKey_Free(&k);                                                                                              \
    return z;                                                                                                          \
  }
KEM(512, WC_ML_KEM_512, 800)
KEM(768, WC_ML_KEM_768, 1184)
KEM(1024, WC_ML_KEM_1024, 1568)

#if defined(HAVE_DILITHIUM) && !defined(KEM_SEED_ONLY)
        static dilithium_key *dnew(int lv) {
  I;
  dilithium_key *k = wc_dilithium_new(0, INVALID_DEVID);
  if (k && wc_dilithium_set_level(k, lv)) {
    wc_dilithium_delete(k, 0);
    k = 0;
  }
  return k;
}
static inline int dsg(dilithium_key *k, B m, size_t ml, B cx, size_t cl, B rnd, uint8_t *sg, word32 sl) {
  return cl < 256 && !wc_dilithium_sign_ctx_msg_with_seed(cx, cl, m, ml, sg, &sl, k, rnd);
}
static inline int dvf(dilithium_key *k, B m, size_t ml, B cx, size_t cl, B sg, size_t sl) {
  int res = 0;
  return cl < 256 && !wc_dilithium_verify_ctx_msg(sg, sl, cx, cl, m, ml, &res, k) && res == 1;
}
#define DSA(S, lv, PK, SK, SG)                                                                                         \
  X void *fromseed##S(B sd) {                                                                                          \
    dilithium_key *k = dnew(lv);                                                                                       \
    if (k && !wc_dilithium_make_key_from_seed(k, sd))                                                                  \
      return k;                                                                                                        \
    wc_dilithium_delete(k, 0);                                                                                         \
    return 0;                                                                                                          \
  }                                                                                                                    \
  X void *import##S(B p, size_t n) {                                                                                   \
    dilithium_key *k = dnew(lv);                                                                                       \
    if (k && n == SK && !wc_dilithium_import_private(p, n, k))                                                         \
      return k;                                                                                                        \
    wc_dilithium_delete(k, 0);                                                                                         \
    return 0;                                                                                                          \
  }                                                                                                                    \
  X void *prep##S(B p, size_t n) {                                                                                     \
    dilithium_key *k = dnew(lv);                                                                                       \
    if (k && !wc_dilithium_import_public(p, n, k))                                                                     \
      return k;                                                                                                        \
    wc_dilithium_delete(k, 0);                                                                                         \
    return 0;                                                                                                          \
  }                                                                                                                    \
  X void free##S(void *h) { wc_dilithium_delete(h, 0); }                                                               \
  X void prepfree##S(void *h) { wc_dilithium_delete(h, 0); }                                                           \
  X void pkof##S(void *h, uint8_t *o) {                                                                                \
    word32 l = PK;                                                                                                     \
    wc_dilithium_export_public(h, o, &l);                                                                              \
  }                                                                                                                    \
  X int keygen##S(B sd, uint8_t *pk, uint8_t *sk) {                                                                    \
    void *k = fromseed##S(sd);                                                                                         \
    word32 a = SK, b = PK;                                                                                             \
    int z = k && !wc_dilithium_export_key(k, sk, &a, pk, &b);                                                          \
    wc_dilithium_delete(k, 0);                                                                                         \
    return z;                                                                                                          \
  }                                                                                                                    \
  X int sign##S(void *h, B m, size_t ml, B cx, size_t cl, B rnd, uint8_t *sg) {                                        \
    return dsg(h, m, ml, cx, cl, rnd, sg, SG);                                                                         \
  }                                                                                                                    \
  X int sign1##S(B p, size_t n, B m, size_t ml, B cx, size_t cl, B rnd, uint8_t *sg) {                                 \
    I;                                                                                                                 \
    dilithium_key k;                                                                                                   \
    int z = n == SK && !wc_dilithium_init(&k) && !wc_dilithium_set_level(&k, lv) &&                                    \
            !wc_dilithium_import_private(p, n, &k) && dsg(&k, m, ml, cx, cl, rnd, sg, SG);                             \
    wc_dilithium_free(&k);                                                                                             \
    return z;                                                                                                          \
  }                                                                                                                    \
  X int prepverify##S(void *h, B m, size_t ml, B cx, size_t cl, B sg, size_t sl) {                                     \
    return dvf(h, m, ml, cx, cl, sg, sl);                                                                              \
  }                                                                                                                    \
  X int verify##S(B p, size_t n, B m, size_t ml, B cx, size_t cl, B sg, size_t sl) {                                   \
    static dilithium_key *k;                                                                                           \
    if (!k)                                                                                                            \
      k = dnew(lv); /* storage reused; the import expands the key anew */                                              \
    return !wc_dilithium_import_public(p, n, k) && dvf(k, m, ml, cx, cl, sg, sl);                                      \
  }
DSA(44, WC_ML_DSA_44, 1312, 2560, 2420) DSA(65, WC_ML_DSA_65, 1952, 4032, 3309) DSA(87, WC_ML_DSA_87, 2592, 4896, 4627)
#endif
