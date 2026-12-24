/* SymCrypt, linked statically, by symcrypt.h. The caller supplies memory and randomness in such a build. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include "symcrypt.h"
SYMCRYPT_ENVIRONMENT_POSIX_USERMODE;
typedef const uint8_t *B;
#define OK(x) ((x) == SYMCRYPT_NO_ERROR)
#define NF SYMCRYPT_FLAG_KEY_NO_FIPS
#define MV (NF | SYMCRYPT_FLAG_KEY_MINIMAL_VALIDATION)
static SYMCRYPT_RNG_AES_STATE rng;
static B given; /* the harness's m or rnd, for the next draw */
PVOID SYMCRYPT_CALL SymCryptCallbackAlloc(SIZE_T n) { return aligned_alloc(32, (n + 31) & ~(SIZE_T)31); }
VOID SYMCRYPT_CALL SymCryptCallbackFree(VOID *p) { free(p); }
SYMCRYPT_ERROR SYMCRYPT_CALL SymCryptCallbackRandom(PBYTE p, SIZE_T n) {
  if (given && n == 32)
    memcpy(p, given, 32), given = 0;
  else
    SymCryptRngAesGenerate(&rng, p, n);
  return SYMCRYPT_NO_ERROR;
}
#ifdef RUST
void rust_eh_personality(void) { abort(); } /* the Rust part does not unwind */
#endif
/* one thread */
PVOID SYMCRYPT_CALL SymCryptCallbackAllocateMutexFastInproc(void) { return &given; }
VOID SYMCRYPT_CALL SymCryptCallbackFreeMutexFastInproc(PVOID m) { (void)m; }
VOID SYMCRYPT_CALL SymCryptCallbackAcquireMutexFastInproc(PVOID m) { (void)m; }
VOID SYMCRYPT_CALL SymCryptCallbackReleaseMutexFastInproc(PVOID m) { (void)m; }
__attribute__((constructor)) static void init(void) {
  uint8_t s[64];
  SymCryptInit();
  if (getrandom(s, 64, 0) != 64 || !OK(SymCryptRngAesInstantiate(&rng, s, 64)))
    abort();
}
static void *kk(SYMCRYPT_MLKEM_PARAMS p, B s, size_t n, SYMCRYPT_MLKEMKEY_FORMAT f, UINT32 fl) {
  PSYMCRYPT_MLKEMKEY k = SymCryptMlKemkeyAllocate(p);
  if (k && !OK(SymCryptMlKemkeySetValue(s, n, f, fl, k)))
    SymCryptMlKemkeyFree(k), k = 0;
  return k;
}
#define KF(x) SYMCRYPT_MLKEMKEY_FORMAT_##x
#define KEM(K, EK, DK, CT)                                                                                             \
  static void *ks##K(B s, size_t n, SYMCRYPT_MLKEMKEY_FORMAT f, UINT32 fl) {                                           \
    return kk(SYMCRYPT_MLKEM_PARAMS_MLKEM##K, s, n, f, fl);                                                            \
  }                                                                                                                    \
  int kem_keygen##K(B s, uint8_t *e, uint8_t *d) {                                                                     \
    void *k = ks##K(s, 64, KF(PRIVATE_SEED), NF);                                                                      \
    int r = k && OK(SymCryptMlKemkeyGetValue(k, e, EK, KF(ENCAPSULATION_KEY), 0)) &&                                   \
            OK(SymCryptMlKemkeyGetValue(k, d, DK, KF(DECAPSULATION_KEY), 0));                                          \
    if (k)                                                                                                             \
      SymCryptMlKemkeyFree(k);                                                                                         \
    return r;                                                                                                          \
  }                                                                                                                    \
  void *kem_ek##K(B p, size_t n) { return ks##K(p, n, KF(ENCAPSULATION_KEY), NF); }                                    \
  void *kem_dk##K(B p, size_t n) { return ks##K(p, n, KF(DECAPSULATION_KEY), NF); }                                    \
  void kem_ekfree##K(void *k) { SymCryptMlKemkeyFree(k); }                                                             \
  void kem_dkfree##K(void *k) { SymCryptMlKemkeyFree(k); }                                                             \
  int kem_enc##K(void *k, B m, uint8_t *ct, uint8_t *ss) {                                                             \
    given = m;                                                                                                         \
    return OK(SymCryptMlKemEncapsulate(k, ss, 32, ct, CT));                                                            \
  }                                                                                                                    \
  int kem_dec##K(void *k, B ct, size_t n, uint8_t *ss) { return OK(SymCryptMlKemDecapsulate(k, ct, n, ss, 32)); }      \
  int kem_dec1##K(B d, size_t n, B ct, size_t cl, uint8_t *ss) {                                                       \
    void *k = ks##K(d, n, KF(DECAPSULATION_KEY), MV);                                                                  \
    int r = k && kem_dec##K(k, ct, cl, ss);                                                                            \
    if (k)                                                                                                             \
      SymCryptMlKemkeyFree(k);                                                                                         \
    return r;                                                                                                          \
  }                                                                                                                    \
  int kem_kgdec##K(B s, uint8_t *e, B ct, size_t cl, uint8_t *ss) {                                                    \
    void *k = ks##K(s, 64, KF(PRIVATE_SEED), NF);                                                                      \
    int r = k && OK(SymCryptMlKemkeyGetValue(k, e, EK, KF(ENCAPSULATION_KEY), 0)) && kem_dec##K(k, ct, cl, ss);        \
    if (k)                                                                                                             \
      SymCryptMlKemkeyFree(k);                                                                                         \
    return r;                                                                                                          \
  }
static void *dk(SYMCRYPT_MLDSA_PARAMS p, B s, size_t n, SYMCRYPT_MLDSAKEY_FORMAT f) {
  PSYMCRYPT_MLDSAKEY k = SymCryptMlDsakeyAllocate(p);
  if (k && !OK(SymCryptMlDsakeySetValue(s, n, f, NF, k)))
    SymCryptMlDsakeyFree(k), k = 0;
  return k;
}
#define DF(x) SYMCRYPT_MLDSAKEY_FORMAT_##x
#define DSA(S, PK, SK, SG)                                                                                             \
  void *fromseed##S(B s) { return dk(SYMCRYPT_MLDSA_PARAMS_MLDSA##S, s, 32, DF(PRIVATE_SEED)); }                       \
  void *import##S(B p, size_t n) { return dk(SYMCRYPT_MLDSA_PARAMS_MLDSA##S, p, n, DF(PRIVATE_KEY)); }                 \
  void *prep##S(B p, size_t n) { return dk(SYMCRYPT_MLDSA_PARAMS_MLDSA##S, p, n, DF(PUBLIC_KEY)); }                    \
  void free##S(void *k) { SymCryptMlDsakeyFree(k); }                                                                   \
  void prepfree##S(void *k) { SymCryptMlDsakeyFree(k); }                                                               \
  void pkof##S(void *k, uint8_t *pk) { SymCryptMlDsakeyGetValue(k, pk, PK, DF(PUBLIC_KEY), 0); }                       \
  int keygen##S(B s, uint8_t *pk, uint8_t *sk) {                                                                       \
    void *k = fromseed##S(s);                                                                                          \
    int r = k && OK(SymCryptMlDsakeyGetValue(k, pk, PK, DF(PUBLIC_KEY), 0)) &&                                         \
            OK(SymCryptMlDsakeyGetValue(k, sk, SK, DF(PRIVATE_KEY), 0));                                               \
    if (k)                                                                                                             \
      SymCryptMlDsakeyFree(k);                                                                                         \
    return r;                                                                                                          \
  }                                                                                                                    \
  int sign##S(void *k, B m, size_t ml, B c, size_t cl, B r, uint8_t *sig) {                                            \
    given = r;                                                                                                         \
    return OK(SymCryptMlDsaSign(k, m, ml, c, cl, 0, sig, SG));                                                         \
  }                                                                                                                    \
  int prepverify##S(void *k, B m, size_t ml, B c, size_t cl, B sig, size_t sl) {                                       \
    return OK(SymCryptMlDsaVerify(k, m, ml, c, cl, sig, sl, 0));                                                       \
  }                                                                                                                    \
  int verify##S(B pk, size_t pl, B m, size_t ml, B c, size_t cl, B sig, size_t sl) {                                   \
    void *k = prep##S(pk, pl);                                                                                         \
    int r = k && prepverify##S(k, m, ml, c, cl, sig, sl);                                                              \
    if (k)                                                                                                             \
      SymCryptMlDsakeyFree(k);                                                                                         \
    return r;                                                                                                          \
  }
KEM(512, 800, 1632, 768) KEM(768, 1184, 2400, 1088) KEM(1024, 1568, 3168, 1568)
DSA(44, 1312, 2560, 2420) DSA(65, 1952, 4032, 3309) DSA(87, 2592, 4896, 4627)
