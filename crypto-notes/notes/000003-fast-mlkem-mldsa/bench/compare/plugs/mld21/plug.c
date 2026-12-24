/* compiled once for each parameter set */
#include "../bytes_plug.h"
int mldsa_keypair_internal(uint8_t *, uint8_t *, B),
    mldsa_signature_internal(uint8_t *, B, size_t, B, size_t, B, B, int),
    mldsa_verify(B, B, size_t, B, size_t, B);
#define S(s)                                                                                                           \
  static int dsa_kg##s(uint8_t *pk, uint8_t *sk, B seed) { return mldsa_keypair_internal(pk, sk, seed); }              \
  static int dsa_sg##s(uint8_t *sig, B m, size_t ml, B c, size_t cl, B r, B sk) {                                      \
    uint8_t pre[257];                                                                                                  \
    if (cl > 255)                                                                                                      \
      return -1;                                                                                                       \
    pre[0] = 0;                                                                                                        \
    pre[1] = cl;                                                                                                       \
    memcpy(pre + 2, c, cl);                                                                                            \
    return mldsa_signature_internal(sig, m, ml, pre, cl + 2, r, sk, 0);                                           \
  }                                                                                                                    \
  static int dsa_vf##s(B sig, size_t sl, B m, size_t ml, B c, size_t cl, B pk) {                                       \
    (void)sl;                                                                                                          \
    return mldsa_verify(sig, m, ml, c, cl, pk);                                                                   \
  }
#if defined(L44)
S(44) DSA_PLUG(44, 1312, 2560, 2420) int sign_expands_each_call = 1;
#if defined(__x86_64__)
#define OK (__builtin_cpu_supports("avx2") && __builtin_cpu_supports("bmi2") && __builtin_cpu_supports("popcnt"))
#elif defined(__ARM_FEATURE_SHA3)
#include <sys/auxv.h>
#define OK !!(getauxval(AT_HWCAP) & (1 << 17))
#else
#define OK 1
#endif
int plug_ok(void) { return OK; }
#elif defined(L65)
S(65) DSA_PLUG(65, 1952, 4032, 3309)
#else
S(87) DSA_PLUG(87, 2592, 4896, 4627)
#endif
