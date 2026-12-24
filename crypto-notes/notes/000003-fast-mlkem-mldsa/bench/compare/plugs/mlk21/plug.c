/* compiled once for each parameter set */
#include "../bytes_plug.h"
int mlkem_keypair_derand(uint8_t *, uint8_t *, B), mlkem_enc_derand(uint8_t *, uint8_t *, B, B),
    mlkem_dec(uint8_t *, B, B);
#define K(k)                                                                                                           \
  static int kem_kg##k(uint8_t *ek, uint8_t *dk, B s) { return mlkem_keypair_derand(ek, dk, s); }                      \
  static int kem_en##k(uint8_t *ct, uint8_t *ss, B ek, B m) { return mlkem_enc_derand(ct, ss, ek, m); }                \
  static int kem_de##k(uint8_t *ss, B ct, B dk) { return mlkem_dec(ss, ct, dk); }
#if defined(L512)
K(512)
KEM_PLUG(512, 800, 1632, 768)
#if defined(__x86_64__)
#define OK (__builtin_cpu_supports("avx2") && __builtin_cpu_supports("bmi2") && __builtin_cpu_supports("popcnt"))
#elif defined(__ARM_FEATURE_SHA3)
#include <sys/auxv.h>
#define OK !!(getauxval(AT_HWCAP) & (1 << 17))
#else
#define OK 1
#endif
    int plug_ok(void) {
  return OK;
}
#elif defined(L768)
K(768) KEM_PLUG(768, 1184, 2400, 1088)
#else
K(1024) KEM_PLUG(1024, 1568, 3168, 1568)
#endif
