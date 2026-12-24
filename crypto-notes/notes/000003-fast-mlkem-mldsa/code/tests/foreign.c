/* The tag of a prepared key names the target that made it, and a key of a target that this build lacks is refused. */
#include "vectors.h"
static long bad;
#define CHECK(c) (void)((c) || (bad++, printf("FAIL cpu %u, other %u: %s\n", cpu, other, #c)))

static unsigned tag(const void *key) {
  unsigned t;
  memcpy(&t, key, sizeof t);
  return t;
}
static void name(void *key, unsigned target) {
  unsigned t = (tag(key) & ~255u) | target;
  memcpy(key, &t, sizeof t);
}
static int untouched(const uint8_t *p, size_t n) {
  while (n--)
    if (p[n] != 7)
      return 0;
  return 1;
}

/* Keys made for cpu and renamed to other; keys made for other. */
#define KEM(N)                                                                                                        \
  static void kem##N(unsigned cpu, unsigned other) {                                                                  \
    static uint8_t ek[FASTPQ_MLKEM##N##_EK], dk[FASTPQ_MLKEM##N##_DK], ct[FASTPQ_MLKEM##N##_CT], key[32], want[32], seed[64]; \
    static fastpq_mlkem##N##_ek e;                                                                                    \
    static fastpq_mlkem##N##_dk d, g;                                                                                 \
    unsigned flags = cpu & ~255u;                                                                                     \
    fastpq_mlkem##N##_keygen(cpu, ek, dk, seed);                                                                      \
    CHECK(fastpq_mlkem##N##_prepare_ek(cpu, &e, ek) && fastpq_mlkem##N##_prepare_dk(cpu, &d, dk));                    \
    CHECK(tag(&e) == (cpu | 1u << 31) && tag(&d) == tag(&e));                                                         \
    name(&e, other), name(&d, other), memset(ct, 7, sizeof ct), memset(key, 7, 32);                                   \
    CHECK(!fastpq_mlkem##N##_encaps_prepared(ct, key, &e, seed) && !fastpq_mlkem##N##_decaps_prepared(key, ct, &d));  \
    CHECK(untouched(ct, sizeof ct) && untouched(key, 32));                                                            \
    CHECK(fastpq_mlkem##N##_prepare_ek(flags | other, &e, ek) && fastpq_mlkem##N##_prepare_dk(flags | other, &d, dk)); \
    fastpq_mlkem##N##_keygen_prepared(flags | other, ek, &g, seed);                                                   \
    CHECK(tag(&e) == (flags | FASTPQ_PORTABLE | 1u << 31) && tag(&d) == tag(&e) && tag(&g) == tag(&e));               \
    CHECK(fastpq_mlkem##N##_encaps_prepared(ct, want, &e, seed));                                                     \
    CHECK(fastpq_mlkem##N##_decaps_prepared(key, ct, &d) && !memcmp(key, want, 32));                                  \
    CHECK(fastpq_mlkem##N##_decaps_prepared(key, ct, &g) && !memcmp(key, want, 32));                                  \
  }
KEM(512) KEM(768) KEM(1024)

#define DSA(N)                                                                                                        \
  static void dsa##N(unsigned cpu, unsigned other) {                                                                  \
    static uint8_t pk[FASTPQ_MLDSA##N##_PK], sk[FASTPQ_MLDSA##N##_SK], sig[FASTPQ_MLDSA##N##_SIG], out[sizeof sig], seed[32], mu[64]; \
    static fastpq_mldsa##N##_signer s, g;                                                                             \
    static fastpq_mldsa##N##_verifier v;                                                                              \
    unsigned flags = cpu & ~255u;                                                                                     \
    CHECK(fastpq_mldsa##N##_keygen(cpu, pk, sk, seed));                                                               \
    CHECK(fastpq_mldsa##N##_prepare_sk(cpu, &s, sk) && fastpq_mldsa##N##_prepare_pk(cpu, &v, pk));                    \
    CHECK(tag(&s) == (cpu | 1u << 31) && tag(&v) == tag(&s));                                                         \
    name(&s, other), name(&v, other), memset(out, 7, sizeof out);                                                     \
    CHECK(!fastpq_mldsa##N##_sign_prepared(out, &s, seed, 3, seed, 2, seed) && !fastpq_mldsa##N##_sign_prepared_mu(out, &s, mu, seed)); \
    CHECK(untouched(out, sizeof out));                                                                                \
    CHECK(fastpq_mldsa##N##_sign(cpu, sig, sk, seed, 3, seed, 2, seed) && !fastpq_mldsa##N##_verify_prepared(&v, sig, seed, 3, seed, 2)); \
    CHECK(fastpq_mldsa##N##_sign_mu(cpu, sig, sk, mu, seed) && !fastpq_mldsa##N##_verify_prepared_mu(&v, sig, mu));   \
    CHECK(fastpq_mldsa##N##_prepare_sk(flags | other, &s, sk) && fastpq_mldsa##N##_prepare_pk(flags | other, &v, pk)); \
    CHECK(fastpq_mldsa##N##_keygen_prepared(flags | other, pk, &g, seed));                                            \
    CHECK(tag(&s) == (flags | FASTPQ_PORTABLE | 1u << 31) && tag(&v) == tag(&s) && tag(&g) == tag(&s));               \
    CHECK(fastpq_mldsa##N##_sign_prepared_mu(out, &s, mu, seed) && !memcmp(out, sig, sizeof sig));                    \
    CHECK(fastpq_mldsa##N##_sign_prepared_mu(out, &g, mu, seed) && !memcmp(out, sig, sizeof sig));                    \
    CHECK(fastpq_mldsa##N##_verify_prepared_mu(&v, sig, mu));                                                         \
  }
DSA(44) DSA(65) DSA(87)

int main(void) {
  unsigned cpu[16], others[] = {
#if !defined(__x86_64__) || defined(FASTPQ_NO_ASM)
    FASTPQ_AVX2, FASTPQ_AVX512Y, FASTPQ_AVX512, FASTPQ_ZEN,
#endif
#if !defined(__aarch64__) || defined(FASTPQ_NO_ASM)
    FASTPQ_NEON, FASTPQ_SHA3, FASTPQ_APPLE, FASTPQ_V2,
#endif
    9, 128, 255};
  (void)run_files;
  for (int i = targets(cpu); i-- > 0;)
    for (size_t j = 0; j < sizeof others / sizeof *others; j++)
      kem512(cpu[i], others[j]), kem768(cpu[i], others[j]), kem1024(cpu[i], others[j]), dsa44(cpu[i], others[j]), dsa65(cpu[i], others[j]),
          dsa87(cpu[i], others[j]);
  printf("%ld failures\n", bad);
  return bad != 0;
}
