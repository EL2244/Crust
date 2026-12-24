/* The library of this note. FASTPQ_CPU=n in the environment picks a target. */
#include <stdlib.h>
#include <string.h>
#include "fastpq.h"
typedef const uint8_t *B;
static unsigned cpu;
__attribute__((constructor)) static void ask(void) {
  const char *e = getenv("FASTPQ_CPU");
  cpu = e ? (fastpq_cpu() & ~255u) | (unsigned)atoi(e) : fastpq_cpu();
}
static void *room(size_t n) { return aligned_alloc(64, (n + 63) & ~(size_t)63); }
static void *kept(void *h, int ok) {
  if (!ok) free(h);
  return ok ? h : 0;
}
#define KEM(K)                                                                                                          \
  int kem_keygen##K(B s, uint8_t *ek, uint8_t *dk) { return fastpq_mlkem##K##_keygen(cpu, ek, dk, s), 1; }              \
  void *kem_prep##K(B p, size_t n) {                                                                                    \
    fastpq_mlkem##K##_ek *h = room(sizeof *h);                                                                          \
    return kept(h, n == FASTPQ_MLKEM##K##_EK && fastpq_mlkem##K##_prepare_ek(cpu, h, p));                               \
  }                                                                                                                     \
  void *kem_ek##K(B p, size_t n) { return kem_prep##K(p, n); }                                                          \
  void *kem_dk##K(B p, size_t n) {                                                                                      \
    fastpq_mlkem##K##_dk *h = room(sizeof *h);                                                                          \
    return kept(h, n == FASTPQ_MLKEM##K##_DK && fastpq_mlkem##K##_prepare_dk(cpu, h, p));                               \
  }                                                                                                                     \
  void kem_ekfree##K(void *h) { free(h); }                                                                              \
  void kem_pfree##K(void *h) { free(h); }                                                                               \
  void kem_dkfree##K(void *h) { free(h); }                                                                              \
  int kem_penc##K(void *h, B m, uint8_t *ct, uint8_t *ss) { return fastpq_mlkem##K##_encaps_prepared(ct, ss, h, m), 1; } \
  int kem_enc##K(void *h, B m, uint8_t *ct, uint8_t *ss) { return kem_penc##K(h, m, ct, ss); }                          \
  int kem_dec##K(void *h, B ct, size_t n, uint8_t *ss) {                                                                \
    return n == FASTPQ_MLKEM##K##_CT && (fastpq_mlkem##K##_decaps_prepared(ss, ct, h), 1);                              \
  }                                                                                                                     \
  int kem_enc1##K(B ek, size_t n, B m, uint8_t *ct, uint8_t *ss) {                                                      \
    return n == FASTPQ_MLKEM##K##_EK && fastpq_mlkem##K##_encaps(cpu, ct, ss, ek, m);                                   \
  }                                                                                                                     \
  int kem_dec1##K(B dk, size_t n, B ct, size_t cl, uint8_t *ss) {                                                       \
    return n == FASTPQ_MLKEM##K##_DK && cl == FASTPQ_MLKEM##K##_CT && fastpq_mlkem##K##_decaps(cpu, ss, ct, dk);        \
  }                                                                                                                     \
  int kem_kgdec##K(B s, uint8_t *ek, B ct, size_t cl, uint8_t *ss) {                                                    \
    fastpq_mlkem##K##_dk dk;                                                                                            \
    fastpq_mlkem##K##_keygen_prepared(cpu, ek, &dk, s);                                                                 \
    fastpq_mlkem##K##_decaps_prepared(ss, ct, &dk);                                                                     \
    memset(&dk, 0, sizeof dk);\
    __asm__ volatile("" : : "r"(&dk) : "memory");                                                                                     \
    return cl == FASTPQ_MLKEM##K##_CT;                                                                                  \
  }
#define DSA(S)                                                                                                          \
  enum { PK##S = FASTPQ_MLDSA##S##_PK, SK##S = FASTPQ_MLDSA##S##_SK, SG##S = FASTPQ_MLDSA##S##_SIG };                   \
  int keygen##S(B s, uint8_t *pk, uint8_t *sk) { return fastpq_mldsa##S##_keygen(cpu, pk, sk, s); }                     \
  void *fromseed##S(B s) {                                                                                              \
    uint8_t *h = malloc(SK##S + PK##S);                                                                                 \
    return kept(h, keygen##S(s, h + SK##S, h));                                                                         \
  }                                                                                                                     \
  void *import##S(B p, size_t n) { return n == SK##S ? memcpy(malloc(n), p, n) : 0; }                                   \
  void free##S(void *h) { free(h); }                                                                                    \
  void pkof##S(void *h, uint8_t *pk) { memcpy(pk, (uint8_t *)h + SK##S, PK##S); }                                       \
  int sign##S(void *h, B m, size_t ml, B c, size_t cl, B r, uint8_t *sig) {                                             \
    return fastpq_mldsa##S##_sign(cpu, sig, h, m, ml, c, cl, r);                                                        \
  }                                                                                                                     \
  int sign1##S(B sk, size_t n, B m, size_t ml, B c, size_t cl, B r, uint8_t *sig) {                                     \
    return n == SK##S && fastpq_mldsa##S##_sign(cpu, sig, sk, m, ml, c, cl, r);                                         \
  }                                                                                                                     \
  void *expand##S(void *h) {                                                                                            \
    fastpq_mldsa##S##_signer *x = room(sizeof *x);                                                                      \
    int ok = fastpq_mldsa##S##_prepare_sk(cpu, x, h);                                                                   \
    free(h);                                                                                                            \
    return kept(x, ok);                                                                                                 \
  }                                                                                                                     \
  void *fromseedx##S(B s) {                                                                                             \
    uint8_t pk[PK##S];                                                                                                  \
    fastpq_mldsa##S##_signer *x = room(sizeof *x);                                                                      \
    return kept(x, fastpq_mldsa##S##_keygen_prepared(cpu, pk, x, s));                                                   \
  }                                                                                                                     \
  void xfree##S(void *h) { free(h); }                                                                                   \
  int signx##S(void *h, B m, size_t ml, B c, size_t cl, B r, uint8_t *sig) {                                            \
    return fastpq_mldsa##S##_sign_prepared(sig, h, m, ml, c, cl, r);                                                    \
  }                                                                                                                     \
  int verify##S(B pk, size_t pl, B m, size_t ml, B c, size_t cl, B sig, size_t sl) {                                    \
    return pl == PK##S && sl == SG##S && fastpq_mldsa##S##_verify(cpu, pk, sig, m, ml, c, cl);                          \
  }                                                                                                                     \
  void *prep##S(B pk, size_t n) {                                                                                       \
    fastpq_mldsa##S##_verifier *h = room(sizeof *h);                                                                    \
    return kept(h, n == PK##S && fastpq_mldsa##S##_prepare_pk(cpu, h, pk));                                             \
  }                                                                                                                     \
  void prepfree##S(void *h) { free(h); }                                                                                \
  int prepverify##S(void *h, B m, size_t ml, B c, size_t cl, B sig, size_t sl) {                                        \
    return sl == SG##S && fastpq_mldsa##S##_verify_prepared(h, sig, m, ml, c, cl);                                      \
  }
KEM(512) KEM(768) KEM(1024)
DSA(44) DSA(65) DSA(87)
