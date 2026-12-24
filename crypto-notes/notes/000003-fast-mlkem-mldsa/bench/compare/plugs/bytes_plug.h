/* Shared by the plugs of libraries whose keys are byte strings. A handle is a copy of the encoded key. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef const uint8_t *B;
static void *dup_(B p, size_t n) {
  void *h = malloc(n);
  if (h)
    memcpy(h, p, n);
  return h;
}
/* needs kem_kg##K(ek,dk,seed) kem_en##K(ct,ss,ek,m) kem_de##K(ss,ct,dk), each 0 on success */
#define KEM_PLUG(K, EK, DK, CT)                                                                                        \
  int kem_keygen##K(B s, uint8_t *ek, uint8_t *dk) { return kem_kg##K(ek, dk, s) == 0; }                               \
  void *kem_ek##K(B p, size_t n) { return n == EK ? dup_(p, n) : 0; }                                                  \
  void *kem_dk##K(B p, size_t n) { return n == DK ? dup_(p, n) : 0; }                                                  \
  void kem_ekfree##K(void *h) { free(h); }                                                                             \
  void kem_dkfree##K(void *h) { free(h); }                                                                             \
  int kem_enc##K(void *h, B m, uint8_t *ct, uint8_t *ss) { return kem_en##K(ct, ss, h, m) == 0; }                      \
  int kem_dec##K(void *h, B ct, size_t n, uint8_t *ss) { return n == CT && kem_de##K(ss, ct, h) == 0; }                \
  int kem_enc1##K(B ek, size_t n, B m, uint8_t *ct, uint8_t *ss) { return n == EK && kem_en##K(ct, ss, ek, m) == 0; }  \
  int kem_dec1##K(B dk, size_t n, B ct, size_t cl, uint8_t *ss) {                                                      \
    return n == DK && cl == CT && kem_de##K(ss, ct, dk) == 0;                                                          \
  }                                                                                                                    \
  int kem_kgdec##K(B s, uint8_t *ek, B ct, size_t cl, uint8_t *ss) {                                                   \
    _Alignas(32) uint8_t dk[DK];                                                                                       \
    return cl == CT && kem_kg##K(ek, dk, s) == 0 && kem_de##K(ss, ct, dk) == 0;                                        \
  }
/* needs dsa_kg##S(pk,sk,seed) dsa_sg##S(sig,m,ml,ctx,cl,rnd,sk) dsa_vf##S(sig,sl,m,ml,ctx,cl,pk), each 0 on success */
#define DSA_PLUG(S, PK, SK, SG)                                                                                        \
  int keygen##S(B s, uint8_t *pk, uint8_t *sk) { return dsa_kg##S(pk, sk, s) == 0; }                                   \
  void *fromseed##S(B s) {                                                                                             \
    uint8_t *h = malloc(SK + PK);                                                                                      \
    if (h && dsa_kg##S(h + SK, h, s)) {                                                                                \
      free(h);                                                                                                         \
      h = 0;                                                                                                           \
    }                                                                                                                  \
    return h;                                                                                                          \
  }                                                                                                                    \
  void *import##S(B p, size_t n) { return n == SK ? dup_(p, n) : 0; }                                                  \
  void free##S(void *h) { free(h); }                                                                                   \
  void pkof##S(void *h, uint8_t *pk) { memcpy(pk, (uint8_t *)h + SK, PK); } /* fromseed handles only */                \
  int sign##S(void *h, B m, size_t ml, B c, size_t cl, B r, uint8_t *sig) {                                            \
    return dsa_sg##S(sig, m, ml, c, cl, r, h) == 0;                                                                    \
  }                                                                                                                    \
  int sign1##S(B sk, size_t n, B m, size_t ml, B c, size_t cl, B r, uint8_t *sig) {                                    \
    return n == SK && dsa_sg##S(sig, m, ml, c, cl, r, sk) == 0;                                                        \
  }                                                                                                                    \
  int verify##S(B pk, size_t pl, B m, size_t ml, B c, size_t cl, B sig, size_t sl) {                                   \
    return pl == PK && sl == SG && dsa_vf##S(sig, sl, m, ml, c, cl, pk) == 0;                                          \
  }
#define KEM_ALL KEM_PLUG(512, 800, 1632, 768) KEM_PLUG(768, 1184, 2400, 1088) KEM_PLUG(1024, 1568, 3168, 1568)
#define DSA_ALL                                                                                                        \
  DSA_PLUG(44, 1312, 2560, 2420)                                                                                       \
  DSA_PLUG(65, 1952, 4032, 3309) DSA_PLUG(87, 2592, 4896, 4627) int sign_expands_each_call = 1;
