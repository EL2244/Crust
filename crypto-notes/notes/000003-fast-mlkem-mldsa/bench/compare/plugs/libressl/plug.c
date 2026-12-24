/* LibreSSL plug. */
#include <openssl/mlkem.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef const uint8_t *B;
/* MLKEM_generate_key and MLKEM_encap without their arc4random_buf call (crypto/mlkem/mlkem_internal.h) */
int MLKEM_generate_key_external_entropy(MLKEM_private_key *, uint8_t **, size_t *, const uint8_t *);
int MLKEM_encap_external_entropy(const MLKEM_public_key *, const uint8_t *, uint8_t **, size_t *, uint8_t **, size_t *);

static int kgen(int r, B seed, uint8_t *ek, uint8_t *dk) {
  MLKEM_private_key *k = MLKEM_private_key_new(r);
  uint8_t *d = 0;
  size_t dl; /* the encoded private key holds the public key */
  int ok = MLKEM_private_key_from_seed(k, seed, 64) && MLKEM_marshal_private_key(k, &d, &dl);
  if (ok) {
    memcpy(dk, d, dl);
    memcpy(ek, d + 384 * r, 384 * r + 32);
    explicit_bzero(d, dl);
    free(d);
  }
  MLKEM_private_key_free(k);
  return ok;
}
static void *kek(int r, B ek, size_t l) {
  MLKEM_public_key *k = MLKEM_public_key_new(r);
  if (!MLKEM_parse_public_key(k, ek, l)) {
    MLKEM_public_key_free(k);
    return 0;
  }
  return k;
}
static void *kdk(int r, B dk, size_t l) {
  MLKEM_private_key *k = MLKEM_private_key_new(r);
  if (!MLKEM_parse_private_key(k, dk, l)) {
    MLKEM_private_key_free(k);
    return 0;
  }
  return k;
}
static int kenc(void *h, B m, uint8_t *ct, uint8_t *ss) {
  uint8_t *c = 0, *s = 0;
  size_t cl, sl;
  if (!MLKEM_encap_external_entropy(h, m, &c, &cl, &s, &sl))
    return 0;
  memcpy(ct, c, cl);
  memcpy(ss, s, 32);
  explicit_bzero(s, 32);
  free(c);
  free(s);
  return 1;
}
static int kdec(void *h, B ct, size_t cl, uint8_t *ss) {
  uint8_t *s = 0;
  size_t sl;
  if (!MLKEM_decap(h, ct, cl, &s, &sl))
    return 0;
  memcpy(ss, s, 32);
  explicit_bzero(s, 32);
  free(s);
  return 1;
}
static int kgdec(int r, B seed, uint8_t *ek, B ct, size_t cl, uint8_t *ss) {
  MLKEM_private_key *k = MLKEM_private_key_new(r);
  uint8_t *e = 0;
  size_t el;
  int ok = MLKEM_generate_key_external_entropy(k, &e, &el, seed);
  if (ok) {
    memcpy(ek, e, el);
    free(e);
    ok = kdec(k, ct, cl, ss);
  }
  MLKEM_private_key_free(k);
  return ok;
}
#define KEM(K, r)                                                                                                      \
  int kem_keygen##K(B s, uint8_t *ek, uint8_t *dk) { return kgen(r, s, ek, dk); }                                      \
  void *kem_ek##K(B e, size_t l) { return kek(r, e, l); }                                                              \
  void kem_ekfree##K(void *h) { MLKEM_public_key_free(h); }                                                            \
  int kem_enc##K(void *h, B m, uint8_t *ct, uint8_t *ss) { return kenc(h, m, ct, ss); }                                \
  void *kem_prep##K(B e, size_t l) { return kek(r, e, l); }                                                            \
  void kem_pfree##K(void *h) { MLKEM_public_key_free(h); }                                                             \
  int kem_penc##K(void *h, B m, uint8_t *ct, uint8_t *ss) { return kenc(h, m, ct, ss); }                               \
  void *kem_dk##K(B d, size_t l) { return kdk(r, d, l); }                                                              \
  void kem_dkfree##K(void *h) { MLKEM_private_key_free(h); }                                                           \
  int kem_dec##K(void *h, B ct, size_t l, uint8_t *ss) { return kdec(h, ct, l, ss); }                                  \
  int kem_kgdec##K(B s, uint8_t *ek, B ct, size_t l, uint8_t *ss) { return kgdec(r, s, ek, ct, l, ss); }
KEM(768, MLKEM768_RANK)
KEM(1024, MLKEM1024_RANK)
