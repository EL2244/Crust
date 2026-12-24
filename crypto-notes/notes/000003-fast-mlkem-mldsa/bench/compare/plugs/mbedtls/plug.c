/* Mbed TLS 4.2.0 (TF-PSA-Crypto 1.2.0): ML-DSA-87 through the experimental
 * driver's entry points. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <psa/crypto.h>
#include "psa_crypto_mldsa.h"
typedef const uint8_t *B;
__attribute__((constructor)) static void init(void) {
  if (psa_crypto_init() != PSA_SUCCESS)
    abort();
}
static psa_key_attributes_t at(psa_key_type_t t, size_t bits, psa_key_usage_t u, psa_algorithm_t a) {
  psa_key_attributes_t x = PSA_KEY_ATTRIBUTES_INIT;
  psa_set_key_type(&x, t);
  psa_set_key_bits(&x, bits);
  psa_set_key_usage_flags(&x, u);
  psa_set_key_algorithm(&x, a);
  return x;
}

/* The key is the 32-byte seed; every signature expands it again. */
int sign_expands_each_call = 1, dsa_no_ctx = 1;
typedef struct {
  uint8_t seed[32], pk[2592];
} D;
void *fromseed87(B s) {
  D *d = malloc(sizeof *d);
  psa_key_attributes_t a = at(PSA_KEY_TYPE_ML_DSA_KEY_PAIR, 87, 0, 0);
  size_t l;
  memcpy(d->seed, s, 32);
  if (tf_psa_crypto_mldsa_export_public_key(&a, s, 32, d->pk, sizeof d->pk, &l)) {
    free(d);
    return 0;
  }
  return d;
}
void free87(void *h) { free(h); }
void pkof87(void *h, uint8_t *o) { memcpy(o, ((D *)h)->pk, 2592); }
int sign87(void *h, B m, size_t ml, B c, size_t cl, B rnd, uint8_t *s) {
  psa_key_attributes_t a = at(PSA_KEY_TYPE_ML_DSA_KEY_PAIR, 87, 0, 0);
  size_t l;
  if (cl)
    return -1; /* no context string; signing is deterministic and ignores rnd */
  return !tf_psa_crypto_mldsa_sign_message(&a, ((D *)h)->seed, 32, PSA_ALG_DETERMINISTIC_ML_DSA, m, ml, s, 4627, &l);
}
int verify87(B pk, size_t pl, B m, size_t ml, B c, size_t cl, B s, size_t sl) {
  psa_key_attributes_t a = at(PSA_KEY_TYPE_ML_DSA_PUBLIC_KEY, 87, 0, 0);
  if (cl)
    return 0;
  return !tf_psa_crypto_mldsa_verify_message(&a, pk, pl, PSA_ALG_ML_DSA, m, ml, s, sl);
}
