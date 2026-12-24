/* A subject of quiet.py: a state with a public field, and a call of a function outside. */
#include "shake256.h"
void fastp_outside(uint8_t r[48], const uint8_t a[48]);

void schnorr521_hash(uint8_t out[64], const uint8_t key[48], const uint8_t *msg, size_t len) {
  shake256 h;
  fastp_outside(out, key);
  shake256_init(&h);
  shake256_absorb(&h, key, 48);
  shake256_absorb(&h, msg, len);
  shake256_finish(&h);
  shake256_squeeze(&h, out, 64);
}
