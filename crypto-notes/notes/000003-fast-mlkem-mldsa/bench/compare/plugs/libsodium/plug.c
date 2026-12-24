#include <sodium.h>
#include "../bytes_plug.h"
__attribute__((constructor)) static void init(void) {
  if (sodium_init() < 0)
    abort();
}
static int kem_kg768(uint8_t *ek, uint8_t *dk, B s) { return crypto_kem_mlkem768_seed_keypair(ek, dk, s); }
static int kem_en768(uint8_t *ct, uint8_t *ss, B ek, B m) {
  return crypto_kem_mlkem768_enc_deterministic(ct, ss, ek, m);
}
static int kem_de768(uint8_t *ss, B ct, B dk) { return crypto_kem_mlkem768_dec(ss, ct, dk); }
KEM_PLUG(768, 1184, 2400, 1088)
