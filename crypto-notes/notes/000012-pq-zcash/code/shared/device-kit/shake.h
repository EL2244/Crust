// SHAKE128, SHAKE256, cSHAKE256 and KMAC256 (FIPS 202, SP 800-185) for small devices. Link shake.c.
// On a Cortex-M4 the state is bit-interleaved and the permutation is keccak_asm.h; elsewhere it is portable C.
#ifndef SHAKE_H
#define SHAKE_H
#include <stdint.h>
typedef struct { uint32_t s[50], lane[2]; uint16_t pos, rate; } sponge;
enum { SHAKE128 = 168, SHAKE256 = 136, PAD_SHAKE = 0x1f, PAD_CSHAKE = 0x04, PAD_SHA3 = 0x06 };
void sp_init(sponge *h, unsigned rate);
void sp_absorb(sponge *h, const void *in, unsigned n);
void sp_end(sponge *h, unsigned pad);                        // pads; the next call squeezes
void sp_squeeze(sponge *h, void *out, unsigned n);
void sp_block(sponge *h, uint32_t *out, unsigned lanes);     // the first 8*lanes bytes of the next block; the rest of it is skipped
void sp_seed(sponge *h, unsigned rate, const uint8_t *seed, unsigned n, unsigned nonce); // SHAKE(seed, nonce as two bytes), padded; n is a multiple of 8
void shake256(void *out, unsigned n, const void *in, unsigned m);
void cshake256_init(sponge *h, const char *name, const char *custom);  // end with PAD_CSHAKE
void cshake256(void *out, unsigned n, const void *in, unsigned m, const char *custom);
void kmac256_init(sponge *h, const uint8_t *key, unsigned n, const char *custom); // n < 128
void kmac256_end(sponge *h, void *out, unsigned n);          // n < 8192
#endif
