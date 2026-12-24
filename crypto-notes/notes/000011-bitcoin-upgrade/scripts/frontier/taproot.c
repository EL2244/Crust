// Times a block of 80,000 Taproot signature checks with libsecp256k1 (Appendix J).
//   gcc -O2 taproot.c $(pkg-config --cflags --libs libsecp256k1) -o taproot
// A check parses the 32-byte key and verifies a BIP 340 signature. Computing the sighash is not counted.
#include <assert.h>
#include <secp256k1_schnorrsig.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

enum { KEYS = 1000, BLOCK = 80000, BLOCKS = 10 };
static unsigned char key[KEYS][32], msg[KEYS][32], sig[KEYS][64];

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec / 1e9; }

int main(void) {
  secp256k1_context *ctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
  for (int i = 0; i < KEYS; i++) {
    unsigned char secret[32];
    secp256k1_keypair pair;
    secp256k1_xonly_pubkey public;
    int ok = secp256k1_tagged_sha256(ctx, secret, (void *)"key", 3, (void *)&i, sizeof i)
             && secp256k1_tagged_sha256(ctx, msg[i], (void *)"msg", 3, (void *)&i, sizeof i)
             && secp256k1_keypair_create(ctx, &pair, secret) && secp256k1_keypair_xonly_pub(ctx, &public, NULL, &pair)
             && secp256k1_xonly_pubkey_serialize(ctx, key[i], &public)
             && secp256k1_schnorrsig_sign32(ctx, sig[i], msg[i], &pair, NULL);
    assert(ok);
  }
  double best_pass = 1e9, best_block = 1e9;
  for (int block = 0; block < BLOCKS; block++) {
    double total = 0;
    for (int pass = 0; pass < BLOCK / KEYS; pass++) {
      double t = now();
      for (int i = 0; i < KEYS; i++) {
        secp256k1_xonly_pubkey public;
        int ok = secp256k1_xonly_pubkey_parse(ctx, &public, key[i])
                 && secp256k1_schnorrsig_verify(ctx, sig[i], msg[i], 32, &public);
        assert(ok);
      }
      t = now() - t, total += t;
      if (t < best_pass) best_pass = t;
    }
    if (total < best_block) best_block = total;
  }
  printf("Fastest %d checks: %.1f microseconds each, or %.2f s for %d\n", KEYS, 1e6 * best_pass / KEYS,
         best_pass * BLOCK / KEYS, BLOCK);
  printf("Fastest of %d whole blocks: %.2f s\n", BLOCKS, best_block);
  secp256k1_context_destroy(ctx);
}
