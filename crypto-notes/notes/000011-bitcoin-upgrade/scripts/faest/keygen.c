// Measures how often our variant's key generation accepts a try, and how long it takes (Appendix K).
//   gcc -O3 -maes -mpclmul -mavx2 -mbmi -mbmi2 -mtune=skylake keygen.c -lm -o keygen
#include <math.h>
#include "voleith.h"

int main(void) {
  enum { KEYS = 4000 };
  u8 seed[32], secret[48];
  double tries = 0;
  primitives_init();
  FOR(n, KEYS) HASH(seed, 32, 0, {&n, 4}), tries += variant_keygen(seed, secret);
  double mean = tries / KEYS / (1 << salt_bits), x = 4 * mean / 3;
  printf("%d keys: %.3f * 2^%d tries and %.0f ms each, on average\n", KEYS, mean, salt_bits, 1e3 * clock() / CLOCKS_PER_SEC / KEYS);
  // The proof needs at most 2^128 / 3 valid pairs (k, X), which is an acceptance rate of (4/3) * 2^-20.
  assert(x > 1);
  printf("At 4/3 of the expected rate, so many tries have probability below 2^-%d (Chernoff)\n", (int)(KEYS * (x - 1 - log(x)) / log(2)));
}
