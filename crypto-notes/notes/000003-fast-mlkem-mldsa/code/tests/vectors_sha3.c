/* SHA-3 and SHAKE against NIST's vectors, in one piece and in pieces of varying size. */
#include "vectors.h"

static int each(unsigned cpu, field *f, int n) {
  int bits = atoi(f[1].text), same = n == 4;
  void (*init)(unsigned, fastpq_sha3 *) = f[0].text[3] == 'k' ? (bits == 128 ? fastpq_shake128_init : fastpq_shake256_init)
                                          : bits == 224       ? fastpq_sha3_224_init
                                          : bits == 256       ? fastpq_sha3_256_init
                                          : bits == 384       ? fastpq_sha3_384_init
                                                              : fastpq_sha3_512_init;
  uint8_t *out = malloc(f[3].n + 1);
  for (size_t piece = 0; piece < 400 && same; piece += 57) {
    fastpq_sha3 h;
    init(cpu, &h);
    for (size_t at = 0, k = piece ? piece : f[2].n; at < f[2].n; at += k, k = k * 3 % 401 + 1)
      fastpq_sha3_absorb(&h, f[2].b + at, f[2].n - at < k ? f[2].n - at : k);
    for (size_t at = 0, k = piece ? piece / 57 : f[3].n; at < f[3].n; at += k, k = k * 3 % 201 + 1)
      fastpq_sha3_squeeze(&h, out + at, f[3].n - at < k ? f[3].n - at : k);
    same = !memcmp(out, f[3].b, f[3].n);
  }
  free(out);
  return same;
}

int main(int count, char **words) {
  return run_files(count > 1 ? words[1] : "../vectors", (const char *[]){"cavp_sha3.txt", "edge_sha3.txt", 0}, each);
}
