/* many.c N [quick]: a checksum of each of N deterministic signatures, with a new key for every 20, as stock/ossl.c prints them. */
#include "mldsa.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uint8_t out[5000], sk[5000], none[3][8]; static uint64_t n, kn;
static void reply(void *c, const uint8_t *o, uint64_t l, const uint8_t *s, uint64_t m) { (void)c; memcpy(out, o, n = l); if (m) memcpy(sk, s, kn = m); }
static void reveal(void *c, uint8_t *p, uint64_t l) { (void)c; (void)p; (void)l; }
int main(int ac, char **av) {
  if (ac < 2) return 2;
  static mldsa_work w; const mldsa_io io = {0, reveal, reply}; uint8_t x[32] = {0}, z[32] = {0}, m[34] = {0};
  for (int i = 0; i < atoi(av[1]); i++) { memcpy(m + 2, &i, sizeof i);
    if (i % 20 == 0) { memcpy(x, &i, sizeof i); mldsa_keygen(&io, &w, none[0], 0, none[1], 0, none[2], 0, x); }
    (ac > 2 ? mldsa_quick : mldsa_sign)(&io, &w, none[0], 0, m, 34, sk, kn, z);
    uint64_t h = 14695981039346656037u; for (uint64_t j = 0; j < n; j++) h = (h ^ out[j]) * 1099511628211u;
    printf("%016llx\n", (unsigned long long)h); } }
