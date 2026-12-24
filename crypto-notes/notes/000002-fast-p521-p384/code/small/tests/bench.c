/* bench [cpu mask]: warm times in nanoseconds, the median of 15 runs */
#include "fastp.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static fastp_work work;
static fastp_curve c;
static fastp_key key;
static fastp_peer peer;
static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e9 + t.tv_nsec;
}
static int less(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : 1; }
#define TIME(name, n, call)                                                                                            \
  do {                                                                                                                 \
    double r[15];                                                                                                      \
    for (int j = 0; j < 15; j++) {                                                                                     \
      double t = now();                                                                                                \
      for (int i = 0; i < n; i++) {                                                                                    \
        k[20] = (uint8_t)i;                                                                                            \
        call;                                                                                                          \
      }                                                                                                                \
      r[j] = (now() - t) / n;                                                                                          \
    }                                                                                                                  \
    qsort(r, 15, 8, less);                                                                                             \
    printf(" %s %.0f", name, r[7]);                                                                                    \
  } while (0)
int main(int argc, char **argv) {
  unsigned cpu = fastp_cpu() & (argc > 1 ? (unsigned)atoi(argv[1]) : ~0u);
  for (int bits = 521; bits >= 384; bits -= 137) {
    uint8_t d[66], k[66], e[64], q[132], x[132], rs[64][132];
    for (int i = 0; i < 66; i++) d[i] = (uint8_t)rand(), k[i] = (uint8_t)rand(), e[i % 64] = (uint8_t)rand();
    d[0] = k[0] = 1;
    printf("p%d cpu %u:", bits, cpu);
    TIME("init", 2, fastp_init(&c, &work, bits, cpu));
    fastp_public_key(&c, &work, q, d);
    TIME("keygen", 200, fastp_public_key(&c, &work, x, k));
    TIME("ecdh", 50, fastp_ecdh(&c, &work, x, k, q, e));
    TIME("sign", 192, fastp_sign(&c, &work, rs[i % 64], d, k, e, 64));
    TIME("verify", 64, if (fastp_verify(&c, &work, q, e, 64, rs[i])) abort());
    TIME("prepare", 2, fastp_prepare_key(&c, &work, &key, q));
    TIME("prepared", 192, if (fastp_verify_prepared(&c, &work, &key, e, 64, rs[i % 64])) abort());
    TIME("prepare_peer", 2, fastp_prepare_peer(&c, &work, &peer, q, e));
    TIME("ecdh_prepared", 200, fastp_ecdh_prepared(&c, &work, x, k, &peer));
    printf("\n");
  }
}
