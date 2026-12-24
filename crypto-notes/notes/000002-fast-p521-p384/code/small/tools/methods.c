/* methods [CPU] prints the time of ECDH under each method of fastp_init_with, in microseconds and over the default. */
#include "fastp.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec * 1e6 + (double)t.tv_nsec / 1e3;
}

int main(int argc, char **argv) {
  static fastp_curve c[16];
  static fastp_work w;
  unsigned cpu = argc > 1 ? (unsigned)atoi(argv[1]) : fastp_cpu();
  for (int bits = 384; bits <= 521; bits += 137) {
    uint8_t d[66] = {1, 2, 3}, q[132], x[66];
    double best[16];
    unsigned n = 0;
    while (n < 16 && !fastp_init_with(&c[n], &w, bits, cpu, n)) best[n++] = 1e9;
    fastp_public_key(c, &w, q, d);
    for (int round = 0; round < 40; round++)
      for (unsigned m = 0; m < n; m++) {
        double t = now();
        for (int i = 0; i < 20; i++) fastp_ecdh(&c[m], &w, x, d, q, q);
        t = (now() - t) / 20;
        if (t < best[m]) best[m] = t;
      }
    printf("P-%d, cpu %u: %.1f", bits, cpu, best[0]);
    for (unsigned m = 1; m < n; m++) printf(" %.2f", best[0] / best[m]);
    printf("\n");
  }
}
