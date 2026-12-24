/* Median times of the calls of public.h, in ns, beside ecdh and verify. Arguments: values of cpu. With PAUSE=n in
 * the environment n products in a chain follow each call, and the time that they lose counts as the call's. */
#include "fastp.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static fastp_curve c __attribute__((aligned(64)));
static fastp_work w;
static fastp_extra e;
static fastp_room room;
enum { RUNS = 101, MANY = 96 };
static uint8_t claims[MANY * 6 * 66], packed[MANY * 67], points[MANY * 132], random_bytes[MANY * 16], all[3][6 * 132], rs[132], d[66], eight[8 * 66];

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}
static int less(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : 1; }
static double pause_alone;
static void other_work(long n) {
  uint64_t x = 3;
  for (; n > 0; n--) {
    x *= x | 1;
    __asm__ volatile("" : "+r"(x));
  }
}
#define TIME(name, per, call)                                                                                          \
  {                                                                                                                    \
    double t[RUNS];                                                                                                    \
    for (int i = 0; i < RUNS; i++) {                                                                                   \
      t[i] = -now();                                                                                                   \
      if (call) return puts(name " fails"), 1;                                                                         \
      other_work(pause);                                                                                               \
      t[i] += now() - pause_alone;                                                                                                   \
    }                                                                                                                  \
    qsort(t, RUNS, sizeof *t, less);                                                                                   \
    printf(" %s %.0f", name, t[RUNS / 2] / (per));                                                                     \
  }

static void draw(uint8_t *k, int size) {
  for (int i = 0; i < size; i++) k[i] = (uint8_t)rand();
  k[0] &= size == 66 ? 1 : 127;
}

int main(int argc, char **argv) {
  long pause = getenv("PAUSE") ? atol(getenv("PAUSE")) : 0;
  for (int i = 0; i < 200; i++) {
    double t = -now();
    other_work(pause), t += now();
    if (!i || t < pause_alone) pause_alone = t;
  }
  for (int a = argc > 1; a < argc; a++)
    for (int size = 48; size <= 66; size += 18) {
      unsigned cpu = a ? (unsigned)atoi(argv[a]) : fastp_cpu();
      fastp_init(&c, &w, size == 48 ? 384 : 521, cpu), fastp_extend(&c, &e);
      /* An ECDSA signature (r, s) on the digest under A = [d]G with R = [k]G, for s = (e + r·d)/k. With k = 1 for the
       * signer of the digest e = ρ, s = ρ + x(G)·d: a true claim for A, [ρ]G and h = x(G). */
      uint8_t one[66] = {0}, k[66], digest[66], out[132];
      one[size - 1] = 1;
      for (int i = 0; i < MANY; i++) {
        uint8_t *x = claims + 6 * size * i;
        draw(d, size), draw(k, size);
        k[0] = 0, k[size - 1] &= 128;
        fastp_public_key(&c, &w, x, d);
        for (int j = 0; j < size; j++) digest[j] = size == 48 ? k[j] : (uint8_t)(k[j] << 7 | (j + 1 < size ? k[j + 1] >> 1 : 0));
        fastp_public_key(&c, &w, x + 2 * size, k);
        fastp_sign(&c, &w, out, d, one, digest, (size_t)size);
        memcpy(x + 4 * size, out + size, (size_t)size), memcpy(x + 5 * size, out, (size_t)size);
        packed[(size + 1) * i] = 2 + (x[2 * size - 1] & 1), memcpy(packed + (size + 1) * i + 1, x, (size_t)size);
      }
      for (int i = 0; i < 16 * MANY; i++) random_bytes[i] = (uint8_t)rand();
      uint8_t *A = claims + 6 * size * (MANY - 1);
      do draw(k, size), fastp_public_key(&c, &w, out, k);
      while (out[2 * size - 1] & 1);
      fastp_sign(&c, &w, rs, d, k, digest, 48);
      for (int i = 0; i < 3; i++) fastp_multiples(&c, &e, &w, all[i], A, (int[]){2, 3, 6}[i]);
      for (int i = 0; i < 8; i++) draw(eight + size * i, size);
      printf("%d bytes, cpu %u:", size, cpu);
      TIME("ecdh", 1, fastp_ecdh(&c, &w, out, d, A, k))
      TIME("multiply", 1, fastp_multiply(&c, &e, &w, out, d, A, k))
      TIME("keygen", 1, fastp_public_key(&c, &w, out, d))
      TIME("keys8", 8, fastp_public_keys8(&c, &e, &w, points, eight))
      TIME("sign", 1, fastp_sign(&c, &w, out, d, k, digest, 48))
      TIME("sign8", 8, fastp_sign8(&c, &e, &w, points, eight, eight, claims, 48))
      TIME("check_point", 1, fastp_check_point(&c, &w, A))
      TIME("verify", 1, fastp_verify(&c, &w, A, digest, 48, rs))
      TIME("multiples2", 1, fastp_verify_multiples(&c, &e, &w, all[0], 2, digest, 48, rs))
      TIME("multiples3", 1, fastp_verify_multiples(&c, &e, &w, all[1], 3, digest, 48, rs))
      TIME("multiples6", 1, fastp_verify_multiples(&c, &e, &w, all[2], 6, digest, 48, rs))
      TIME("even", 1, fastp_verify_even(&c, &e, &w, A, digest, 48, rs))
      TIME("claim", 1, fastp_check_claim(&c, &e, &w, claims + 6 * size * (i % MANY)))
      TIME("root1", 1, fastp_decompress(&c, &e, &w, points, packed, 1))
      TIME("root2", 2, fastp_decompress(&c, &e, &w, points, packed, 2))
      TIME("root64", 64, fastp_decompress(&c, &e, &w, points, packed, 64))
      TIME("batch4", 4, fastp_check_claims(&c, &e, &w, &room, claims, random_bytes, 4))
      TIME("batch16", 16, fastp_check_claims(&c, &e, &w, &room, claims, random_bytes, 16))
      TIME("batch64", 64, fastp_check_claims(&c, &e, &w, &room, claims, random_bytes, 64))
      TIME("batch96", 96, fastp_check_claims(&c, &e, &w, &room, claims, random_bytes, 96))
      puts("");
    }
  return 0;
}
