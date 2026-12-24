/* Runs the lines "sign curve d k digest rs", "verify curve Q digest rs ok", "base curve k R", "mul curve k P R"
 * (x of R alone), "ecdh curve k P x" and "check curve P ok" of the files named, for each choice of code. */
#include "choices.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static fastp_work work;
static fastp_curve curves[2];
static fastp_extra extras[2];
static fastp_key prepared;
static char prepared_for[300]; /* the key in prepared, as text */

static size_t unhex(uint8_t *b, const char *s) {
  size_t n = 0;
  for (unsigned x; sscanf(s + 2 * n, "%2x", &x) == 1 && n < 400;) b[n++] = (uint8_t)x;
  return n;
}

static const char *const orders[2] = {
    "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
    "01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
    "fa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409"};

/* The cases of each file that have to run. */
static const struct { const char *file; int count; } counts[] = {{"edge_ecdsa", 2153}, {"edge_group", 3602},
    {"nist", 516}, {"rfc", 108}, {"slow", 0}, {"wycheproof_ecdh", 1435}, {"wycheproof_ecdsa", 2616}};

static int expected(const char *path) {
  for (size_t i = 0; i < sizeof counts / sizeof *counts; i++)
    if (strstr(path, counts[i].file)) return counts[i].count;
  return -1;
}

static uint8_t out[200]; /* with room to see writes behind the output */

/* The result does not depend on the seed: zeros, ones or any. */
static const uint8_t *seed(void) {
  static uint8_t b[32];
  for (int i = 0, kind = rand() % 8; i < 32; i++) b[i] = (uint8_t)(kind < 2 ? -kind : rand());
  return b;
}

static int line(char *text) {
  char *w[6] = {"", "", "", "", "", ""};
  uint8_t a[4][400], zero[132] = {0};
  size_t n[4], size;
  int count = 0;
  for (char *t = strtok(text, " \n"); t && count < 6; t = strtok(0, " \n")) w[count++] = t;
  if (count < 4 || w[1][0] != 'p') return -1;
  const fastp_curve *c = &curves[w[1][1] == '5'];
  const fastp_extra *e = &extras[w[1][1] == '5'];
  static uint8_t multiples[6 * 132], both[132];
  static int refuses; /* multiples */
  size = w[1][1] == '5' ? 66 : 48;
  for (int i = 0; i < 4; i++) n[i] = unhex(a[i], w[2 + i]);
  if (!strcmp(w[0], "check")) {
    *prepared_for = 0;
    if (n[0] != 2 * size) return -1;
    int want = strcmp(w[3], "ok") != 0;
    a[1][0] = 2 + (a[0][2 * size - 1] & 1), memcpy(a[1] + 1, a[0], size);
    if (!want && (fastp_decompress(c, e, &work, both, a[1], 1) || memcmp(both, a[0], 2 * size))) return 1;
    return fastp_prepare_key(c, &work, &prepared, a[0]) != want || fastp_check_point(c, &work, a[0]) != want;
  }
  if (!strcmp(w[0], "verify")) {
    if (n[0] != 2 * size || n[2] != 2 * size) return -1;
    if (strcmp(prepared_for, w[2])) {
      strcpy(prepared_for, w[2]), fastp_prepare_key(c, &work, &prepared, a[0]);
      refuses = fastp_multiples(c, e, &work, multiples, a[0], 6);
    }
    memcpy(a[3], multiples, 2 * size), memcpy(a[3] + 2 * size, multiples + 6 * size, 2 * size); /* the two of count 2 */
    int want = strcmp(w[5], "ok") != 0;
    return fastp_verify(c, &work, a[0], a[1], n[1], a[2]) != want ||
           fastp_verify_prepared(c, &work, &prepared, a[1], n[1], a[2]) != want ||
           fastp_verify_even(c, e, &work, a[0], a[1], n[1], a[2]) != want || refuses > want ||
           fastp_verify_multiples(c, e, &work, multiples, 6, a[1], n[1], a[2]) != want ||
           fastp_verify_multiples(c, e, &work, a[3], 2, a[1], n[1], a[2]) != want;
  }
  if (n[0] != size) return -1;
  if (!strcmp(w[0], "sign")) {
    int status = fastp_sign(c, &work, out, a[0], a[1], a[2], n[2]);
    if (status != (n[3] != 2 * size) || memcmp(out, status ? zero : a[3], 2 * size)) return 1;
    uint8_t *over = a[status ? 0 : a[3][size - 1] % 3] + 1; /* the output may overlap an input */
    return fastp_sign(c, &work, over, a[0], a[1], a[2], n[2]) != status || memcmp(out, over, 2 * size);
  }
  /* These files take scalars modulo n, and this code refuses those outside [1, n − 1]. */
  uint8_t order[66];
  unhex(order, orders[size == 66]);
  int refused = fastp_public_key(c, &work, out, a[0]);
  if (refused != (!memcmp(a[0], zero, size) || memcmp(a[0], order, size) >= 0)) return 1;
  if (!strcmp(w[0], "base"))
    return refused ? memcmp(out, zero, 2 * size) != 0 : n[1] != 2 * size || memcmp(out, a[1], 2 * size);
  int ecdh = !strcmp(w[0], "ecdh");
  if ((!ecdh && strcmp(w[0], "mul")) || n[1] != 2 * size + (size_t)ecdh || (ecdh && a[1][0] != 4)) return -1;
  int status = fastp_ecdh(c, &work, out, a[0], a[1] + ecdh, seed());
  if (status != (refused || n[2] < size) || memcmp(out, status ? zero : a[2], size)) return 1;
  if (fastp_multiply(c, e, &work, both, a[0], a[1] + ecdh, seed()) != status ||
      memcmp(both, status ? zero : a[2], ecdh || n[2] < 2 * size ? size : 2 * size))
    return 1;
  static fastp_peer peer;
  static int turn;
  if (turn++ % 8) return 0;
  fastp_prepare_peer(c, &work, &peer, a[1] + ecdh, seed());
  if (fastp_ecdh_prepared(c, &work, out, a[0], &peer) != status || memcmp(out, status ? zero : a[2], size)) return 1;
  return fastp_ecdh(c, &work, a[1] + 3, a[0], a[1] + ecdh, seed()) != status || memcmp(out, a[1] + 3, size);
}

int main(int argc, char **argv) {
  int few = !strcmp(argv[argc - 1], "few"); /* not all files are named */
  argc -= few;
  unsigned sets[CHOICES];
  int number = choices(sets);
  uint8_t none[132] = {1};
  int failed = !fastp_init(&curves[0], &work, 512, 0) + !fastp_sign(&curves[0], &work, none, none, none, none, 64);
  for (int s = 0; s < number; s++) {
    fastp_init(&curves[0], &work, 384, sets[s]);
    fastp_init(&curves[1], &work, 521, sets[s]);
    for (int i = 0; i < 2; i++) fastp_extend(&curves[i], &extras[i]);
    *prepared_for = 0;
    int count = 0, skipped = 0;
    for (int i = 1; i < argc; i++) {
      static char text[4000], copy[4000];
      FILE *f = fopen(argv[i], "r");
      if (!f) return 2;
      int before = count;
      while (fgets(text, sizeof text, f)) {
        strcpy(copy, text);
        memset(out, 7, sizeof out);
        int r = line(text);
        if (r == 0) r = out[strstr(copy, " p521 ") ? 132 : 96] != 7;
        count += r >= 0;
        skipped += r < 0 && copy[0] != '#' && strchr(copy, ' ');
        if (r > 0 && failed++ < 5) printf("cpu %u: %s", sets[s], copy);
      }
      fclose(f);
      if (count - before != expected(argv[i])) failed++, printf("%s: %d cases ran\n", argv[i], count - before);
    }
    printf("cpu %u: %d vectors, %d failed, %d in encodings that this interface lacks\n", sets[s], count, failed,
           skipped);
    if (!few && argc - 1 != sizeof counts / sizeof *counts) failed++, puts("files are missing");
  }
  return failed != 0;
}
