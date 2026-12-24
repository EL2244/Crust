/* fill PROGRAM TABLES INPUT.. : writes one table for each record of the input files.
   The parts of the circuit read their inputs in order; a file holds the inputs of as many parts as the number after a colon says (default 1). */
#include "witness.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

int main(int argc, char **argv) {
  wc_program *p = argc > 3 ? wc_load(argv[1]) : 0;
  if (!p) return fprintf(stderr, "fill PROGRAM TABLES INPUT[:PARTS]..\n"), 2;
  FILE *out = fopen(argv[2], "wb"), *in[64];
  uint64_t *x[64], part = 0, *values = malloc(8 * p->values), *table = malloc(8 * p->blocks * p->words);
  for (int i = 3; i < argc; i++) {
    char *colon = strchr(argv[i], ':');
    int n = colon ? atoi(colon + 1) : 1;
    if (colon) *colon = 0;
    FILE *f = fopen(argv[i], "rb");
    if (!f) return fprintf(stderr, "cannot read %s\n", argv[i]), 2;
    for (; n > 0 && part < p->parts; n--, part++) in[part] = f, x[part] = malloc(8 * p->inputs[part] + 8);
  }
  if (part != p->parts) return fprintf(stderr, "the circuit has %lu parts\n", (unsigned long)p->parts), 2;
  long records = 0, refused = 0;
  double time = 0;
  for (;; records++) {
    int ok = 1;
    for (uint64_t i = 0; i < part; i++) ok &= fread(x[i], 8, p->inputs[i], in[i]) == p->inputs[i];
    if (!ok) break;
    const char *name = 0;
    clock_t t = clock();
    long bad = wc_fill(p, (const uint64_t *const *)x, values, table, &name);
    time += clock() - t;
    if (bad) printf("record %ld: %ld false checks, first %s\n", records, bad, name), refused++;
    fwrite(table, 8, p->blocks * p->words, out);
  }
  fclose(out);
  printf("%ld tables of %lu blocks, %ld with false checks\n", records, (unsigned long)p->blocks, refused);
  fprintf(stderr, "%.0f us a table\n", records ? 1e6 * time / CLOCKS_PER_SEC / records : 0.);
  return refused != 0;
}
