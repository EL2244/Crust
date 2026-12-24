// gcc -O3 -march=native -fopenmp -o table table.c && ./table
// How many slots does the table need per triple? Builds tables for 4.4 and 6.7 million random triples,
// the least and the largest cap of the six parameter sets, and counts the failures.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint8_t u8;
typedef uint64_t u64;
#include "table.h"

static u64 mix(u64 z) {
  z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ z >> 27) * 0x94d049bb133111ebull;
  return z ^ z >> 31;
}
static void triple(u64 key, u64 i, u64 h[4]) { for (int j = 0; j < 4; j++) h[j] = mix((key << 32 | (4 * i + j)) * 0x9e3779b97f4a7c15ull); }

int main(int argc, char **argv) {
  int trials = argc > 1 ? atoi(argv[1]) : 100;
  u64 sizes[2] = {4400000, 6700000};
  for (int z = 0; z < 2; z++)
    for (int percent = 104; percent <= 107; percent++) {
      u64 k = sizes[z], slots = k * percent / 100, wrong = 0;
      int failed = 0;
#pragma omp parallel for reduction(+ : failed, wrong) schedule(dynamic)
      for (int trial = 0; trial < trials; trial++) {
        table t = table_new(slots);
        u64 key = 1000 * (200 * z + percent) + trial, h[4];
        int ok = 1;
        for (u64 i = 0; i < k && ok; i++) { triple(key, i, h); ok = table_add(t, equation_of(slots, h), h[3] & 1); }
        if (ok) table_solve(t);
        if (ok && trial % 20 == 0)
          for (u64 i = 0; i < k; i++) { triple(key, i, h); wrong += table_look(t.T, equation_of(slots, h)) != (int)(h[3] & 1); }
        failed += !ok;
        table_free(t);
      }
      printf("%.1f million triples, %.2f slots each: %d of %d builds fail, %d wrong lookups\n", k / 1e6, percent / 100., failed, trials, (int)wrong);
    }
}
