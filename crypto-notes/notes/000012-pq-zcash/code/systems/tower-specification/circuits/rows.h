/* The rows of a circuit file, evaluated on a table. */
#pragma once
#include <stdio.h>
#include <stdlib.h>
#include "witness.h"
typedef uint64_t u64;

typedef struct { u64 *file, *list[64], blocks, words, lg, first_lane; } circuit;
typedef struct { uint32_t plain, kind, row, lane; } row_id; /* kind 0 product, 1 linear, 2 sum of eight */

static u64 *read_words(const char *name, long *n) {
  FILE *f = fopen(name, "rb");
  if (!f) fprintf(stderr, "cannot read %s\n", name), exit(2);
  fseek(f, 0, SEEK_END), *n = ftell(f) / 8, rewind(f);
  u64 *x = malloc(8 * *n + 8);
  if (fread(x, 8, *n, f) != (size_t)*n) exit(2);
  fclose(f);
  return x;
}
static circuit read_circuit(const char *name) {
  long n;
  circuit c = {read_words(name, &n)};
  u64 *p = c.file + 8;
  c.blocks = c.file[2], c.words = c.file[3], c.lg = c.file[4], c.first_lane = c.file[5];
  for (int s = 0; s < 64; s++) c.list[s] = p, p += 2 + p[0] + 4 * p[1];
  return c;
}
/* the place in a table of the word that an entry names */
static u64 place(const circuit *c, u64 column, u64 lane) {
  u64 b = column >> 8;
  return (b + (b >= c->first_lane ? lane : 0)) * c->words + (column & 255) - W_T;
}
static void form(const circuit *c, const u64 *table, int s, row_id r, u64 *o) {
  const u64 *m = c->list[32 * r.plain + s], *e = m + 2 + m[0];
  o[0] = o[1] = o[2] = 0;
  for (u64 i = r.row ? m[1 + r.row] : 0; i < m[2 + r.row]; i++)
    for (int j = 0; j < 3; j++) o[j] ^= wc_mul(table[place(c, e[4 * i], r.lane)], e[4 * i + 1 + j]);
}
static int row_holds(const circuit *c, const u64 *table, row_id r) {
  u64 v[3], a[3], b[3];
  form(c, table, r.kind == 0 ? 2 : r.kind == 1 ? 3 : 8, r, v);
  for (int i = 0; i < (r.kind == 0 ? 1 : r.kind == 1 ? 0 : 8); i++) {
    u64 s[5] = {0};
    form(c, table, r.kind ? 16 + i : 0, r, a), form(c, table, r.kind ? 24 + i : 1, r, b);
    for (int p = 0; p < 3; p++) for (int q = 0; q < 3; q++) s[p + q] ^= wc_mul(a[p], b[q]);
    v[0] ^= s[0] ^ s[3], v[1] ^= s[1] ^ s[3] ^ s[4], v[2] ^= s[2] ^ s[4];
  }
  return !(v[0] | v[1] | v[2]);
}
static u64 rows_of(const circuit *c, int plain, int kind) { return c->list[32 * plain + (kind == 0 ? 2 : kind == 1 ? 3 : 8)][0]; }
#define EACH_ROW(c, r)                                                      \
  for (r.plain = 0; r.plain < 2; r.plain++)                                 \
    for (r.kind = 0; r.kind < 3; r.kind++)                                  \
      for (r.lane = 0; r.lane < (r.plain ? 1 : 1u << (c)->lg); r.lane++)    \
        for (r.row = 0; r.row < rows_of(c, r.plain, r.kind); r.row++)
/* the number of false rows, false blocks and wrong public words */
static long faults_in(const circuit *c, const u64 *table) {
  long bad = (table[COL_ONE - W_T] != 1) + (table[COL_ID - W_T] != c->file[0]) + !!table[COL_ID + 1 - W_T] + !!table[COL_ID + 2 - W_T];
  row_id r;
  EACH_ROW(c, r) bad += !row_holds(c, table, r);
  for (u64 b = 0; b < c->blocks; b++) bad += !wc_block_holds(table + b * c->words);
  return bad;
}
