// server_rates [entries] : times the server's side of the checked pass on one core, at the shape of a full epoch tree.
// Builds all the blocks of a table of random entries, then answers cohorts of queries that share each scan of eight blocks.
// The last line gives the four rates that read_costs.py takes as inputs.
static char *records;
enum { ENTRY = 24992, SLOTS = 4, DISTINCT = 256, GROUP = 8 };
int seg_chk(long i, const char *x) { return 0; }
void seg_rec(long i, char *out);
#include "checked_coding.h"
void seg_rec(long i, char *out) { memcpy(out, records + i % DISTINCT * ENTRY, ENTRY); }

// A query of the right form with random contents: the server's work does not depend on them.
static Qry *random_query(size_t rows, u32 number, int bits) {
  Qry *q = al(sizeof(Qry));
  u32 seed[8] = {2, number};
  q->q = al(4 * rows);
  xof(q->q, 4 * rows, seed, 0, 0, 0);
  for (size_t i = 0; i < rows; i++) q->q[i] &= ~0u << (32 - bits);
  xof(q->y1, sizeof q->y1, seed, 1, 0, 0);
  xof(q->y2, sizeof q->y2, seed, 2, 0, 0);
  for (int k = 0; k < 4; k++)
    for (int i = 0; i < N; i++) q->y2[k][i] /= 4;
  return q;
}

// Seconds for the product of the table's blocks with a cohort's queries, without the packing.
static double time_scan(const Pub *p, const Blk *B, Qry **q, int C, int bits) {
  const u32 *v[64];
  for (int c = 0; c < C; c++) v[c] = q[c]->q;
  Co cohort_q = cohort(v, C, p->rows, 0, bits);
  u32 *Y = al(4 * (size_t)N * (C + VL));
  double t0 = now();
  for (int b = 0; b < GROUP; b++) {
    memset(Y, 0, 4 * (size_t)N * C);
    scan(B[b].D, &cohort_q, Y);
  }
  t0 = now() - t0;
  cofree(&cohort_q);
  free(Y);
  return t0;
}

int main(int argc, char **argv) {
  size_t rows = argc > 1 ? atol(argv[1]) / N * N : 79 * N;
  if (!rows || rows > 1 << 30) return puts("usage: server_rates [entries]"), 2;
  int blocks = (SLOTS * ENTRY + N - 1) / N, bits = 27;
  init();
  u32 seed[8] = {1};
  records = al((size_t)DISTINCT * ENTRY);
  xof(records, (size_t)DISTINCT * ENTRY, seed, 9, 0, 0);
  Tab table = {rows, ENTRY, ENTRY / 32};
  table.X = al(ENTRY);
  Pub *p = pub(seed, rows);
  Blk *B = calloc(blocks, sizeof(Blk));
  for (int b = 0; b < blocks; b += GROUP) { // the blocks of each group reuse the memory of the first
    int nb = blocks - b < GROUP ? blocks - b : GROUP;
    for (int l = 0; l < nb; l++) B[b + l].D = B[l].D, B[b + l].U = B[l].U;
    fill(&table, B + b, b, nb);
    prep(p, B + b, nb);
  }
  double bytes = (double)rows * N, per_byte = (T_code + T_h) / (bytes * blocks), per_block = (T_c + T_u) / blocks;
  printf("table: %zu entries of %d bytes, %d slots, %d blocks of %.0f MB\n", rows, ENTRY, SLOTS, blocks, bytes / 1e6);
  printf("build: coding %.1f s, products with W1 %.1f s, packing chain %.1f s, key matrices %.1f s\n", T_code, T_h, T_c, T_u);

  Qry *q[64];
  for (int c = 0; c < 64; c++) q[c] = random_query(rows, c, bits);
  u32 *raw = al(4 * (size_t)64 * GROUP * N);
  double rate = 0, packing = 0, alone = 0;
  printf("cohort  scan GB/s  ms per query and block: scan, packing, all  one pass, s  cost of a lone query over this\n");
  for (int C = 1; C <= 64; C *= 2) {
    double scan_s = 1e9, all_s = 1e9;
    for (int run = 0; run < 3; run++) {
      double t = time_scan(p, B, q, C, bits);
      scan_s = t < scan_s ? t : scan_s;
      t = now();
      answer(p, B, GROUP, q, C, bits, raw, GROUP);
      t = now() - t;
      all_s = t < all_s ? t : all_s;
    }
    scan_s /= C * GROUP, all_s /= C * GROUP;
    if (C == 1) alone = all_s;
    printf("%6d  %9.1f  %28.2f %8.2f %5.2f  %11.2f  %.1f\n", C, bytes / scan_s / 1e9, scan_s * 1e3, (all_s - scan_s) * 1e3, all_s * 1e3,
           all_s * blocks, alone / all_s);
    if (C == 32) rate = bytes / scan_s, packing = (all_s - scan_s) * rate;
  }
  printf("rates: scan %.3g bytes/s, packing %.3g bytes of scan per block, build %.3g s/byte and %.3g s/block\n", rate, packing, per_byte,
         per_block);
}
