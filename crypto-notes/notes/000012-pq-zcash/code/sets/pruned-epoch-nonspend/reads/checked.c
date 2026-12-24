// checked.c: the checked pass on the tree of one file; n needs in passes of g = 4; rows out as wire rows (300 words each). Each reply is
// also tested with one value damaged
int seg_chk(long, const char *);
long seg_open(void *), seg_clear(const void *), seg_blk(const void *);
void seg_rec(long, char *), seg_row(const void *, const char *, void *);
#include "checked_coding.h"
int checked_rows(void *fl, const u64 *Rec, int n, const u64 *w, u64 *out, long *by) {
  if (n < 1 || n > 256) return 0;
  size_t R = seg_open(fl);
  int g = 4, C = (n + g - 1) / g, m = 24992, K = (g * m + N - 1) / N, bits = 27, grp = 8, acc = 0;
  init();
  TH = DEL / 2 - g - 1;
  widths(R, K, 4.53);
  Blk *B = calloc(K, sizeof(Blk));
  Tab T = {R, m, m / 32}, *t = &T;
  t->X = al(m);
  u32 *raw = al(4 * (size_t)C * K * N), sd[8] = {1};
  memcpy(t->salt, Rec, 32);
  double t0, tq = 0, ta = 0;
  Pub *p = pub(sd, R);
  long cl = seg_clear(Rec);
  if (cl < 0) return 0;
  Qry **q = malloc(8 * C);
  u32 sel[64][4], ks[64][8];
  int us[64] = {0};
  for (int i = 0; i < C; i++) {
    q[i] = malloc(sizeof(Qry));
    q[i]->q = aligned_alloc(64, 4 * R);
    rb(ks[i], 32);
    t0 = now();
    for (int j = i * g; j < i * g + g && j < n; j++) {
      u32 x = seg_blk(w + 4 * j);
      int k = 0;
      while (k < us[i] && sel[i][k] != x) k++;
      if (k == us[i]) sel[i][us[i]++] = x;
    }
    keys(p, q[i], ks[i], 1);
    enc(p, q[i], ks[i], 2, sel[i], us[i], bits);
    tq += now() - t0;
  }
  for (int b = 0; b < K; b += grp) {
    int nb = K - b < grp ? K - b : grp;
    for (int l = 0; l < nb; l++) B[b + l].D = B[l].D, B[b + l].U = B[l].U;
    fill(t, B + b, b, nb);
    prep(p, B + b, nb);
    t0 = now();
    answer(p, B + b, nb, q, C, bits, raw + (size_t)b * N, K);
    ta += now() - t0;
  }
  double *as = al(8 * K * N), *f = al(8 * K * N);
  u16 *bp = al(2 * K * N);
  u8 *X = al(K * N);
  int bad = 0;
  for (int d = 1; d >= 0; d--)
    for (int i = 0; i < C; i++) {
      rnd12(bp, raw + (size_t)i * K * N, K * N);
      if (d) bp[777 * (i + 1)] ^= 64;
      t0 = now();
      phase(q[i], B, K, as);
      smudge(f, K * N, SGF, ks[i], 3);
      int ok = finish(t, q[i], sel[i], us[i], K, as, bp, f, X);
      if (d) {
        bad += ok;
        continue;
      }
      acc += ok;
      if (ok)
        for (int j = i * g; j < i * g + g && j < n; j++) {
          int k = 0;
          while (sel[i][k] != seg_blk(w + 4 * j)) k++;
          seg_row(w + 4 * j, X + k * m, out + 300 * j);
        }
      tq += now() - t0;
    }
  by[0] = C * (R * bits / 8 + TK * N * 4);
  by[1] = C * K * N * BB / 8 + K * N * 4 + cl;
  printf(
      "  checked pass: %d needs, %d passes on %zu x %d B; up %ld, down %ld KB; client %.0f ms, server %.0f ms (cohort %d), preprocess %.0f s; accepted %d/%d, damaged replies accepted %d/%d\n",
      n, C, R, m, by[0] / 1000, by[1] / 1000, tq * 1e3, ta * 1e3, C, T_code + T_h + T_c + T_u, acc, C, bad, C);
  for (int l = 0; l < grp; l++) free(B[l].D), free(B[l].U);
  wsfree();
  return acc == C && !bad;
}
