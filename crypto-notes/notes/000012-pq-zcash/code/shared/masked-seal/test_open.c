// Steps 0 and 7 to 9 alone, on a random table, a random weight and a random form on the pads.
// test_open [slots ...]: an honest run, flipped bits, false claims, cheating provers, forced stops and bad parameters, for each format named (all by default). TIME=1 prints times, FAULTS=n sets the number of flips.
#define TEST
#include <malloc.h>
#include "hash.c"
#include "format.c"
#include "keys.c"
#include "open.c"
#include "formats.h"
static u64 rs = 1; static u64 rnd(void) { u64 z = rs += 0x9e3779b97f4a7c15; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9; z = (z ^ z >> 27) * 0x94d049bb133111eb; return z ^ z >> 31; }
static F rf(void) { return _mm_set_epi64x(rnd(), rnd()); }
static double cpu(void) { struct timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static Claim c0, c; static Weight W; static F X[2][128][32]; static Format f; static Table T; static Dg sid; static u8 proof[1 << 18];
static u64 cap;
static size_t run(int prover, size_t len) {
  static Tr t; t.prover = prover; t.b = proof; t.len = len; tr_start(&t, sid); t.budget = cap ? cap : grind_budget(&f);
  if (setjmp(t.out)) return 0;
  Commit *C = commit0(&t, &f, prover ? &T : 0); c = c0; opening(&t, &f, C, &c, &W, X);
  return prover || t.pos == len ? t.pos : 0;
}
// X, bit by bit: one lane of 64 bits is the byte e of eight rows
static void true_sums(void) {
  int pb = f.ub - 7; memset(X, 0, sizeof X);
#pragma omp parallel for collapse(2)
  for (int s = 0; s < 2; s++) for (int q = 0; q < 64; q++) { F e[512], (*bin)[256] = zmem(8 * sizeof *bin); eqlo(W.pt[s] + 7, pb, e);
    for (int u = f.MU - 1; u < W.nh; u++) for (int i = 0; i < 1 << pb; i++) { F w = fm(e[i], W.h[s][u]); u64 l = T.f[((size_t)u << pb) + i][q]; for (int r = 0; r < 8; r++) bin[r][l >> 8 * r & 255] = fx(bin[r][l >> 8 * r & 255], w); }
    for (int r = 0; r < 8; r++) for (int b = 0; b < 8; b++) for (int v = 0; v < 256; v++) if (v >> b & 1) X[s][q / 4 * 8 + r][q % 4 * 8 + b] = fx(X[s][q / 4 * 8 + r][q % 4 * 8 + b], bin[r][v]);
    free(bin); }
}
// how many of the levels that break one condition of Lemma 3 pass the test
static int broken(int l, const u64 ad[5]) {
  int n = 0, last = l == f.nlv - 1;
  for (int i = 0; i < (last ? 4 : 8); i++) { Format h = f; Level *q = h.lv + l; u64 a[5]; memcpy(a, ad, 40);
    if (last) switch (i) {
      case 0: q->t--; break;
      case 1: q->r0--; break;
      case 2: q->N = 64 * (q->k / 64 + 4), q->t = 96, q->gq = 24, q->gf = 20, q->r0 = 8, a[0] = q->k + 24; break;   // A = k + 3 r
      case 3: q->np = 1; }
    else switch (i) {
      case 0: q->t--; break;
      case 1: q->gf--; break;
      case 2: a[3]--; break;
      case 3: a[4] = 1; break;
      case 4: a[1] = (a[0] - q->k) / (q->R + 1) + 1, q->t = 96; break;
      case 5: if (l) continue; q->gf = 20, a[3] = ~0u, a[2] = a[4] = 1 << 18; break;   // the bound q - 1 in test 3
      case 6: q->np--; break;
      case 7: q->nv = lg(q->k) - 1; }
    if (level_test(&h, l, a)) n++, printf("level %d passes with fault %d\n", l, i); }
  return n;
}
int main(int argc, char **argv) {
  mallopt(M_MMAP_THRESHOLD, 1 << 30); mallopt(M_TRIM_THRESHOLD, -1); seal_init(); encode_init(); int flips = getenv("FAULTS") ? atoi(getenv("FAULTS")) : 200, bad = 0, ran = 0;
  for (int i = 0; i < NF; i++) {
    int want = argc < 2; for (int a = 1; a < argc; a++) want |= atoi(argv[a]) == TABLE[i].n;
    if (!want) continue;
    ran++;
    format_fill(&f, i, TABLE[i].n, MARGIN, TABLE[i].hb, POSITIONS, TABLE[i].nlv, TABLE[i].lv);
    int lemma = 1;
    for (int l = 0; l < f.nlv; l++) { const Level *q = f.lv + l; u64 ad[5] = {TABLE[i].ad[l][0], TABLE[i].ad[l][1], TABLE[i].ad[l][2]}, a = ad[0];
      if (l < f.nlv - 1) { ad[3] = (u128)q->N * (a - q->k + 1) / ((u128)a * a - (u128)q->N * (q->k - 1)); ad[4] = (((u128)(ad[1] + 1) << q->gf) - q->N) / (ad[1] + 1) - ad[2] - 1 - q->R - (l ? 0 : 2); }
      int ok = level_test(&f, l, ad); lemma &= ok && !broken(l, ad); }
    size_t k = f.lv[0].k, used; W.nh = f.MU + f.blk * f.NU; used = (size_t)W.nh << (f.ub - 7);
    T.f = zmem(512 * k); T.pi = mem(16 * k); u64 k2[8]; for (int j = 0; j < 8; j++) k2[j] = rnd(); for (int j = 0; j < 4; j++) sid.w[j] = rnd();
    for (size_t j = RING; j < used; j++) for (int w = 0; w < 64; w++) T.f[j][w] = rnd();
    for (int s = 0; s < 2; s++) { W.h[s] = zmem(16 * W.nh); for (int j = 0; j < f.ub; j++) W.pt[s][j] = rf(); for (int u = f.MU - !s; u < W.nh; u++) W.h[s][u] = rf(); }
    for (int j = 0; j < 33; j++) W.sg[j] = rf();
    double t0 = cpu(); masks(&f, &T, k2, sid); double tm = cpu() - t0; if (!getenv("NOSUMS")) true_sums();
    memset(&c0, 0, sizeof c0); c0.pi = T.pi; F v = F0, lam[PADS], e[128];
    for (int j = 0; j < 1500; j++) { cl_take(&c0, rf(), F0); if (j % 2) cl_scale(&c0, rf()); }
    for (int s = 0; s < 2; s++) { eqlo(W.pt[s], 7, e); for (int r = 0; r < 128; r++) for (int b = 0; b < 32; b++) { F x = fm(e[r], X[s][r][b]); for (int j = 0; j < 32; j++) v = fx(v, fm(fm(W.sg[j], SYM[b]), x)), x = fs(x); } }
    cl_form(&c0, lam); c0.v = fx(v, fdot(lam, T.pi + LOW, PADS));
    if (getenv("WARM")) run(1, sizeof proof);
    t0 = cpu(); size_t len = run(1, sizeof proof); double tp = cpu() - t0 + tm;
    int ok = len && run(0, len) == len, pass = 0; u64 n0 = nanos(); for (int j = 0; j < 20; j++) run(0, len); double tv = (nanos() - n0) / 2e7;
    for (int j = 0; j < flips; j++) { size_t b = rnd() % (8 * len); proof[b / 8] ^= 1 << b % 8; pass += !!run(0, len); proof[b / 8] ^= 1 << b % 8; }
    pass += !!run(0, len - 1) + !!run(0, len + 1);
    F keep = c0.v; c0.v = fx(keep, F1); pass += !!run(0, len); c0.v = keep;                                   // another claim
    if (f.n <= 128) {
      // the prover stops: no weight on the ring unit (H2), the cap, a repeated point or a coordinate 1 (H4)
      F w0 = W.h[0][f.MU - 1]; W.h[0][f.MU - 1] = F0; pass += !!run(1, sizeof proof); W.h[0][f.MU - 1] = w0; cap = 4096; pass += !!run(1, sizeof proof); cap = 0;
      static Commit C; u64 x[3] = {5, 77, 77}; for (int p = 0; p < 14; p++) { for (int j = 0; j < 32; j++) C.zeta[0][p][j] = rf(); C.zeta[0][p][16] = omega(p); C.zeta[0][p][17] = omega(p / 2); }
      F y = rf(); pass += !test_low(&C, &f, x, 2, &y) + test_low(&C, &f, x, 3, &y); y = F0; pass += test_low(&C, &f, x, 2, &y);
      C.zeta[0][3][8] = omega(9); for (int j = 9; j < 16; j++) C.zeta[0][3][j] = omega(j); pass += test_low(&C, &f, x, 0, 0);
      for (CHEAT = 1; CHEAT < CHEATS; CHEAT++) for (AT = 0; AT < 25; AT++) if (applies(&f)) { size_t l = run(1, sizeof proof); pass += !l || run(0, l); }
      CHEAT = 0;
      T.f[used - 5][7] ^= 4; size_t l2 = run(1, sizeof proof); pass += !l2 || run(0, l2); T.f[used - 5][7] ^= 4;   // another table behind the same sums
      X[1][3][5] = fx(X[1][3][5], F1); l2 = run(1, sizeof proof); pass += !l2 || run(0, l2);                        // false sums
    }
    printf("slots %d: Lemma 3 %s, honest %s, %zu bytes, faulty accepted %d", f.n, lemma ? "holds" : "FAILS", ok ? "accepted" : "REFUSED", len, pass);
    if (getenv("TIME")) printf(", prove %.3f s, verify %.3f ms", tp, tv);
    printf("\n"); fflush(stdout); bad |= !ok || pass || !lemma; free(T.f); free(T.pi); free(W.h[0]); free(W.h[1]);
  }
  if (argc > 1 && ran != argc - 1) { fprintf(stderr, "a number of slots has no format, or is given twice\n"); return 2; }
  return bad;
}
