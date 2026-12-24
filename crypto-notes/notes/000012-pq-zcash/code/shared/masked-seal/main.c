// seal admit  IMAGE LIST RECORDS WITNESS      checks the wallet proofs and writes their committed lanes
// seal prove  IMAGE LIST WITNESS SEAL [runs]  makes a seal (environment: SEED fixes the randomness, for tests; LAYERS prints the parts of step 4)
//   The secret and the salt are drawn afresh from the system. A block producer keeps a secret of its own and takes the salt from the chain.
// seal verify IMAGE LIST SEAL [runs]
#include <sys/random.h>
#include <sys/resource.h>
#include <malloc.h>
#include "seal.c"
static u8 *slurp(const char *p, size_t *n) { FILE *f = fopen(p, "rb"); if (!f) { perror(p); exit(2); } fseek(f, 0, SEEK_END); *n = ftell(f); rewind(f); u8 *b = mem(*n + 64); if (fread(b, 1, *n, f) != *n) exit(2); fclose(f); return b; }
static void spit(const char *p, const void *b, size_t n) { FILE *f = fopen(p, "wb"); if (!f || fwrite(b, 1, n, f) != n) { perror(p); exit(2); } fclose(f); }
static double cpu(void) { struct timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static int cmpd(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
int main(int c, char **a) {
  if (c < 5) { fprintf(stderr, "usage: see main.c\n"); return 2; }
  static Image I; List L; size_t n, nl, nw; mallopt(M_MMAP_MAX, 0); mallopt(M_TRIM_THRESHOLD, -1);   // keep freed memory for the next run
  seal_start(); double t0 = cpu(); u8 *m = slurp(a[2], &n);
  if (!seal_load(&I, m, n)) return 2;
  double load = cpu() - t0; u8 *l = slurp(a[3], &nl); if (!read_list(&I, &L, l, nl)) { printf("list refused\n"); return 1; }
  u8 *w = slurp(a[4], &nw); double t[64], wall[64];
  if (!strcmp(a[1], "admit")) { size_t rl = (size_t)I.V.rl + I.S.rl; if (nw < rl * L.nc || c < 6) return 2;
    u64 *W = mem(8l * I.Z * L.nc); int bad = 0; t0 = cpu();
#pragma omp parallel for schedule(dynamic) reduction(+ : bad)
    for (u32 i = 0; i < L.nc; i++) bad += !admit(&I, &L, i, w + rl * i, w + rl * i + I.V.rl, W + (size_t)I.Z * i);
    printf("groups %u refused %d ms/group %.2f\n", L.nc, bad, (cpu() - t0) * 1e3 / L.nc); spit(a[5], W, 8l * I.Z * L.nc); return !!bad; }
  if (!strcmp(a[1], "prove")) { if (nw != 8l * I.Z * L.nc || c < 6) return 2;
    int runs = c > 6 ? atoi(a[6]) : 1; if (runs < 1 || runs > 64) return 2; u8 o[4][56], sec[32], salt[32], *out = mem(1 << 19); size_t len = 0, nx; u8 *x = slurp("/proc/self/exe", &nx); Dg code = code_digest(x, nx); prover_load(&I); if (getenv("LAYERS")) printf("wires %u evaluated %u factors %u registers %u\n", I.P.nw, NCODE, NFAC, NREG);
    for (int r = 0; r < runs; r++) { memset(PT, 0, sizeof PT);
      if (getenv("SEED")) memset(o, atoi(getenv("SEED")) + r, sizeof o), memset(sec, 1, 32), memset(salt, 2, 32), code = (Dg){{0}};
      else if (getrandom(o, sizeof o, 0) + getrandom(sec, 32, 0) + getrandom(salt, 32, 0) != sizeof o + 64) return 2;
      u64 w0 = nanos(); t0 = cpu(); len = seal_prove(&I, &L, (u64 *)w, salt, o, sec, code, out); t[r] = cpu() - t0; wall[r] = (nanos() - w0) * 1e-9;
      printf("slots %d groups %u bytes %zu core-seconds %.3f wall %.3f | witness %.3f commit %.3f stages %.3f split %.3f layers %.3f batching %.3f opening %.3f check %.3f\n", L.f->n, L.nc, len, t[r], wall[r], PT[0], PT[1], PT[2], PT[3], PT[4] + PT[8] + PT[9] + PT[10] + PT[11] + PT[12], PT[5], PT[6], PT[7]); if (getenv("LAYERS")) printf("layers: grid %.3f points %.3f differences %.3f words %.3f folds %.3f\n", PT[8], PT[9], PT[10], PT[11], PT[12]); }
    struct rusage u; getrusage(RUSAGE_SELF, &u);
    if (runs > 1) qsort(t + 1, runs - 1, 8, cmpd), qsort(wall + 1, runs - 1, 8, cmpd), printf("after the first run: median core-seconds %.3f wall %.3f; peak MB %ld\n", t[1 + (runs - 1) / 2], wall[1 + (runs - 1) / 2], u.ru_maxrss >> 10);
    if (!len) { printf("no seal\n"); return 1; }
    spit(a[5], out, len); return 0; }
  int runs = c > 5 ? atoi(a[5]) : 1, ok = 0; if (runs < 1 || runs > 64) return 2;
  for (int r = 0; r < runs; r++) { t0 = cpu(); ok = read_list(&I, &L, l, nl) && seal_verify(&I, &L, w, nw); t[r] = cpu() - t0; }
  qsort(t, runs, 8, cmpd); printf("%s", ok ? "accepted" : "refused"); if (runs > 1) printf(" load %.3f s (%zu MB), verify fastest %.2f ms median %.2f ms", load, n / 1000000, t[0] * 1e3, t[runs / 2] * 1e3);
  printf("\n"); return !ok;
}
