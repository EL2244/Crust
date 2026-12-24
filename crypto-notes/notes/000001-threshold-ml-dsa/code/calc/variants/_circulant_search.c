// A random search over chains with up to four outputs (proofs/cores-circulant.md, section 1). Outputs are drawn one after the other, and a draw stays if the code so far bears f.
// An inner step reads the step before it, another step of its output, or the pool: vectors k to t - 1 and, from earlier outputs, their inner steps and first vectors.
// The test is the search on all sets of proofs/large-lines.md, section 2, after sums of up to three lines. Binary chains have plus signs and bear f modulo 2 and q, the others modulo q.
// usage: circulant_search M f t plan weight sum twos binary draws tries seed [all]
//   plan: inner steps of each output, as 5,2.  weight, sum: caps on the weight of a line (at most 42) and on the sum over the outputs.  twos: steps with a factor 2, in percent.
//   draws: the budget, over all outputs.  tries: draws for a later output after each earlier one that stays.  After each chain the cap on the sum goes under its sum, and a negative seed stops at the first chain.
//   It prints the chains and, at the end and four times in the first million draws, all draws, those tested on all sets, the draws and stays of each output, and the chains.
//   all: prints each draw of the last output under the caps, with the verdict.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define Q 8380417
#define ROWS 104
#define COLS 256
typedef struct { int i, j, e, s, h; } Step;
static int M, f, k, t, W, sum_cap, twos, binary, once, all, plan[4], outs[4], lim[32], cols, v[40][10][64];      // v: each vector on the t first ones, written twice in a row
static long draws, used, tries, tested, drawn[4], stayed[4], found;
static Step st[32];
static uint64_t seed;
static int draw(int n) { uint64_t z = seed += 0x9e3779b97f4a7c15; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9; z = (z ^ z >> 27) * 0x94d049bb133111eb; return (z ^ z >> 31) % n; }
static double m, inv, (*B)[ROWS][COLS];
static inline double cut(double x) { return x - __builtin_nearbyint(x * inv) * m; }      // exact, since |x| < 2^47
// The words of level lev that vanish in column col go to the next level. Columns from end on are left out. Gives their dimension, or -1 if all vanish.
static int kill(int lev, int d, int col, int end) { double (*S)[COLS] = B[lev], (*T)[COLS] = B[lev + 1]; int c = 0, a = (col + 1) & ~7;
  while (c < d && S[c][col] == 0) c++;
  if (c == d) return -1;
  for (int j = 0, o = 0; j < d; j++) if (j != c) { double p = S[c][col], x = S[j][col], *restrict y = T[o++];
    if (x == 0) memcpy(y + a, S[j] + a, (end - a) * 8); else for (int i = a; i < end; i++) y[i] = cut(p * S[j][i] - x * S[c][i]); }
  return d - 1; }
static int vanish(int *lev, int d, int s, int end) { for (int i = 0; i < t && d > 0; i++) { int x = kill(*lev, d, s * t + i, end); if (x >= 0) d = x, ++*lev; } return d; }
static int word(int lev, int d, int s, int n) {      // d: dimension, s: next dealer, n: dealers that were left live
  for (;; s++) { if (s == M) return 1;
    int at = lev, left = d > t ? d : vanish(&at, d, s, ((s + 1) * t + 7) & ~7);      // a small space is first tried on the columns of this dealer alone
    if (left > 0) at = lev, left = vanish(&at, d, s, cols);
    if (left == d) continue;
    if (left > 0 && word(at, left, s + 1, n)) return 1;
    if (++n > lim[s + 1]) return 0; } }
static int bears(int a, int mod) { m = mod; inv = 1 / m; memset(B[0], 0, sizeof B[0]);
  for (int x = 0; x <= a; x++) for (int l = 0; l < M; l++) for (int j = 0; j < M; j++) for (int b = 0; b < t; b++) B[0][x * M + l][j * t + b] = cut(v[outs[x]][b][l - j + M]);
  return !word(0, (a + 1) * M, 0, 0); }
typedef int8_t vec __attribute__((vector_size(32)));
static vec line[100][10];      // line l of output x at x M + l: its entries on each vector, by dealers
static inline int light(const vec *y, int s, const vec *z, vec *out) { vec any = {0}; uint64_t w[4];      // y + s z reads at most f dealers
  for (int b = 0; b < t; b++) any |= out[b] = binary ? y[b] ^ z[b] : s > 0 ? y[b] + z[b] : y[b] - z[b];
  any = any != 0; memcpy(w, &any, 32);
  return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]) <= 8 * f; }
static int sums(int a) {      // a line of output a, alone and with one or two other lines so far, reads more than f dealers
  int n = (a + 1) * M, o = a * M; vec x[10], y[10], zero[10] = {0};
  for (int l = 0; l < M; l++) { for (int b = 0; b < t; b++) for (int j = 0; j < M; j++) line[o + l][b][j] = v[outs[a]][b][l - j + M] & (binary ? 1 : -1);
    if (!l && light(line[o], 1, zero, x)) return 0; }
  for (int three = 0; three < 2; three++) for (int p = 0; p < n; p++) if (p != o) for (int s = binary ? 1 : -1; s <= 1; s += 2) {
    if (light(line[o], s, line[p], x)) return 0;
    for (int r = p + 1; three && r < n; r++) if (r != o) for (int u = binary ? 1 : -1; u <= 1; u += 2) if (light(x, u, line[r], y)) return 0; }
  return 1; }
static void apply(int c) { Step x = st[c]; for (int b = 0; b < t; b++) for (int j = 0; j < M; j++) v[t + c][b][j] = v[t + c][b][j + M] = v[x.i][b][j] + x.s * (1 << x.h) * v[x.j][b][j - x.e + M]; }
static void print(int steps, int sum, int good) {
  printf("{\"M\":%d,\"f\":%d,\"k\":%d,\"t\":%d,\"binary\":%d,\"outs\":[", M, f, k, t, binary);
  for (int x = 0; x < k; x++) printf("%d%s", outs[x], x < k - 1 ? "," : "],\"steps\":[");
  for (int c = 0; c < steps; c++) printf("[%d,%d,%d,%d,%d]%s", st[c].i, st[c].j, st[c].e, st[c].s, st[c].h, c < steps - 1 ? "," : "],");
  printf("\"sum\":%d,\"draw\":%ld,\"bears\":%d}\n", sum, used, good); fflush(stdout); }
static void counts(const char *word) { printf("%s %ld %ld", word, used, tested); for (int a = 0; a < k; a++) printf(" %ld %ld", drawn[a], stayed[a]); printf(" %ld\n", found); }
static void go(int a, int c0, int *pool, int np, int sum) {
  if (a == k) { long read = 0; for (int c = 0; c < c0; c++) read |= 1L << st[c].i | 1L << st[c].j;
    if (~read & ((1L << t) - 1)) return;      // each vector is read
    found++; sum_cap = sum - 1; print(c0, sum, 1); return; }
  for (long it = 0; (!a || it < tries) && used < draws && !(once && found); it++) { int c = c0, w = 0; drawn[a]++;
    if (++used <= 1000000 && used % 250000 == 0 && !once) counts("at");
    for (int x = 0; x < plan[a]; x++, c++) { int u = draw(100), i, j;
      i = !x ? pool[draw(np)] : u < 80 ? t + c - 1 : u < 90 ? t + c0 + draw(x) : pool[draw(np)]; u = draw(100);
      j = !x ? pool[draw(np)] : u < 45 ? t + c - 1 : u < 60 ? t + c0 + draw(x) : pool[draw(np)];
      st[c].i = i; st[c].j = j; st[c].e = draw(M); st[c].s = binary || draw(2) ? 1 : -1; st[c].h = draw(100) < twos; apply(c); }
    st[c].i = a; st[c].j = plan[a] ? t + c - 1 : pool[draw(np)]; st[c].e = draw(M); st[c].s = 1; st[c].h = 0; apply(c); outs[a] = t + c++;
    for (int b = 0; b < t; b++) for (int j = 0; j < M; j++) w += abs(v[outs[a]][b][j]);
    if (w > W || sum + w + (k - a - 1) * (f + 1) > sum_cap) continue;
    int good = w > f && sums(a) && ++tested && (!binary || bears(a, 2)) && bears(a, Q);
    if (all && a == k - 1) { print(c, sum + w, good); continue; }
    if (!good) continue;
    stayed[a]++;
    int more[40], n = np; memcpy(more, pool, np * sizeof *pool);
    for (int x = c0; x < c - 1; x++) more[n++] = t + x;
    more[n++] = a; go(a + 1, c, more, n, sum + w); } }
int main(int c, char **z) { if (c < 12) { fprintf(stderr, "usage: circulant_search M f t plan weight sum twos binary draws tries seed [all]\n"); return 2; } M = atoi(z[1]); f = atoi(z[2]); t = atoi(z[3]); for (char *p = strtok(z[4], ","); p; p = strtok(0, ",")) if (k == 4) return fprintf(stderr, "at most four outputs\n"), 2; else plan[k++] = atoi(p);
  W = atoi(z[5]); sum_cap = atoi(z[6]); twos = atoi(z[7]); binary = atoi(z[8]); draws = atol(z[9]); tries = atol(z[10]); once = atol(z[11]) < 0; seed = labs(atol(z[11])); all = c > 12; int n = k; for (int x = 0; x < k; x++) n += plan[x] < 0 ? 99 : plan[x];
  if (M < 1 || M > 31 || t < 1 || t > 10 || t <= k || M * t > COLS || k * M > 100 || n > 32 || t + n > 40 || W > 42 || f < 0) { fprintf(stderr, "arguments out of range\n"); return 2; }
  cols = (M * t + 7) & ~7; B = aligned_alloc(64, (ROWS + 2) * sizeof *B);
  for (int s = 0; s <= M; s++) lim[s] = f * s / M;
  int pool[40], np = 0;
  for (int i = 0; i < t; i++) { v[i][i][0] = v[i][i][M] = 1; if (i >= k) pool[np++] = i; }
  go(0, 0, pool, np, 0);
  counts("counts"); }
