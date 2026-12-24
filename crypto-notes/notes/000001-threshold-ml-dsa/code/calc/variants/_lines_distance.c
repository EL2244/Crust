// Does the code x1 + (X^r2 x2 + ...) prod(1 + X^e) modulo X^M - 1 and a prime m have a word on at most f dealers? A search on all sets.
// Dealers are taken in the order 0, u, 2u, ... Some rotation of a word has at most f s / M live dealers among the first s, for each s.
// usage: lines_distance M f m u L nR r.. nE e.. [r0]     Columns are kept for the first L dealers, and made again if the search passes them.
// With r0, x1 also stands in the inner sum at X^r0. A negative e stands for 1 - X^|e|.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 104
#define CW 416
typedef struct { int L, cols; double (*B)[MX][CW]; } Stack;
static int M, f, u, D, lim[MX + 1], found;
static double m, inv, G[MX][CW] __attribute__((aligned(64)));
static char path[MX];
static uint64_t nodes, again;
static Stack first, second;
static inline double cut(double t) { return t - __builtin_nearbyint(t * inv) * m; }      // exact, since |t| < 2^47
static inline void comb(double *restrict o, const double *restrict x, const double *restrict y, double p, double c, int a, int n) {
  for (int i = a; i < n; i++) o[i] = cut(p * x[i] - c * y[i]); }
// The words of level lev that vanish in column col go to the next level. Gives their dimension, or -1 if all vanish.
static int kill(Stack *e, int lev, int d, int col, int from) {
  double (*S)[CW] = e->B[lev], (*T)[CW] = e->B[lev + 1]; int c = 0, a = from & ~7, n = e->cols;
  while (c < d && S[c][col] == 0) c++;
  if (c == d) return -1;
  for (int j = 0, o = 0; j < d; j++) if (j != c) { if (S[j][col] == 0) memcpy(T[o] + a, S[j] + a, (n - a) * 8); else comb(T[o], S[j], S[c], S[c][col], S[j][col], a, n); o++; }
  return d - 1; }
static int vanish(Stack *e, int *lev, int d, int s, int all) {
  for (int i = 0; i < D && d > 0; i++) { int x = kill(e, *lev, d, s * D + i, all ? 0 : s * D + i + 1); if (x >= 0) d = x, ++*lev; }
  return d; }
static void go(Stack *e, int lev, int d, int s, int k) {      // d: dimension, s: next dealer, k: dealers that were left live
  double (*S)[CW] = e->B[lev]; nodes++;
  for (; !found; s++) {
    if (s == M) { found = 1; printf("word on at most %d dealers:", k); for (int i = 0; i < M; i++) if (path[i] == 's') printf(" %d", i * u % M); puts(""); return; }
    if (s == e->L) { int dd = M, at = 0; again++; memcpy(second.B[0], G, sizeof G);
      for (int i = 0; i < s; i++) if (path[i] == 'v') dd = vanish(&second, &at, dd, i, 1);
      go(&second, at, dd, s, k); return; }
    int live = 0;
    for (int j = 0; j < d && !live; j++) for (int i = 0; i < D; i++) live |= S[j][s * D + i] != 0;
    if (!live) { path[s] = 'z'; continue; }
    if (d > 1) { int at = lev, dd, r = 0;
      if (d <= D) { double t[8][8];      // the rank of this dealer alone, on a copy
        for (int j = 0; j < d; j++) memcpy(t[j], &S[j][s * D], D * 8);
        for (int i = 0; i < D && r < d; i++) { int p = r; while (p < d && t[p][i] == 0) p++; if (p == d) continue;
          for (int w = 0; w < D; w++) { double z = t[p][w]; t[p][w] = t[r][w]; t[r][w] = z; }
          for (int j = r + 1; j < d; j++) { double c = t[j][i]; for (int w = i; w < D; w++) t[j][w] = cut(t[r][i] * t[j][w] - c * t[r][w]); }
          r++; } }
      if (r < d && (dd = vanish(e, &at, d, s, 0)) > 0) { path[s] = 'v'; go(e, at, dd, s + 1, k); } }
    if (found || ++k > lim[s + 1]) return;
    path[s] = 's'; } }
int main(int c, char **z) { int p = 1, R[8], r0 = -1, L; long g[MX] = {1}, t[MX]; if (c < 8) { fputs("usage: lines_distance M f m u L nR r.. nE e.. [r0]\n", stderr); return 2; }
  M = atoi(z[p++]); f = atoi(z[p++]); m = atol(z[p++]); inv = 1 / m; u = atoi(z[p++]); L = atoi(z[p++]); D = atoi(z[p++]) + 1;
  if (M < 1 || M > MX || D < 1 || D > 8 || M * D > CW || L < 0 || m < 2 || m > 1 << 23 || c < p + D) { fputs("bad arguments\n", stderr); return 2; }
  for (int i = 1; i < D; i++) if ((R[i] = atoi(z[p++])) > M) { fputs("r too large\n", stderr); return 2; }
  for (int n = atoi(z[p++]); n > 0; n--) { if (p >= c) { fputs("too few exponents\n", stderr); return 2; } int e = atoi(z[p++]); for (int j = 0; j < M; j++) t[j] = g[j] + (e < 0 ? -1 : 1) * g[(j - abs(e) % M + M) % M]; memcpy(g, t, sizeof g); }
  if (p < c && (r0 = atoi(z[p])) > M) { fputs("r0 too large\n", stderr); return 2; }
  for (int i = 1; i < M; i++) if (i * u % M == 0) { puts("u is no unit"); return 2; }
  for (int i = 0; i < M; i++) for (int s = 0; s < M; s++) { int j = s * u % M;
    G[i][s * D] = (i == j) + (r0 >= 0 ? g[(i - j - r0 + 2 * M) % M] : 0);
    for (int k = 1; k < D; k++) G[i][s * D + k] = g[(i - j - R[k] + 2 * M) % M]; }
  for (int s = 0; s <= M; s++) lim[s] = f * s / M;
  first = (Stack){L < M ? L : M, ((L < M ? L : M) * D + 7) & ~7, aligned_alloc(64, (MX + 2) * sizeof G)};
  second = (Stack){M, (M * D + 7) & ~7, aligned_alloc(64, (MX + 2) * sizeof G)};
  memcpy(first.B[0], G, sizeof G); go(&first, 0, M, 0, 0);
  printf("%s, %lu nodes, %lu past L\n", found ? "FOUND" : "none", nodes, again);
  return found; }
