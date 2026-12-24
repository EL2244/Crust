/* For E = [I | G] with k x r circulant blocks in G: on how many sets F of f dealers do the columns of the others lose rank?
   They keep it exactly if the part of G with rows in F and columns outside F has rank k f. One set of each rotation class is tested.
   Arguments: modulus M f k r, then the coefficients of the blocks, row by row. Prints the sets, the failures and the first failing set. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
int main(int ac, char **av) {
  if (ac < 6) { fprintf(stderr, "usage: m M f k r coefficients\n"); return 2; }
  double m = atof(av[1]), inv = 1 / m, G[64][32]; static double A[64][128]; int M = atoi(av[2]), f = atoi(av[3]), k = atoi(av[4]), r = atoi(av[5]);
  if (M < 1 || M > 31 || f < 1 || f > M || k < 1 || k > 64 || r < 0 || r > 64 || k * r > 64 || k * f > 64 || r * (M - f) > 128 || ac < 6 + k * r * M) { fprintf(stderr, "bad sizes\n"); return 2; }
  for (int i = 0; i < k * r * M; i++) G[i / M][i % M] = atof(av[6 + i]);
  long all = 0, bad = 0; uint32_t full = (1u << M) - 1, first = 0;
  for (uint32_t x = (1u << (f - 1)) - 1; x < 1u << (M - 1);) {
    uint32_t F = x << 1 | 1, y = F; int least = 1, n = 0, c = 0, i;
    for (i = 1; i < M && least; i++) { y = (y << 1 | y >> (M - 1)) & full; least = y >= F; }
    if (least) {
      for (int a = 0; a < k; a++) for (i = 0; i < M; i++) if (F >> i & 1) { c = 0;
        for (int b = 0; b < r; b++) for (int j = 0; j < M; j++) if (!(F >> j & 1)) A[n][c++] = G[a * r + b][(i - j + M) % M];
        n++; }
      for (i = 0; i < n; i++) { int p = 0; while (p < c && A[i][p] == 0) p++;
        if (p == c) break;
        for (int l = i + 1; l < n; l++) if (A[l][p] != 0) { double g = m - A[l][p], d = A[i][p];
          for (int j = 0; j < c; j++) { double z = A[l][j] * d + A[i][j] * g; z -= floor(z * inv) * m; z = z < 0 ? z + m : z; A[l][j] = z >= m ? z - m : z; } } }
      all++; if (i < n && !bad++) first = F; }
    if (!x) break;
    uint32_t lo = x & -x, z = x + lo; x = (((z ^ x) >> 2) / lo) | z;
  }
  printf("%ld %ld %u\n", all, bad, first);
}
