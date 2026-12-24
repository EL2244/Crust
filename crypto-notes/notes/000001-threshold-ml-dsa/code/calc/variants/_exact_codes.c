/* For E = [I | P | X^r P ...] over the indices modulo M: is each part with rows F and the columns of dealers outside F of rank f?
   Arguments: modulus M f, the number of shifts r and the shifts, then the M coefficients of P. Sets F hold index 0, by rotation. */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
int main(int ac, char **av) {
  if (ac < 5) { fputs("usage: codes m M f t shifts coeffs\n", stderr); return 2; }
  ll m = atoll(av[1]), P[32], A[16][64]; int M = atoi(av[2]), f = atoi(av[3]), t = atoi(av[4]), R[4]; long bad = 0, all = 0;
  if (m < 1 || m > 2147483648LL || M < 1 || M > 32 || f < 2 || f > 16 || f > M || t < 0 || t > 4 || (M - f) * t > 64 || ac < 5 + t + M) { fputs("bad arguments\n", stderr); return 2; }
  for (int i = 0; i < t; i++) if ((R[i] = atoi(av[5 + i])) < 0 || R[i] > M) { fputs("bad shift\n", stderr); return 2; }
  for (int i = 0; i < M; i++) P[i] = (atoll(av[5 + t + i]) % m + m) % m;
  for (unsigned x = (1u << (f - 1)) - 1; x < 1u << (M - 1);) {
    unsigned F = x << 1 | 1; int r = 0, n = 0, col = 0, i;
    for (i = 0; i < M; i++) if (F >> i & 1) { n = 0; for (int j = 0; j < M; j++) if (!(F >> j & 1)) for (int k = 0; k < t; k++) A[r][n++] = P[(i - j - R[k] + 2 * M) % M]; r++; }
    for (i = 0; i < f; i++) {
      int p = -1;
      for (; col < n && p < 0; col++) for (int k = i; k < f; k++) if (A[k][col]) { p = k; break; }
      if (p < 0) break;
      for (int j = col - 1; j < n; j++) { ll s = A[p][j]; A[p][j] = A[i][j]; A[i][j] = s; }
      for (int k = i + 1; k < f; k++) if (A[k][col - 1]) { ll g = m - A[k][col - 1], d = A[i][col - 1]; for (int j = col - 1; j < n; j++) A[k][j] = (A[k][j] * d + A[i][j] * g) % m; }
    }
    all++; bad += i < f;
    unsigned c = x & -x, y = x + c; x = (((y ^ x) >> 2) / c) | y;
  }
  printf("%ld %ld\n", all, bad);
}
