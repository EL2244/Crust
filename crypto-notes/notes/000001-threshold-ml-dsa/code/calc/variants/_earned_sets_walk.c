// The sum over subsets of the absent parties for 64 coefficients, on all sets of at most 8 among 24. Build: gcc -O3 -march=native. It tests one sum and scales the time to 3,840 coefficients.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
enum { N = 24, K = 8, C = 64 };
int main(void) { int32_t *at = malloc(4u << N); uint32_t *mask = malloc(1300000 * 4); long n = 0, adds = 0; if (!at || !mask) { fputs("out of memory\n", stderr); return 2; } for (uint32_t m = 0; m < 1u << N; m++) if (__builtin_popcount(m) <= K) at[m] = n, mask[n++] = m;
  int32_t (*f)[C] = aligned_alloc(64, n * C * 4); if (!f) { fputs("out of memory\n", stderr); return 2; } for (long i = 0; i < n; i++) for (int c = 0; c < C; c++) f[i][c] = (mask[i] * 2654435761u + c * 40503u) >> 16;
  struct timespec a, e; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &a);
  for (int j = 0; j < N; j++) for (long i = 0; i < n; i++) if (mask[i] >> j & 1) { int32_t *restrict x = f[i]; const int32_t *restrict y = f[at[mask[i] ^ 1u << j]]; for (int c = 0; c < C; c++) x[c] += y[c]; adds++; }
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &e); uint32_t w = 0x8a5221, s = w; int32_t sum = 0; for (;; s = (s - 1) & w) { sum += (s * 2654435761u + 7 * 40503u) >> 16; if (!s) break; }
  printf("%ld lines, %ld additions, %.0f s for 3,840 coefficients; one sum %s\n", n, adds, ((e.tv_sec - a.tv_sec) + (e.tv_nsec - a.tv_nsec) / 1e9) * 3840 / C, sum == f[at[w]][7] ? "holds" : "differs"); return sum != f[at[w]][7]; }
