// reads_test c|d words needs.. : checked or default reads of one file; need 0 is listed; a negative count (d) damages the first trip
#include "tree.h"
#include <sys/random.h>
extern "C" {
int checked_rows(void *, const u64 *, int, const u64 *, u64 *, long *),
    default_rows(void *, const u64 *, int, const u64 *, u64 *, int, long *);
void *fl_build(u64, long, const u64 *, long, int);
int fl_rec(void *, u64 *), fl_check(int, const u64 *, const u64 *, const u64 *, u64 *);
}
int main(int c, char **a) {
  u64 g[512], R[16], nd[320];
  getrandom(g, 256, 0);
  for (int i = 32; i < 512; i++) g[i] = g[i - 32] * 0x9e3779b97f4a7c15 + g[i - 7];
  void *f = fl_build(7, atof(a[2]), g, 1, omp_get_max_threads());
  int D = fl_rec(f, R);
  for (int k = 3; k < c; k++) {
    int n = abs(atoi(a[k])), h[3] = {};
    vector<u64> o(300 * n);
    long by[2];
    int ok = *a[1] == 'c' ? checked_rows(f, R, n, g, &o[0], by) : default_rows(f, R, n, g, &o[0], *a[k] == '-', by);
    if (ok)
      for (int i = 0; i < n; i++) {
        int u = fl_check(D, R, g + 4 * i, &o[300 * i], nd);
        h[u < 0 ? 0 : u ? 2 : 1]++;
      }
    printf("  ok %d; wallet's check: false %d, listed %d, absent %d\n", ok, h[0], h[1], h[2]);
  }
}
