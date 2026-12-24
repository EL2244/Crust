// Helper of glaze_menu_sharing_bytes.py: LLL on a square integer basis, with an exact Gram matrix and Gram-Schmidt values in long double.
// reduce(b, d, limit) stops at the first row with a squared length up to limit and a last entry other than zero. It gives the number of this row, or -1.
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef long double R;
static int d;
static int64_t *b;
static __int128 *g;
static R *r, *mu, *s;
#define B(i, j) b[(size_t)(i) * d + (j)]
#define G(i, j) g[(i) >= (j) ? (size_t)(i) * d + (j) : (size_t)(j) * d + (i)]
#define RR(i, j) r[(size_t)(i) * d + (j)]
#define MU(i, j) mu[(size_t)(i) * d + (j)]

static int shorten(int k) {
  for (int turn = 0, any = 1; any; turn++) {
    if (turn > 200) return 0;
    any = 0;
    for (int j = 0; j < k; j++) {
      R x = (R)G(k, j);
      for (int l = 0; l < j; l++) x -= MU(j, l) * RR(k, l);
      RR(k, j) = x, MU(k, j) = x / RR(j, j);
    }
    for (int j = k - 1; j >= 0; j--) {
      if (fabsl(MU(k, j)) <= 0.51L) continue;
      R q = roundl(MU(k, j));
      int64_t x = (int64_t)q;
      any = 1;
      for (int l = 0; l < j; l++) MU(k, l) -= q * MU(j, l);
      for (int l = 0; l < d; l++) B(k, l) -= x * B(j, l);
      __int128 own = G(k, k) - 2 * (__int128)x * G(k, j) + (__int128)x * x * G(j, j);
      for (int l = 0; l < d; l++) if (l != k) G(k, l) -= (__int128)x * G(j, l);
      G(k, k) = own;
    }
  }
  s[0] = (R)G(k, k);
  for (int j = 0; j < k; j++) s[j + 1] = s[j] - MU(k, j) * RR(k, j);
  RR(k, k) = s[k];
  return 1;
}

int reduce(int64_t *basis, int size, int64_t limit) {
  int k = 1, found = -1;
  b = basis, d = size;
  g = malloc(sizeof(__int128) * d * d), r = calloc((size_t)d * d, sizeof(R)), mu = calloc((size_t)d * d, sizeof(R)), s = calloc(d + 1, sizeof(R));
  int64_t *row = malloc(sizeof(int64_t) * d);
  for (int i = 0; i < d; i++)
    for (int j = 0; j <= i; j++) {
      __int128 t = 0;
      for (int l = 0; l < d; l++) t += (__int128)B(i, l) * B(j, l);
      G(i, j) = t;
    }
  RR(0, 0) = (R)G(0, 0);
  while (k < d && shorten(k)) {
    if (G(k, k) <= limit && B(k, d - 1) != 0) { found = k; break; }
    int to = k;
    while (to >= 1 && 0.99L * RR(to - 1, to - 1) > s[to - 1]) to--;
    if (to == k) { k++; continue; }
    memcpy(row, &B(k, 0), sizeof(int64_t) * d);
    memmove(&B(to + 1, 0), &B(to, 0), sizeof(int64_t) * d * (k - to));
    memcpy(&B(to, 0), row, sizeof(int64_t) * d);
    for (int i = k; i > to; i--) {
      for (int l = 0; l < d; l++) if (l != i && l != i - 1) { __int128 t = G(i, l); G(i, l) = G(i - 1, l); G(i - 1, l) = t; }
      __int128 t = G(i, i); G(i, i) = G(i - 1, i - 1); G(i - 1, i - 1) = t;
    }
    for (int j = 0; j < to; j++) RR(to, j) = RR(k, j), MU(to, j) = MU(k, j);
    RR(to, to) = s[to];
    k = to + 1;
  }
  free(g), free(r), free(mu), free(s), free(row);
  return found;
}
