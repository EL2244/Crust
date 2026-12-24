// The mark of a pending unit is never a power of g, nor a sum of two, for exponents below 2^27.
// gcc -O2 pending.c && ./a.out   (2 GB of memory)
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long u64;
typedef unsigned __int128 u128;
static int cmp(const void *a, const void *b) { return *(u64 *)a < *(u64 *)b ? -1 : *(u64 *)a > *(u64 *)b; }
int main(void) {
  const u128 kappa = (u128)0x9e3779b97f4a7c15 << 64 | 0xf39cc0605cedc835; // as in gadgets.h
  long n = 1L << 27, hits = 0;
  u64 *a = malloc(8 * n + 8), *b = malloc(8 * n + 8); // both halves of g^i folded to 64 bits, a linear map
  u128 x = 1;
  for (long i = 0; i < n; i++, x = x << 1 ^ (x >> 127) * 0x87) a[i] = x ^ x >> 64;
  a[n] = 0;
  for (long i = 0; i <= n; i++) b[i] = a[i] ^ (u64)(kappa ^ kappa >> 64);
  qsort(a, n + 1, 8, cmp), qsort(b, n + 1, 8, cmp);
  for (long i = 0, j = 0; i <= n && j <= n;) a[i] < b[j] ? i++ : a[i] > b[j] ? j++ : (hits++, i++);
  printf("pairs u, v among 0 and g^i, i < 2^27, whose folds differ by that of kappa: %ld\n", hits);
}
