// avx512.cpp: eight-lane hashing and grinding
#include "cube_calls.h"
void a5_hash(int nl, int mb, int dom, size_t n, const u8 *x, size_t xs, int nq, u8 *y) {
  for (size_t i = 0; i < n; i += 8) {
    V8 A[25];
    int c = n - i < 8 ? n - i : 8;
    h8(A, x + i * xs, xs, c, mb, dom, nl, 4 * nq);
    for (int u = 0; u < c; u++)
      for (int l = 0; l < 4 * nq; l++) memcpy(y + 32 * nq * (i + u) + 8 * l, (u64 *)(A + l) + u, 8);
  }
}
u64 a5_grind(const u64 *S, int w, int g, int nl, u64 n0, u64 cnt) { return grind8(S, w, g, nl, n0, cnt); }
