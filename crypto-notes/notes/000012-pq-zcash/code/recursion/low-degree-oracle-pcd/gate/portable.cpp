// portable.cpp: compiled once for each variant (-DVW=2,4,8 -DID=..)
#include "portable.h"
#define N2(a, b) a##b
#define N1(a, b) N2(a, b)
static void *nw(int nl, int mb, int dom, int nq, int n1, Pool *p) {
  fld_init();
  om_init();
  eps_init();
  return new PT(nl, mb, dom, nq, n1, p);
}
static void p1(void *t, long G, const u8 *x, const u128 *w, u128 *p, void *po, int nqg, long Gp, const void *const *pb,
               const u128 *wp) {
  ((PT *)t)->p1(G, x, w, p, (u64 *)po, nqg, Gp, (const u64 *const *)pb, wp);
}
static void f2(void *t, int R, const u128 *Z, u128 *F) { ((PT *)t)->F2(R, Z, F); }
#define RL(a, r) ((r) ? (a) << (r) | (a) >> (64 - (r)) : (a))
// VW calls on the cube at once
template <int N> AI void hround(const Y *RS A, Y *RS O) {
  Y C[5], D[5];
  UN for (int x = 0; x < 5; x++)
    C[x] = A[x] ^ A[x + 5] ^ A[x + 10] ^ A[x + 15] ^ A[x + 20];
  UN for (int x = 0; x < 5; x++)
    D[x] = C[(x + 4) % 5] ^ RL(C[(x + 1) % 5], 1);
  UN for (int y = 0; y < (N ? 4 : 5); y++) {
    Y b[5];
    UN for (int x = 0; x < 5; x++) {
      const int q = SRC(x, y);
      Y t = A[q] ^ D[q % 5];
      b[x] = RL(t, RHO[q]);
    }
    UN for (int x = 0; x < 5; x++)
      O[5 * y + x] = N ? b[x] : b[x] ^ (~b[(x + 1) % 5] & b[(x + 2) % 5]);
    if (N == 1) break;
  }
}
static void hash(int nl, int mb, int dom, size_t n, const u8 *x, size_t xs, int nq, u8 *y) {
  for (size_t i = 0; i < n; i += VW) {
    Y S[2][25] = {}, *A = S[0], *B = S[1];
    int c = n - i < VW ? n - i : VW;
    for (int u = 0; u < c; u++) {
      u64 t[21] = {};
      memcpy(t, x + (i + u) * xs, mb);
      ((u8 *)t)[mb] = dom;
      t[20] ^= 1ULL << 63;
      UN for (int l = 0; l < 21; l++)
        A[l][u] = t[l];
    }
    for (int r = 0; r < nl; r++) {
      hround<0>(A, B);
      B[0] ^= RC24[12 + r];
      std::swap(A, B);
    }
    if (nq == 1)
      hround<1>(A, B);
    else
      hround<2>(A, B);
    for (int u = 0; u < c; u++)
      for (int l = 0; l < 4 * nq; l++) ((u64 *)y)[4 * nq * (i + u) + l] = B[l][u];
  }
}
void *N1(pt_tab, ID)[4] = {(void *)nw, (void *)p1, (void *)f2, (void *)hash};
