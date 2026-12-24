// Steps that compare sizes, on words that hold only the top H and the low K bits: all pairs (f odd, g) below 2^N.
// A word is top * 2^(3K+3) + low bits, and the word of g has the marker 2^(2K+1). The words decide K steps, the true pair follows.
// Counted: pairs with g' != 0 and len(f') + len(g') > len(f) + len(g) - K, and pairs whose words do not show the column (v, r).
// usage: sizes N K H
#include <cstdio>
#include <cstdlib>
#include <algorithm>
static int len(long x) { x = labs(x); return x ? 64 - __builtin_clzl(x) : 0; }
struct V { long w, t, m; };                    // the word, the true value, and the image of the marker
int main(int, char **v) {
  int N = atoi(v[1]), K = atoi(v[2]), H = atoi(v[3]), S = 3 * K + 3; long slow = 0, lost = 0, all = 0, low = (1L << K) - 1;
  auto shows = [&](V x) { return ((x.w + (1L << K)) >> (K + 1) << (62 - K) >> (62 - K)) == x.m; };
  for (long f = 1; f < 1L << N; f += 2) for (long g = 1; g < 1L << N; g++) {
    int cut = std::max(std::max(len(f), len(g)) - H, 0);
    V n{-((f >> cut << S) + (f & low)), -f, 0}, p{(g >> cut << S) + (1L << (2 * K + 1)) + (g & low), g, 1L << K}, F = n, G = p;
    for (int j = 0; j < K; j++) {
      if (G.w & 1) G = {G.w + F.w, G.t + F.t, G.m + F.m};
      G = {G.w >> 1, G.t / 2, G.m / 2};
      if (G.w < 0) F = p, n = G; else F = n, p = G;
    }
    all++; slow += G.t && len(F.t) + len(G.t) > len(f) + len(g) - K; lost += !shows(F) || !shows(G);
  }
  printf("N %d, K %d, H %d: of %ld pairs, %ld shrink by fewer than K bits, %ld lose the column\n", N, K, H, all, slow, lost);
}
