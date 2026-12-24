// close_epoch n dir skew : a validator's build that ignores the law of the words: sorted runs of 2^20 words in flight, one merge at close.
// skew = top bits ground to 0; dir = - builds in memory
#include "tree.h"
#include <string>
#include <unistd.h>
#include <fcntl.h>
static u64 sm(u64 x) {
  x *= 0x9e3779b97f4a7c15;
  x ^= x >> 30;
  x *= 0xbf58476d1ce4e5b9;
  x ^= x >> 27;
  x *= 0x94d049bb133111eb;
  return x ^ x >> 31;
}
typedef Key<4> Kk;
int main(int c, char **a) {
  if (c != 4 || !(atof(a[1]) >= 0 && atof(a[1]) < 1e11) || atoi(a[3]) < 0 || atoi(a[3]) > 63)
    return fputs("usage: close_epoch n dir skew\n", stderr), 2;
  long n = atof(a[1]), R = 1 << 20, k = (n + R - 1) / R, B = 2048;
  int sk = atoi(a[3]);
  u64 P[4] = {1, 2, 3, 4};
  auto fill = [&](long i, long m, u64 *b) {
    for (long j = 0; j < 4 * m; j++) b[j] = sm(4 * i + j + 1) >> (j % 4 == 3 ? sk : 0);
  };
  if (!strcmp(a[2], "-")) {
    static EpochFile z = {{1, 2, 3, 4}};
    z.build(n, fill);
    u64 g[4];
    double t = omp_get_wtime();
    long s = 0;
    for (int i = 0; i < 100000; i++) fill(~i, 1, g), s += z.find(g);
    return !printf("in memory, skew %d: sort %.1f s, find %.2f us, R %016lx\n", sk, z.tm[0], (omp_get_wtime() - t) * 10 + !s, z.R[0]);
  }
  std::string s = std::string(a[2]) + "/close_epoch-XXXXXX";
  int f = mkstemp(&s[0]);
  if (f < 0) return perror(a[2]), 1;
  unlink(s.c_str());
  double t0 = omp_get_wtime();
  {
    vector<Kk> p(R), q(R);
    for (long i = 0; i < n; i += R) {
      long m = std::min(R, n - i);
      fill(i, m, p[0].a);
      u64 o = 0;
      for (long j = 0; j < m; j++) o |= p[j].a[3] ^ p[0].a[3];
      srt(&p[0], &q[0], m, std::min(36, __builtin_clzll(o | 1)));
      if (write(f, &q[0], 32 * m) != 32 * m) return perror(a[2]), 1;
    }
  }
  double t1 = omp_get_wtime();
  long K = 1;
  while (K < k) K *= 2;
  vector<Kk> b((B + 1) * K);
  vector<long> at(K), p(K), e(K);
  vector<int> T(K);
  Kk inf = {~0ull, ~0ull, ~0ull, ~0ull};
  auto ld = [&](int r) {
    long m = std::max(0L, std::min({B, R - at[r], n - r * R - at[r]}));
    p[r] = (B + 1) * r;
    e[r] = p[r] + m;
    if (!m) b[p[r]] = inf;
    else if (pread(f, &b[p[r]], 32 * m, 32 * (r * R + at[r])) != 32 * m) perror(a[2]), exit(1);
    at[r] += m;
  };
  vector<int> w(2 * K);
  for (int r = 0; r < K; r++) ld(r), w[K + r] = r;
  for (int i = K - 1; i; i--) {
    int x = w[2 * i], y = w[2 * i + 1];
    if (b[p[y]] < b[p[x]]) std::swap(x, y);
    w[i] = x;
    T[i] = y;
  }
  static Front F = {P, dep(n / 3 + 1) - 1};
  int x = w[1];
  for (long i = 0; i < n; i++) {
    F.put(b[p[x]].a);
    if (++p[x] == e[x]) ld(x);
    for (int j = K + x >> 1; j; j >>= 1) {
      int y = T[j];
      u64 u = b[p[y]].a[3], v = b[p[x]].a[3];
      bool l = u < v || u == v && b[p[y]] < b[p[x]];
      T[j] = l ? x : y;
      x = l ? y : x;
    }
  }
  F.end();
  printf("runs %ld, skew %d, lanes %d: in flight %.1f s, close %.1f s, R %016lx\n", k, sk, KW, t1 - t0, omp_get_wtime() - t1,
         F.cap[0]);
}
