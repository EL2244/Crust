// commit_time.cpp: times encoding and hashing a random table with the history proof's kernels, beside the cost model of ../prices.
// A 64-bit row over a domain in GF(2^32) is two rows of 32-bit symbols. Arguments: triples (32-bit rows, k, n), n a multiple of 2^12.
#include <commit.h> // the fold prover's
int main(int c, char **a) {
  hc_init();
  pcs_init();
  const double fit[2][2] = {{.125, 14}, {.085, 24}}; // ns a symbol and level of the transform, ns a hash call
  for (int i = 1; i + 2 < c; i += 3) {
    long w = atol(a[i]), k = atol(a[i + 1]), n = atol(a[i + 2]);
    vector<double> ms;
    for (int r = 0; r < 3; r++) {
      Tree T;
      T.lv = T.jd = 0;
      T.d = 12;
      while (n >> T.d > 64 && !(n >> T.d & 1)) T.d++;
      T.t = n >> T.d;
      T.w = w / 2;
      T.mc = lgc(k);
      for (int s = 0; s < w / 32; s++) {
        Part p;
        p.w = 16;
        p.kc = k;
        p.src = (u64 *)pbig(128 * k);
        for (long j = 0; j < 16 * k; j++) p.src[j] = (j + s) * 0x9e3779b97f4a7c15;
        T.p.push_back(p);
      }
      double q = now();
      T.build();
      ms.push_back(now() - q);
      T.rel();
    }
    std::sort(ms.begin(), ms.end());
    printf("rows %ld k %ld n %ld rate 2^%.1f: %.0f ms, model / measured", w, k, n, log2(1. * k / n), ms[1]);
    for (auto &f : fit) printf(" %.2f", n * (w * log2(k) * f[0] + (w / 16 + 1) * f[1]) * 1e-6 / ms[1]);
    puts("");
  }
  double q = now(), tries = 0;
  for (u64 i = 0; i < 64; i++) {
    Tr t;
    grind(t, {i}, 18);
    tries += t.pf.back() + 1;
  }
  printf("grinding: %.1f ns a try, model 25\n", (now() - q) * 1e6 / tries);
}
