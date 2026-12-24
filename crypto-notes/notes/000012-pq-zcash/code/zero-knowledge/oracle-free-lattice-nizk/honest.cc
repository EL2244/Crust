// honest prover and verifier on the synthetic relation
#include "proof.h"
int main(int c, char **v) {
  if (c > 1) G = atoi(v[1]);
  int nrun = c > 2 ? atoi(v[2]) : 1;
  params();
  double t0 = now();
  setup(0);
  k3keys();
  RG r(5);
  k0v.resize(256);
  for (auto &x : k0v) x = r.u() % C;
  printf("crs expand %.2f s; cells %d rows %d G %d; lg sig %.1f %.1f %.1f %.1f st %.1f %.1f %.1f %.1f beta %.2f %.2f "
         "%.2f %.2f %.2f\n",
         now() - t0, NW * D, NROW + 40, G, log2(sig[0]), log2(sig[1]), log2(sig[2]), log2(sig[3]), log2(stp[0]),
         log2(stp[1]), log2(stp[2]), log2(stp[3]), log2(bet[0]), log2(bet[1]), log2(bet[2]), log2(bet[3]),
         log2(bet[4]));
  static int w[NW][D], tau[NK][D];
  BW o;
  for (int n = 0; n < nrun; n++) {
    wit(w, r);
    mktau(w, tau);
    t0 = now();
    prove(o, w, tau, n * 77 + 1);
    printf("one attempt %.2f s; ", (now() - t0) / tries);
    printf("resalt %d ", resalt);
    printf("tries %d accp %.3f eta/bound %.3f %.3f beop 2^%.2f 2^%.2f pend %zu k2n %.3f res %.3f; MB tf %.2f salt %.3f "
           "z %.2f hints %.2f total %.2f\n",
           tries, accp, sqrt(etan[2]) / etaB[0], sqrt(etan[3]) / etaB[1], log2(beop[0]), log2(beop[1]), npend, k2n,
           resn, sz[0] / 8e6, (sz[1] - sz[0]) / 8e6, (sz[2] - sz[1]) / 8e6, (sz[3] - sz[2]) / 8e6, sz[3] / 8e6);
    rep("prove");
    bool ok = verify(o, tau);
    printf("verify %d why %d norms/beta %.3f %.3f %.3f %.3f %.3f\n", ok, why, nr_[0], nr_[1], nr_[2], nr_[3], nr_[4]);
    rep("verify");
    if (!ok) return 1;
  }
}
