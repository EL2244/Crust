// one wallet payment in a fresh process and an aggregator's chain over distinct payments. wallet_chain N
#include "driver.h"
#include <unistd.h>
int main(int ac, char** av) {
  int N = atoi(av[1]);
  double t = now();
  setup();
  wsetup();
  rinit();
  chkproof = chk_;
  double s0 = now() - t;
  Led L;
  Acct A = acct(1);
  std::vector<Held> h;
  for (int i = 0; i < 2 * N; i++) {
    h.push_back(minto(L, A, 700));
    L.filler(3600, i);
    blk(L, {});
  }
  std::vector<Bu> v;
  try {
    for (int i = 0; i < N; i++) {
      Fr _;
      Plan P = plan(L, {{h[2 * i], 0}, {h[2 * i + 1], 0}}, {{&A, 1300, 0}}, {&A}, 100, 50, 4);
      P.ou[0].v = fu(1296);
      P.q[std::find(P.src.begin(), P.src.end(), 100) - P.src.begin()] = opO(P.ou[0]);
      for (int j = 0; j < 3; j++) P.u.a[j] = aof(P.q[j]);
      P.fill((L.h + GAP) / XG_ * XG_ - 1, 0);
      t = now();
      O* s = close("close", P, acts("w", L, P, 0), A, 1);
      WIRE.clear();
      v.push_back(stamped(P.u, s, {}, 0));
      t = now() - t;
      rec(i ? "wallet time, warm" : "wallet time, first payment", t);
      if (!i) printf("setup %.0f ms\n", s0 * 1e3);
    }
    O *a[2] = {nO(), nO()};
    for (int i = 0; i < N; i++) {
      t = now();
      ADM = 1;
      if (auto e = L.block({v[i]}, -1)) throw Err{e};
      ADM = 0;
      double r = now() - t;
      if (!i) {
        memcpy(a[0], LAST, sizeof(O));
        continue;
      }
      Sw& p = S_(S_MERGE);
      wv<WGen>(p).x = L.anc;
      TSUM = 0;
      go("merge", p, a[~i & 1], LAST, *a[i & 1]);
      rec("aggregator: pool test + Merge, a payment", r + TSUM);
    }
  } catch (Err& e) { printf("FAILED %s\n", e.e), fflush(0), _exit(1); }
  table();
  fflush(0);
  _exit(0);
}
