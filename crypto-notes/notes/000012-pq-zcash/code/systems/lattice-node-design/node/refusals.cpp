// refusals and restarts of the blind node over the real steps, fresh secrets each round. refusals ROUNDS SEED FILL
#include "driver.h"
#include <unistd.h>
int main(int ac, char** av) {
  int N = atoi(av[1]);
  u64 sd = atoi(av[2]);
  rc_ = sd << 32;
  init();
  RETRY = 0;
  FGN = 0;
  Led L;
  std::map<std::string, int> c;
  int rs = 0;
  L.subsidy = MAXM / 4;
  auto R = [&](const char* n, auto f) -> O* {
    c[n]++;
    try {
      O* o = f();
      rs += nrs;
      return o;
    } catch (Err& e) {
      c[std::string(n) + " REFUSED " + e.e]++;
      return 0;
    }
  };
  std::vector<Acct> A;
  std::vector<Held> h;
  auto mint = [&](Acct& a, int i) {
    for (u64 v : {1000 + lo64(rnd()) % MAXM / 8, 1000 + lo64(rnd()) % 999, 1000ULL}) h.push_back(minto(L, a, v));
    L.filler(lo64(rnd()) % atoi(av[3]), sd * 99 + i);
    blk(L, {});
  };
  A.reserve(8);
  for (int i = 0; i < 4; i++) {
    A.push_back(acct(sd * 9 + i, 1 + (i > 1), 1 + i * 2 / 3));
    mint(A[i], 2 * i + 1);
  }
  L.to(2 * EL);
  for (int i = 0; i < 4; i++) mint(A[i], 2 * i + 2);
  for (int r = 0; r < N; r++) {
    Fr _;
    int i = r & 3, k = r >> 2;
    Held x = h[3 * i + 12 * (k & 1) + k % 3], y = h[3 * i + 12 * (k >> 1 & 1) + (k + 1) % 3];
    u64 w = 100 + lo64(rnd()) % 900;
    Plan P = plan(L, {{x, 0}, {y, 0}}, {{&A[(i + 1) & 3], x.v + y.v - w, 0}}, {&A[i]}, w, 50, 0);
    P.fill(L.h + GAP - 1, lo64(rnd()) % 50);
    O* n[2] = {};
    for (int j = 0; j < 2; j++)
      if (!P.e0[j])
        n[j] = R("segment release", [&] { return synced(0, L, (j ? y : x).cm(), mkof(P.sp[j], 0), 0, 1 + (r & 1)); });
#ifdef STAMPRULE
    O *a = acts(0, L, P, n), *s = R("Sig+Join", [&] { return close(0, P, a, A[i], 1); }),
      *b = R("Sig+Join alone", [&] { return close(0, P, 0, A[i], 1, 0, 0); }),
      *f = R("Flush", [&] { return facts(0, 0, L, P, n, -1, 1, 0, 1); }), *o = okobj(0, A[i], P);
    R("Join", [&] { return join(0, P, f, o, 1); });
    Es e = {{rnd(), rnd()}};
    O* q = R("Part", [&] { return part(0, P, 0, o, 1, 8, e, e); });
    if (q) R("PartClose", [&] { return pclose(0, P, pmerge(0, q, 0), f, 1); });
    if (f && b) R("Merge", [&] { return merge(0, f, b, 1); });
    if (s)
      R("Id", [&] {
        WST = TOP;
        return one1(0, S_ID, s, 0, 1);
      });
    R("Drop actions", [&] { return one1(0, S_DROP, a, 0, 1); });
  }
#else
    O *a = acts(0, L, P, n), *s = R("Sig+Join", [&] { return close(0, P, a, A[i], 1); }),
      *b = R("Sig+Join alone", [&] { return close(0, P, 0, A[i], 1, 0, 0); }),
      *f = R("Flush", [&] { return facts(0, 0, L, P, n, -1, 1, 0, 1); }), *o = okobj(0, A[i], P);
    R("Join", [&] { return join(0, P, f, o, 1); });
    Es e = {{rnd(), rnd()}};
    O* q = R("Part", [&] { return part(0, P, 0, o, 1, 8, e, e); });
    if (q) R("PartClose", [&] { return pclose(0, P, pmerge(0, q, 0), f, 1); });
    if (f && b) R("Merge", [&] { return merge(0, f, b, 1); });
    if (s) R("Id", [&] { return one1(0, S_ID, s, 0, 1); });
    R("Drop actions", [&] { return one1(0, S_DROP, a, 0, 1); });
  }
#endif
  for (auto& x : c) printf("%s\t%d\n", x.first.c_str(), x.second);
  printf("restarts\t%d\n", rs);
  fflush(0);
  _exit(0);
}
