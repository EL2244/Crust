// controls of unlinked slots: a child's set swapped under Merge; worst-shaped junk set under the blind node
#include "driver.h"
#include <unistd.h>
int main(int ac, char** av) {
  if (ac > 1) ULX = atoi(av[1]);
  if (ac > 2) DEL = 1ULL << C_CNT;
  init();
  {
    O* o = nO();
    Sw& p = S_(S_ACTOUT);
    p.st = 1;
    static F e[8192] = {F1};
    CLK = 9;
    force = 1;
    auto w = rprove(p, 0, 0, e, *o, 0, F0);
    force = 0;
    if (!w) w = Decide(*o);
    CLK = 0;
    printf("stamp word 1, clock open, CNT rows %s: %s\n", ac > 2 ? "deleted" : "on", w ? w : "ACCEPTED");
  }
  RETRY = 0;
  static F s[8192];
  for (int J = 0; J < 2; J++) {
    O *z = flush(0, 0, 0, 0, F1), *y = nO(), *o = nO();
    *y = *z;
    expect({F1, fu(7)}, s);
    memcpy(ST(*y), s, sizeof s);
    Sw& p = S_(S_MERGE);
    wv<WGen>(p).x = F1;
    ULK = force = 1;
    auto e = rprove(p, J ? z : y, J ? y : z, s, *o, 0, F0);
    ULK = force = 0;
    if (!e) e = Decide(*o);
    printf("ULX %d, set of child %d swapped: %s\n", ULX, J, e ? e : "ACCEPTED");
  }
  Led L;
  L.to(EL);
  int r[2] = {};
  for (int k = 0; k < 2; k++)
    for (int i = 0; i < 6; i++) {
      Fr _;
      Sw& p = S_(S_INGEST);
      auto& w = wv<WIngest>(p);
      w.g0 = w.g1 = F1;
      F c = rnd();
      for (int j = 0; j < 8192; j++) s[j] = j % 4096 < 3000 ? c : F0;
      p.s3 = s;
      O* x = go(0, p, 0, 0);
      try {
        if (k) one1(0, S_ID, x, 0, 1);
        else {
          O* a = go(0, S_(S_ACTOUT), 0, 0);
          memcpy(ST(*a), s, sizeof s);
          one1(0, S_DROP, a, 0, 1);
        }
      } catch (Err& e) { r[k]++; }
    }
  printf("constant-coefficient set: refused %d/6 when unlinked (Drop), %d/6 when carried (Id)\n", r[0], r[1]);
  fflush(0);
  _exit(0);
}
