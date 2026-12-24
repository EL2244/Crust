// A rank that the prover may choose is a tag. In the ranked profile the circuit requires only that ranks rise,
// and the receiver checks that a stamp's rank is the canonical one. Build with -DREAL -DHOOKS -DSTAMPRULE.
#include "forger.h"

static const char* received(O* o) try { return recv(0, *o), (const char*)0; } catch (Err& e) {
  return e.e;
}

int main() try {
  init();
  F value = fu(7);
  Request r = leaf(F0, &value);
  O* o = nO();
  forge(r, *o);
  o = one1(0, S_ID, o, 0, 1);
  const char* e = received(o);
  bool good = !e;
  printf("a release at the canonical rank, %llu: receiver %s\n", STV(o), verdict(e));
  r.p.st = 700000000;
  forge(r, *o);
  for (int i = 1; i <= 3; i++) {
    WST = STV(o) + 1;
    o = one1(0, S_ID, o, 0, 1);
    const char* dec = Decide(*o);
    e = received(o);
    printf("release %d of a stamp that starts at rank %llu: rank %llu; Dec %s; receiver %s\n", i, r.p.st, STV(o),
           verdict(dec), verdict(e));
    good &= !dec && e && STV(o) == r.p.st + i;
  }
  fflush(stdout);
  _exit(!good);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
