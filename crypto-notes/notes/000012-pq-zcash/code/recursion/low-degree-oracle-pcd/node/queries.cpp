// queries.cpp: counts the rounds of a proof and the queries on the cube.   queries layers
// Grinding tries are left out here; costs/queries.py adds their mean and the points off the cube.
#include "step.h"

static u64 calls;
static void count(const K *, u32, const K *, int, int) { calls++; }

// Rounds are the calls of the Fiat-Shamir chain from the one that holds the nonce, which is the first to draw
// challenges. Calls with eight outputs draw challenges.
static void verifier(const char *name, const Prog &p, const Shape *sh) {
  int rounds = 0, draws = 0, height = 0;
  for (auto &c : p.calls)
    if ((c.tag & 0xf8000000u) == TCH) draws += c.J == 8, rounds += draws > 0;
  for (int k = 0; k < 3; k++) // calls from a column's first hash input to the top of its stratum
    height = std::max(height, sh[k].nblk() + sh[k].nlev());
  printf("%s: rounds %d, with challenges %d, tallest of trees 0 to 2 %d\n", name, rounds, draws, height);
}

template <class F> static u64 counted(F f) {
  calls = 0;
  logf_ = count;
  f();
  logf_ = 0;
  return calls;
}

int main(int argc, char **argv) {
  if (argc != 2) DIE("queries layers");
  P.nl = atoi(argv[1]);
  setup(1, 0);
  world(30, 25, 40);
  verifier("mergeable", PT, P.sh);
  verifier("final", PX, P.sh + 4);
  Obj a = mkleaf(1, 2), b = mkleaf(3, 3), m;
  Cheat final_form;
  final_form.term = 1;
  printf("prover mergeable %llu\n", (unsigned long long)counted([&] { m = two(a, b, 4).run(); }));
  printf("verifier mergeable %llu\n", (unsigned long long)counted([&] { verify(m.pf); }));
  printf("prover final %llu\n", (unsigned long long)counted([&] { m = two(a, b, 4).run(final_form); }));
  printf("verifier final %llu\n", (unsigned long long)counted([&] { verify(m.pf, 0, 1); }));
  VK w;
  for (int i = 0; i < 5; i++)
    printf("signature %llu\n", (unsigned long long)counted([&] { AC_[0].k[0].sign(rd2(), w); }));
}
