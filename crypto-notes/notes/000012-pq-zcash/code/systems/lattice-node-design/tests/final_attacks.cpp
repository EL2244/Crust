// The final proof (Appendix A, Section 4): honest runs, changed bytes, false statements, releases that Dec
// refuses, and a prover who deviates in one message. Build with -DREAL -DHOOKS.
#include "forger.h"

static int wrong;
// by: the check that should refuse it
static void refused(const char* what, const char* e, const char* by) {
  printf("  %-44s %s%s\n", what, e ? "refused: " : "ACCEPTED", e ? e : "");
  wrong += !e || strcmp(e, by);
}
static O* released(O* x) { return one1(0, S_ID, x, 0, 1); }

int main() try {
  init();
  F seven = fu(7);
  O *a = nO(), *t = nO();
  forge(leaf(fu(5), &seven), *a);
  O *good = released(a), *big = a;
  for (int i = 0; i < 12; i++) big = merge(0, big, big);
  printf("matrix %d x 64; %zu constraints read hidden values, with %d products; %zu are checked directly\n", Z.nr,
         Z.cs.size(), Z.np, Z.pu.size());
  size_t lo = ~0, hi = 0;
  for (int i = 0; i < 40; i++) {
    Fr frame;
    O* o = released(i & 1 ? big : good);
    By b = seal(*o, pubof(*o, 1));
    wrong += !!checkseal(b, pubof(*o, 1));
    lo = std::min(lo, b.size()), hi = std::max(hi, b.size());
  }
  printf("40 honest releases, of 1 and of 4,096 roots: %d refused; %zu to %zu bytes\n", wrong, lo, hi);

  Pub p = pubof(*good, 1);
  By bytes = seal(*good, p);
  int flips = 0, passed = 0;
  for (size_t i = 0; i < bytes.size(); i += 283, flips++) {
    By b = bytes;
    b[i] ^= 1 << i % 8;
    passed += !checkseal(b, p);
  }
  printf("changed bytes\n  one bit in every 283rd byte: %d of %d accepted\n", passed, flips);
  wrong += passed;
  By cut(bytes.begin(), bytes.end() - 1), more = bytes;
  more.push_back(0);
  refused("last byte removed", checkseal(cut, p), "path");
  refused("one byte added", checkseal(more, p), "format");

  puts("a false statement, given to both sides");
  auto falsely = [&](const char* what, const char* by, auto change) {
    Poly set(p.set, p.set + 8192);
    Pub s = p;
    s.set = set.data();
    change(s, set);
    refused(what, checkseal(seal(*good, s), s), by);
  };
  falsely("the type in the header", "cells", [](Pub& s, Poly&) { s.hdr[0] = fu(T_STRETCH); });
  falsely("the anchor in the header", "cells", [](Pub& s, Poly&) { s.hdr[ST_ANC] += F1; });
  falsely("a rank of 1", "future", [](Pub& s, Poly&) { s.cnt = F1; });
  CLK = 1;
  falsely("the same, past the test of the rank", "cells", [](Pub& s, Poly&) { s.cnt = F1; });
  CLK = 0;
  falsely("a coefficient of the set", "cells", [](Pub&, Poly& x) { x[0] += F1; });
  falsely("a set that is not monic", "set not monic", [](Pub&, Poly& x) { x[1] += F1; });

  puts("a proof that Dec refuses");
  auto broken = [&](const char* what, const char* by, auto change) {
    *t = *good;
    change(*t);
    t->hu = t->pk = 0;
    if (!Decide(*t)) puts("Dec accepts"), wrong++;
    // A changed message gives other challenges, and a few in a hundred of these fail a public row first.
    const char* e = final_proof(*t);
    refused(what, e, e && !strcmp(e, "public row") && !strcmp(by, "cells") ? e : by);
  };
  broken("an entry of z", "cells", [](O& o) { o.z[777]++; });
  broken("a commitment in G1", "cells", [](O& o) { o.G1[300] += F1; });
  broken("a shift", "cells", [](O& o) { o.G1[SG + 32] += F1; });
  broken("U_Y", "cells", [](O& o) { o.Uy[5] += F1; });
  broken("a value in G3", "cells", [](O& o) { o.G3[64 * 12 + 3] += F1; });
  broken("lambda*", "cells", [](O& o) { o.G3[64 * K + 13] += F1; });
  broken("b*", "cells", [](O& o) { o.G3[64 * K + SM + 2] += F1; });
  broken("the commitment of column 0", "cells", [](O& o) { o.G3[O0] += F1; });
  broken("a coefficient of a sumcheck", "cells", [](O& o) { o.m2[10][2] += F1; });
  broken("the mode bit", "not a release", [](O& o) { o.G1[MO + M_MB] = F0; });
  refused("a valid proof in mode P", final_proof(*a), "not a release");

  puts("a prover who deviates in one message");
  auto deviate = [&](const char* what, const char* by, At at, std::function<void(void*, void*)> change) {
    HOOK = [=](At w, void* x, void* y) {
      if (w == at) change(x, y);
    };
    hook = [](At w, void* x, void* y) { HOOK(w, x, y); };
    By b = seal(*good, p);
    hook = 0;
    refused(what, checkseal(b, p), by);
  };
  deviate("a bit under a digest", "cells", SEAL_CELLS,
          [](void* x, void* c) { ((int16_t*)x)[64 * Z.R[4] + 1000] = ((int8_t*)c)[3 * NC + 1000] ^= 1; });
  deviate("a smaller norm of z", "cells", SEAL_NORM, [](void* x, void*) { --*(u64*)x; });
  deviate("a projected value", "last claim", SEAL_PROJECTION, [](void* x, void*) { ((int*)x)[7]++; });
  deviate("integer sums with the same total", "last claim", SEAL_SUMS,
          [](void* x, void*) { ((i64*)x)[20] += 32, ((i64*)x)[21]--; });
  const char* table[] = {"the table of level 1", "the table of level 2", "the last table"};
  for (int level = 0; level < 3; level++)
    deviate(table[level], level < 2 ? "last claim" : "last fold", SEAL_TABLE, [=](void* x, void* y) {
      if (*(int*)y == level) ((X*)x)[3] = ((X*)x)[3] + X1;
    });
  deviate("a projected value out of range", "projection", SEAL_PROJECTION,
          [](void* x, void*) { ((int*)x)[7] = (1 << YB_) + 1; });
  printf("no deviation: %s\n%d unexpected results\n", verdict(final_proof(*good)), wrong += !!final_proof(*good));
  fflush(stdout);
  _exit(wrong != 0);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
