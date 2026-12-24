// The attack on a verifier that reads its bounds from the instances.
//
// A leaf of norm 2^12.5 beta is merged, level by level, with a cut input whose witness is zero.
// Built with -DFLOAT_BOUND, the cut input names its true cap, a negative bound or an undefined one.
#include "sample.h"

static void attack(const NarrowTable& table, const char* name, double bound) {
  Random random{2};
  Held victim = gaussian_leaf(table, random, 68 * std::pow(2, 12.5));
  printf("%s\n", name);
  for (int level = 2; level <= table.levels; level++) {
    Side side = Side(level % 2);
    Held cut = leaf(table, table.merge(1, opposite(side)), matrix(table, [] { return 0; }));
    cut.input.instance.claim = Vec(table.claim_length(table.ids[cut.input.instance.id]));
    cut.input.instance.claim.zero();
#ifdef FLOAT_BOUND
    cut.input.instance.bound = bound;
#endif
    Step s = merge(table, table.merge(level, side), {&victim, &cut}, RECKLESS);
    if (s.refusal) {
      printf("  merge %d refused: %s\n", level - 1, s.refusal);
      return;
    }
    victim = s.out;
    bool done = decide(table, victim.input, victim.witness);
    printf("  merge %d accepted, norm 2^%.2f beta%s\n", level - 1, std::log2(typical(victim.witness) / 68),
           done ? ", and the decider accepts the root" : "");
    if (done) return;
  }
}

int main() {
  NarrowTable table(16, 16, 4, 14);
  table.seal();
#ifdef FLOAT_BOUND
  attack(table, "Bounds from the instances, the sibling names its true cap", 68 * 256);
  attack(table, "Bounds from the instances, the sibling names -1e30", -1e30);
  attack(table, "Bounds from the instances, the sibling names NaN", NAN);
#else
  attack(table, "Bounds from the table", 0);
#endif
}
