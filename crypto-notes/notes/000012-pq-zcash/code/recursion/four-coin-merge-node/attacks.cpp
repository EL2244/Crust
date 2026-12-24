// Three attacks on weakened forms (Section G). Each build runs all three, and only the attack
// on the rule that the build drops succeeds.
#include "samples.h"

// The input is moved within the kernel of its weight, after the weight is known.
u32 false_input() {
  NodePtr n = make(no_child(), no_child());
  const Poly& g = prover().system.image_weight;
  Poly e0{}, e1{};
  e0.c[0] = e1.c[1] = 1;
  n->proof.records.back().x.image += pair(e1, g) * e0 - pair(e0, g) * e1;
  return verify(n->proof);
}

// The sibling's body fails its first sum. The constant kappa_0 of the cut absorbs the error.
u32 false_sibling() {
  NodePtr cut = make(no_child(), no_child());
  Payload y = random_payload();
  Input x = y.input();
  Poly shift_by{};
  shift_by.c[0] = 1, x.image += shift_by;
  NodePtr sibling = make(no_child(), no_child(), y, x);
  K error = -pair(shift_by, prover().system.image_weight);
  printf("    the sibling alone: %s\n", failures(sibling->verdict).c_str());
  NodePtr parent = make(cut->cut(), sibling->expanded());
  const Slot* s = prover().system.slot;
  parent->proof.records.back().slot[0].token->pub.kappa0 += s[1].sum1 * error * inverse(s[0].sum1);
  return verify(parent->proof);
}

// The child's last digest hashes the bits of r + q in place of a residue r.
u32 second_bits() {
  Poly other[RANK1];
  Tamper t;
  t.digest = [&](int i, const Poly* p, Digest& d) {
    if (i < 3) return true;
    for (int u = 0; u < DEG; u++) {
      if (q < 1ULL << 40 && p[0].c[u] + q >= 1ULL << 40) continue;
      other[0] = p[0], other[1] = p[1], other[0].c[u] += q;
      Row bits[BITROWS];
      bit_planes(bits, other);
      d = hash_bits(bits);
      return true;
    }
    return false;
  };
  Payload y = random_payload();
  NodePtr child = make(no_child(), no_child(), y, y.input(), nullptr, t);
  printf("    the child alone: %s, after %d nonces\n", failures(child->verdict).c_str(), prover().nonces + 1);
  std::copy(other, other + RANK1, child->admitted.open.p[3]);
  return make(child->expanded(), no_child())->verdict;
}

int main() {
#if defined WEAK_NO_INPUT
  puts("Weakened: the public input is left out of the header");
#elif defined WEAK_CUT_TOKEN
  puts("Weakened: the public coefficients of a cut are left out of the header");
#elif defined WEAK_SMALL_Q
  puts("Weakened: q = 2^40 - 1048755");
#else
  puts("As specified");
#endif
  NodePtr leaf = make(no_child(), no_child());
  printf("  honest merge: %s\n", failures(make(leaf->cut(), leaf->expanded())->verdict).c_str());
  printf("  false input: %s\n", failures(false_input()).c_str());
  printf("  false sibling: %s\n", failures(false_sibling()).c_str());
  printf("  parent of a child that fails (D): %s\n", failures(second_bits()).c_str());
}
