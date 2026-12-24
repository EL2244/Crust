// Proofs from provers that deviate, for verify.py. Each takes four lines: a label, and then the
// identifier, the public input and the proof in hexadecimal. The label gives this verifier's verdict.
#include "measure.h"
#include "payment.h"
using namespace fold;

// The same constraints, with a writer that publishes a negative fee as a residue modulo p.
struct Overspend : Payment {
  using Payment::Payment;
  bool well_formed(const std::vector<u64> &) const override { return true; }
  void balance(const std::vector<Wire> value[4]) override {
    Wire low, high;
    for (int n = 0; n < 4; n++)
      for (int i = 0; i < VALUE_BITS; i++) (i < 32 ? low : high).add(value[n][i], (n < 2 ? 1 : -1) * (1LL << i % 32));
    i64 fee = low.value + high.value * (1LL << 32);
    low.add(publish(fee & 0xffffffff), -1);
    Wire top = publish(from_int(fee >> 32));
    top.value = fee >> 32;
    high.add(top, -1);
    Wire carry = number((low.value >> 32) + 4, 3).add(constant(-4));
    require_zero(low.add(carry, -(1LL << 32))), require_zero(high.add(carry));
  }
};

int main() {
  Params par{"smaller, collapsing", 8, 17, 44, 131, 13, 15, 23.09, 54300};
  Payment rel(37, 74000);
  Overspend over(37, 74000);
  rel.compile(), over.compile();
  System sys(par, rel), lax(par, over), *prover = &sys;
  Stream s = key_stream({}, "faults");
  uint8_t tape[32] = {0};
  auto print = [&](const char *label, const Bytes &x, const Witness &w, Fault fault) {
    print_sample(label, sys, x, prover->prove(x, w, tape, nullptr, fault));
  };
  Secrets secrets = random_payment(rel, s);
  Witness w(rel.strips, rel.h1);
  Bytes x = rel.write(secrets, w);
  print("honest", x, w, NONE);
  Witness unused = w;
  unused.w.back() = 8;
  for (const Planted &p : planted) print(p.name, x, p.false_witness ? unused : w, p.fault);
  for (const Planted &p : planted_encodings) print(p.name, x, p.false_witness ? unused : w, p.fault);
  Misread misread(rel, x);
  System loose(par, misread);
  prover = &loose;
  for (auto &[name, z] : respellings(x, rel.tree.rows)) print(name, z, w, NONE);
  prover = &sys;
  int tree = 52, bits = tree + rel.tree.elements * 3, sibling = w.slot(tree + 3, 9)[11] & 1 ? 2 : 4;
  struct { const char *name; int strip, slot, lane, flip; } cells[] = {
      {"a bit of a G function", 7, 3, 40, 2},      {"a bit of a hash's output", 49, 1, 5, 1},
      {"a bit of a sibling", tree + 3, 9, 11, sibling},  {"one copy of a path bit", tree + 30, 2, 1, 1},
      {"a bit of a value", bits, 0, 9, 1},         {"a carry", bits, 5, 9, 4},
      {"a bit of the filler", bits + 9, 5, 9, 2},  {"an entry out of range", 51, 19, 63, 11}};
  for (auto c : cells) {
    Witness bad = w;
    bad.slot(c.strip, c.slot)[c.lane] ^= c.flip;
    print(c.name, x, bad, UNCHECKED);
  }
  std::pair<decltype(rel.tamper), const char *> tampered[] = {
      {Payment::INPUT_D, "a G function run on another d"},      {Payment::INPUT_B, "a G function run on another b"},
      {Payment::STATE_LOW, "a hash ended on another low word"}, {Payment::STATE_HIGH, "a hash ended on another high word"},
      {Payment::LEAF, "paths that start from other notes"},
      {Payment::NULLIFIER_KEY, "a nullifier under another key"},
      {Payment::APPROVAL_KEY, "a commitment to another approval key"},
      {Payment::OUTPUT_RHO, "an output whose rho is not the nullifier"}};
  for (auto [kind, name] : tampered) {
    rel.tamper = kind;
    Witness bad(rel.strips, rel.h1);
    Bytes y = rel.write(random_payment(rel, s), bad);
    print(name, y, bad, UNCHECKED);
  }
  secrets.out[0].value = secrets.out[1].value = (1ULL << VALUE_BITS) - 1;
  x = over.write(secrets, w), prover = &lax;
  print("outputs above the inputs, with the fee negative modulo p", x, w, UNCHECKED);
}
