// The wallet proof of Section H at both heights of both sets, three shapes without filler, and the shape
// in the lattice baseline of release-then-absorb.md.
//   wallet_proof          sizes, and tests of honest and faulty proofs
//   wallet_proof faults   the tests of the first shape alone, for mutants.py
//   wallet_proof times    times on one core
//   wallet_proof sample   writes a public input and a proof of each shape, for verify.py
#include <algorithm>
#include <cstdio>
#include "blake3.h"
#include "measure.h"
#include "payment.h"
using namespace fold;

struct Shape {
  Params par;
  int tree_rows, filler;
};
static const DigestShape SHORT{5, 3, 136, 40}, SMALL{8, 3, 136, 40}, SHORT_LARGE{7, 4, 104, 55}, LARGE{10, 4, 104, 55};
static const Shape shapes[] = {
    {{"smaller, binding", 8, 17, 24, 86, 13, 15, 22.97, 51700, 512, 5000, SHORT}, 37, 74000},
    {{"smaller, collapsing", 8, 17, 44, 131, 13, 15, 23.09, 54300, 512, 5000, SMALL}, 37, 74000},
    {{"larger, binding", 10, 17, 33, 100, 14, 15, 23.64, 75000, 512, 5000, SHORT_LARGE}, 53, 88000},
    {{"larger, collapsing", 10, 17, 56, 149, 14, 15, 23.76, 75000, 512, 5000, LARGE}, 53, 88000},
    {{"smaller, binding, no filler", 8, 15, 24, 86, 13, 15, 22.97, 55000, 512, 5000, SHORT}, 37, 0},
    {{"smaller, collapsing, no filler", 8, 15, 44, 131, 13, 15, 23.09, 57800, 512, 5000, SMALL}, 37, 0},
    {{"larger, collapsing, no filler", 10, 15, 56, 149, 14, 15, 23.76, 79800, 512, 5000, LARGE}, 53, 0},
    {{"lattice baseline", 8, 15, 24, 86, 13, 15, 22.6, 40700, 512, 5000, SHORT, 10}, 37, 0},
};

static Digest keyed(const Digest &key, const void *in, size_t n) {
  blake3_hasher h;
  Digest out;
  blake3_hasher_init_keyed(&h, (const uint8_t *)key.data());
  blake3_hasher_update(&h, in, n), blake3_hasher_finalize(&h, (uint8_t *)out.data(), 32);
  return out;
}
static Digest role(u32 r) {
  Digest k;
  for (int i = 0; i < 8; i++) k[i] = IV[i] ^ r;
  return k;
}
static Digest pair(const Digest &key, const Digest &a, const Digest &b) {
  Digest in[2] = {a, b};
  return keyed(key, in, 64);
}
static Digest note(const Digest &address, const Digest &rho, const Digest &randomness, u64 value) {
  struct {
    Digest a, b, c;
    u64 value;
  } in = {address, rho, randomness, value};
  return keyed(role(3), &in, 104);
}
// The public hashes, computed with the BLAKE3 library, against those that the circuit publishes.
static bool agrees_with_library(const Payment &rel, const Secrets &s, const Bytes &x) {
  std::vector<Digest> want;
  for (const Spend &in : s.in) {
    Digest address = pair(role(2), pair(role(1), in.nullifier_key, in.approval_key), in.diversifier);
    want.push_back(pair(in.nullifier_key, in.rho, note(address, in.rho, in.randomness, in.value)));
    want.push_back(pair(role(4), in.approval_key, in.salt));
  }
  for (int n = 0; n < 2; n++) want.push_back(note(s.out[n].address, want[2 * n], s.out[n].randomness, s.out[n].value));
  want.push_back(pair(role(5), s.out[0].randomness, s.out[1].randomness));
  BitReader r(x.data(), x.size());
  for (int i = 0; i < rel.tree.rows; i++) r.residue();
  bool same = true;
  for (const Digest &d : want)
    for (u32 word : d) same &= r.residue() == word;
  return same;
}

static void faults(Payment &rel, System &sys, Stream &s) {
  Secrets secrets = random_payment(rel, s);
  Witness w(rel.strips, rel.h1);
  Bytes x = rel.write(secrets, w);
  printf("  hashes agree with the BLAKE3 library: %s\n", agrees_with_library(rel, secrets, x) ? "yes" : "NO");
  generic_faults(sys, x, w, s);
  int tree = 52, bits = tree + rel.tree.elements * 3, sibling = w.slot(tree + 3, 9)[11] & 1 ? 2 : 4;
  struct {
    const char *name;
    int strip, slot, lane, flip;
  } cells[] = {{"a bit of a G function", 7, 3, 40, 2}, {"a bit of a hash's output", 49, 1, 5, 1},
               {"a bit of a sibling", tree + 3, 9, 11, sibling}, {"one copy of a path bit", tree + 30, 2, 1, 1},
               {"a bit of a value", bits, 0, 9, 1},        {"a carry", bits, 5, 9, 4},
               {"a bit of the filler", bits + 9, 5, 9, 2}};
  for (auto c : cells) {
    Witness bad = w;
    bad.slot(c.strip, c.slot)[c.lane] ^= c.flip;
    refuse(c.name, sys, x, bad, s);
  }
  Secrets other = secrets;
  other.in[1].siblings[12][3] ^= 1;
  Witness second(rel.strips, rel.h1);
  refuse("a second path that misses the anchor", sys, rel.write(other, second), second, s);
  other = secrets, other.out[0].value++;
  Bytes y = rel.write(other, second);
  std::copy(x.end() - 10, x.end(), y.end() - 10);
  refuse("an output worth one more, at the same fee", sys, y, second, s);
  int tag = 36 * (rel.tree.rows + 48);
  y = x, y[tag / 8] ^= 1 << tag % 8;
  refuse("another tag on the outputs", sys, y, w, s);
  std::pair<decltype(rel.tamper), const char *> tampered[] = {
      {Payment::INPUT_D, "a G function run on another d"},          {Payment::INPUT_B, "a G function run on another b"},
      {Payment::STATE_LOW, "a hash ended on another low word"},     {Payment::STATE_HIGH, "a hash ended on another high word"},
      {Payment::LEAF, "paths that start from other notes"}};
  for (auto [kind, name] : tampered) {
    rel.tamper = kind;
    refuse(name, sys, rel.write(random_payment(rel, s), second), second, s);
  }

  Stream more = key_stream({}, "more faults");
  std::pair<decltype(rel.tamper), const char *> rewired[] = {{Payment::NULLIFIER_KEY, "a nullifier under another key"},
                                                             {Payment::APPROVAL_KEY, "a commitment to another approval key"},
                                                             {Payment::OUTPUT_RHO, "an output whose rho is not the nullifier"}};
  for (auto [kind, name] : rewired) {
    rel.tamper = kind;
    refuse(name, sys, rel.write(secrets, second), second, more);
  }
  rel.tamper = Payment::HONEST;
  other = secrets, other.in[0].siblings[12][3] ^= 1, rel.write(other, second);
  refuse("a first path that misses the anchor", sys, x, second, more);
  other = secrets, other.out[0].value += 1ULL << 32, y = rel.write(other, second);
  std::copy(x.end() - 10, x.end(), y.end() - 10);
  refuse("an output worth 2^32 more, at the same fee", sys, y, second, more);
  uint8_t tape[32] = {0};
  auto show = [&](const char *name, bool ok) { printf("  %s: %s (%s)\n", name, ok ? "ACCEPTED" : "refused", sys.failed); };
  second = w, second.w.back() = 8;
  for (const Planted &p : planted_encodings)
    show(p.name, sys.verify(x, sys.prove(x, p.false_witness ? second : w, tape, nullptr, p.fault)));
  Misread misread(rel, x);
  System lax(sys.par, misread);
  for (auto &[name, z] : respellings(x, rel.tree.rows)) show(name, sys.verify(z, lax.prove(z, w, tape)));
}

// The shift v when the tree is nearly empty. The tree's hash is linear, so empty leaves of zeros give nodes of zeros.
static void lone(Payment &rel, System &sys, Stream &s) {
  Node zeros(rel.tree.rows), fixed(rel.tree.rows);
  std::copy(IV, IV + 8, fixed.begin());
  for (const Node &empty : {fixed, zeros}) {
    std::vector<double> shift;
    for (int i = 0; i < 200; i++) {
      Witness w(rel.strips, rel.h1);
      uint8_t tape[32];
      Report r;
      s.fill(tape, 32);
      Bytes x = rel.write(lone_payment(rel, s, empty), w);
      sys.prove(x, w, tape, &r), shift.push_back(r.shift);
    }
    printf("  |v| / T in a tree of two notes, with empty leaves of %s: mean %.3f, deviation %.3f, most %.3f\n",
           empty[0] ? "fixed words" : "zeros", mean(shift), spread(shift), *std::max_element(shift.begin(), shift.end()));
  }
}

int main(int argc, char **argv) {
  std::string mode = argc > 1 ? argv[1] : "";
  Stream s = key_stream({}, "test");
  if (mode == "times") {
    u64 state[25] = {1};
    double ms = milliseconds([&] {
      for (int i = 0; i < 1000000; i++) keccak_f(state);
    });
    printf("one block of h on one lane: %.0f ns%s\n", ms, state[0] ? "" : " ");
  }
  for (const Shape &shape : shapes) {
    Timer setup;
    Payment rel(shape.tree_rows, shape.filler);
    rel.compile();
    System sys(shape.par, rel);
    double setup_ms = setup.ms();
    Secrets secrets;
    auto next = [&] { secrets = random_payment(rel, s); };
    auto write = [&](Witness &w) { return rel.write(secrets, w); };
    if (mode == "times") time_proofs(sys, s, 301, next, write, setup_ms);
    else if (mode == "sample") write_sample(sys, next, write);
    else {
      describe(sys, rel.entries);
      size_proofs(sys, s, mode == "faults" ? 3 : 200, next, write);
      if (shape.filler) faults(rel, sys, s);
      if (mode == "faults") break;
      if (shape.filler) lone(rel, sys, s);
    }
  }
}
