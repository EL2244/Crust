// The leaf and the closes of the smaller set, proved with the four-round lattice proof.
//   proofs         sizes, and tests of honest and faulty proofs
//   proofs faults  the tests alone, for mutants.py in the folder of the proof
//   proofs times   times on one core
//   proofs sample  honest and faulty proofs, for second_verifier.py
#include "measure.h"
#include "relations.h"
using namespace fold;

static const DigestShape DIGEST{5, 3, 136, 40};
static Stream s = key_stream({}, "test");
static std::string mode;

static void measure(System &sys, double setup, int entries, Next next, Write write) {
  if (mode == "times") time_proofs(sys, s, 301, next, write, setup);
  else if (mode == "sample") write_sample(sys, next, write);
  else describe(sys, entries), size_proofs(sys, s, mode == "faults" ? 3 : 200, next, write);
}
static void forge(const char *name, System &sys, const Bytes &x, const Witness &w, Stream &s = ::s) {
  uint8_t tape[32] = {0};
  if (mode == "sample") print_sample(name, sys, x, sys.prove(x, w, tape, nullptr, UNCHECKED));
  else refuse(name, sys, x, w, s);
}
static i64 net(const Secrets &x) { return x.in[0].value + x.in[1].value - x.out[0].value - x.out[1].value; }

// A payment that balances against a public fee, and the same payment as a leaf with a value commitment.
static void leaves(int filler, int h2, int leaf_h2, double sigma, double leaf_sigma) {
  Secrets x;
  Timer timer;
  Payment plain(37, filler);
  plain.compile();
  System a({"binding", 8, h2, 24, 86, 13, 15, 22.97, sigma, 512, 5000, DIGEST}, plain);
  measure(a, timer.ms(), plain.entries, [&] { x = random_payment(plain, s); }, [&](Witness &w) { return plain.write(x, w); });
  timer = {};
  Leaf leaf(filler);
  leaf.compile();
  System b({"binding", 8, leaf_h2, 24, leaf_h2 > 17 ? 88 : 86, 13, 15, 22.97, leaf_sigma, 512, 5000, DIGEST}, leaf);
  auto next = [&] { x = random_payment(leaf, s), leaf.opening = Opening(net(x)); };
  measure(b, timer.ms(), leaf.entries, next, [&](Witness &w) { return leaf.write(x, w); });
  if (mode == "times") return;
  Witness w(leaf.strips, leaf.h1);
  leaf.opening = Opening(net(x) + 1);
  forge("a commitment to one more than the net value", b, leaf.write(x, w), w);
  leaf.opening = Opening(net(x)), leaf.opening.r[77] ^= 1;
  forge("an opening with one bit changed", b, leaf.write(x, w), w);
  leaf.opening.r[77] ^= 1, leaf.opening.cv[TOP + 1] = add(leaf.opening.cv[TOP + 1], 1);
  forge("a commitment with one limb's row changed", b, leaf.write(x, w), w);
  leaf.opening = Opening(net(x)), leaf.opening.cv[70] = add(leaf.opening.cv[70], 1);
  forge("a commitment with one row of A changed", b, leaf.write(x, w), w);
}

// The sum of n fresh commitments, which the closer first puts through check (G).
static Opening group(int n) {
  Opening sum;
  static i64 cv[ARITY][200];
  for (int i = 0; i < n; i++) {
    i64 size = s.word() >> 9;
    Opening o(s.word() & 1 ? size : -size);
    sum.add(o), memcpy(cv[i], o.cv, sizeof o.cv);
  }
  if (!vc_check(n, n, cv, sum.r.data(), sum.x)) abort();
  return sum;
}

static void close(bool transfer, int h1, const Params &p) {
  Timer timer;
  Close rel(transfer, h1);
  System sys(p, rel);
  double setup = timer.ms();
  Opening sum, fresh;
  uint8_t sighash[32];
  int count = 0;
  auto next = [&] {
    sum = group(1 + count++ % ARITY), s.fill(sighash, 32);
    if (transfer) fresh = Opening(sum.value());
  };
  auto write = [&](Witness &w) { return rel.write(sighash, transfer ? 3 : sum.value(), sum, fresh, w); };
  measure(sys, setup, rel.entries, next, write);
  if (mode == "times") return;
  Witness w(rel.strips, h1);
  count = ARITY - 1, next();
  Bytes x = write(w);
  if (mode != "sample") {
    generic_faults(sys, x, w, s);
    uint8_t tape[32] = {0};
    Bytes proof = sys.prove(x, w, tape);
    int accepted = 0;
    for (int byte = 0; byte < (transfer ? 40 : 32); byte++) x[byte] ^= 1, accepted += sys.verify(x, proof), x[byte] ^= 1;
    printf("  the proof under another sighash%s: %d accepted\n", transfer ? " or position" : "", accepted);
    Bytes longer = x;
    longer.push_back(0);
    printf("  a public input with a byte added: %s\n",
           sys.verify(longer, sys.prove(longer, w, tape, nullptr, UNCHECKED)) ? "ACCEPTED" : "refused");
    Params few = p;  // with three candidates to a seed, seeds without a challenge are common
    few.challenge.tries = 3;
    System other(few, rel);
    bool ok = other.verify(x, other.prove(x, w, tape, nullptr, NO_CHALLENGE));
    printf("  a seed with no candidate that passes: %s (%s)\n", ok ? "ACCEPTED" : "refused", other.failed);
  }
  Opening honest = sum;
  if (transfer) {
    fresh = Opening(sum.value() + 1);
    forge("a fresh commitment to one more than the sum", sys, write(w), w);
    fresh = Opening(sum.value()), fresh.r[5] ^= 1;
    forge("a fresh opening with one bit changed", sys, write(w), w);
  } else {
    forge("a balance one above the sum", sys, rel.write(sighash, sum.value() + 1, sum, fresh, w), w);
  }
  // A limb that is q lower opens the same C. Every equation then holds, and only a carry of about 2^20 is out of range.
  sum.x[0] -= P;
  if (transfer) fresh = Opening(sum.value());
  forge("a value q below the sum, with a long carry", sys, write(w), w);
  sum = honest;
  if (transfer) fresh = Opening(sum.value());
  if (transfer) {  // Here the carries are short, and a limb of x* is out of range.
    Stream tapes = key_stream({}, "tapes");
    sum.x[0] += P, fresh.x[0] += P;
    forge("a fresh commitment opened to q more, with a long limb", sys, write(w), w, tapes);
    sum.x[0] -= P, fresh.x[0] -= P;
  }
  for (int row : {70, TOP + 3}) {
    sum.cv[row] = add(sum.cv[row], 1);
    forge(row < TOP ? "a sum with one row of A changed" : "a sum with one limb's row changed", sys, write(w), w);
    sum = honest;
    if (!transfer) continue;
    fresh.cv[row] = add(fresh.cv[row], 1);
    forge(row < TOP ? "a fresh commitment with one row of A changed" : "a fresh commitment with one limb's row changed",
          sys, write(w), w);
    fresh = Opening(sum.value());
  }
  sum.r[9] ^= 1;
  forge("a summed opening with one entry changed", sys, write(w), w);
  // Eight commitments whose bit 0 is set add up to a true opening with an entry above the arity.
  sum = Opening();
  for (int n = 0; n < ARITY + 1;)
    if (Opening o(n ? 0 : honest.value()); o.r[0]) sum.add(o), n++;
  forge("a true sum of eight commitments", sys, write(w), w);
}

int main(int argc, char **argv) {
  if (argc > 1) mode = argv[1];
  commitment_key();
  close(false, 6, {"binding", 3, 10, 24, 74, 15, 16, 22.95, 69900, 2048, 16384, DIGEST, 12, {}, true});
  close(true, 10, {"binding", 3, 8, 26, 66, 16, 17, 24.05, 80700, 8192, 65536, DIGEST, 12, {}, true});
  leaves(0, 15, 15, 55000, 55000);
  leaves(74000, 17, 18, 51700, 50200);
}
