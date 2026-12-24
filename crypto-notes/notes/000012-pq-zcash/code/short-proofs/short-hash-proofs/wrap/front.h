// front.h: the front end of Theorem C2, for prover and verifier. It ends in the claim v = sum_c eq(r, c) <U, row(c)>
// over the committed bits.
#pragma once
#include "layers.h"
#include "loader.h"

namespace wrap {
// The transcript. A round takes n elements from the prover (written to or read from the proof), grinds for an error
// of mark / |K|, and returns want challenges. expand is the same for many challenges and no message.
struct Channel {
  bool prover;
  virtual vector<K> round(K *message, int n, int mark, int want) = 0;
  virtual vector<K> expand(int mark, int want) = 0;
  virtual ~Channel() {}
};
struct Witness {
  Machine m;
  vector<u64> row; // padded() rows of lanes; dropped bits hold their known values
  explicit Witness(const Layout &L) : m(L.g) {}
  void fill(const Layout &L); // from the machine's lanes
};
struct EndClaim {
  vector<K> r, U; // U has 64 entries for each lane of a row
  K v;
  vector<u32> lanes; // with products in stage 1, these places in the table have the further weights late
  vector<K> late;
};
// pub holds the public values. paired selects the rounds of the inner wrap. w is null for the verifier.
EndClaim front(const Layout &L, const Machine &pub, const Witness *w, Channel &ch, bool paired);
// The unit option. U has the weights of one unit, and r the point at which the units are folded.
EndClaim front_in_units(const Layout &L, const Machine &pub, const Witness *w, Channel &ch);
// sum_c eq(r, c) <U, committed bits of row(c)>
K end_value(const Layout &L, const Witness &w, const EndClaim &e);

// Rounds that the back ends share.
// H on (A, B), folding the low bits of the index; A and B are null for the verifier. Appends the challenges.
void halve(Channel &ch, K *A, K *B, size_t n, int rounds, bool paired, K &v, vector<K> &x, vector<K> &xi);
// A sumcheck of degree 2 on sum_i A_i B_i over stride-spaced index bits: entry (i, k) is at i * stride + k.
void sumcheck(Channel &ch, K *A, K *B, size_t n, size_t stride, int rounds, bool paired, K &v, vector<K> &r);
} // namespace wrap
