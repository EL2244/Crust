// wrap.h: Wrap (Theorem C3) and the inner wrap (Theorem C7).
#pragma once
#include <string>
#include "table.h"

namespace wrap {
// A shape is written k1,q,tops,height,samples,a,eta,classes,g1,g2,gq,form,cap. The form is 0 for Wrap, 1 for an inner
// wrap and 2 for the Wrap above one, and each form has its own slice. The table has k = 16 k1 and
// n = tops 2^height. With classes 1 the samples lie in classes, and with 0 in one set. g1, g2 and gq are the bits
// ground before the samples, gamma and the positions. The prover keeps the number of digests on the wire at most cap
// (0 for no cap). k1 = 0 stands for the number of groups of 16 calls.
struct Shape {
  int k1, q, tops, height, samples, a, eta, classes, g1, g2, gq, form, cap;
  bool inner;
  explicit Shape(const std::string &s);
  int slice() const { return inner ? 1 : 2 + form / 2; }
  int arity() const { return inner ? 2 : 1; }
  int position_bits() const { return height + ceil_log2(tops); }
  int class_bits(int j) const; // bits of the trace that sample j fixes
  K sample(int j, K coin) const;
};
K fold_point(K coin); // zeta

struct Format {
  const Layout &L;
  Shape s;
  mutable Machine pub;                   // room for the public values
  int rows, row_bits, halves, half_bits; // halves: half-lanes of row(c)
  struct Slot {
    u32 group, half, row, hi;
  };
  vector<Slot> slots;
  int regular = 0; // the first rows hold one half-lane each, for all groups
  u64 digest[4];
  // With uncertified set, the shape need not be in certified.h (for tests).
  Format(const Layout &L, Shape s, bool uncertified = false);
};
struct Proof {
  vector<u8> wire, record;
};
struct Tamper { // cheating provers, for tests
  long element = -1, unground = -1, symbol = -1, sample = -1, row = -1;
  long adjust = -1; // carries a false claim through the checks on the sums, h and y'
};
// The machine of w has run on the inner record, whose public words are x.
Proof prove(const Format &f, const Witness &w, const u64 *x, Tamper t = {}, std::map<std::string, double> *log = nullptr);
// Returns the record; throws Refuse.
vector<u8> verify(const Format &f, const u64 *x, const vector<u8> &wire);
} // namespace wrap
