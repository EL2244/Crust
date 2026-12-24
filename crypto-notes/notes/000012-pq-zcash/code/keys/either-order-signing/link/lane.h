// The link lane: the ring equation of two shifted keys as products in the exponent of x.
// An index d = 128 key + 16 j + x names a lane block, and a set of lane rows and nodes.
#pragma once
#include <array>
#include <memory>
#include <string>
#include "field.h"

namespace lane {
constexpr int Q = 8380417, KEYS = 2, D = 8, ND = 1 << D, NODES = 128, LEAVES = 64, SIDE = 5;
constexpr int HASH_MESSAGE = 64 * 46;  // first bit of the message words in a hash block

// What the circuit file says of the lane
struct Spec {
  int rows = 8, cols = 7, degree = 1;  // A is rows by cols; X^256 + 1 is split into factors of this degree
  u32 psi = 1753;
  u32 cap = 0;                         // bound on the squared norm of (r, e'), or 0
  std::vector<int> w_r, w_t, w_h, w_e; // weights of the bits of r, t1, h and e' in the link equation
  std::vector<int> hash_blocks[KEYS];  // the blocks whose messages hold the planes of h
  std::vector<u32> matrix;             // 256 (cols i + j) + n
  int force_quotient = 0;              // tests: this many quotient bits at every stage
};

// Where a factor finds its bit, given (key, j, x)
struct Address {
  enum Kind : u8 { BIT, XOR, PREVIOUS, ONE } kind = ONE;
  int8_t j0 = -1, x0 = -1;  // fixed part of the block index, or -1 for the row's own; the row's own part then moves the position
  int pos = 0, pos2 = 0;    // bit in the block; second bit of an XOR
  bool operator==(const Address& o) const { return kind == o.kind && j0 == o.j0 && x0 == o.x0 && pos == o.pos && pos2 == o.pos2; }
  int block(int d) const { return kind == PREVIOUS ? d - 1 : (d & 128) + 16 * (j0 < 0 ? d >> 4 & 7 : j0) + (x0 < 0 ? d & 15 : x0); }
  int shift(int d) const { return (j0 < 0 ? 0 : d >> 4 & 7) + (x0 < 0 ? 0 : d & 15); }
};
typedef std::array<int64_t, 4> Digits;
enum Depends : u8 { ON_NOTHING = 0, ON_X = 1, ON_J = 2, ON_BOTH = 3 };
inline int variants(int dep) { return (dep & ON_X ? 16 : 1) * (dep & ON_J ? 8 : 1); }
inline int variant(int dep, int d) { return dep == ON_BOTH ? d & 127 : dep == ON_X ? d & 15 : dep == ON_J ? d >> 4 & 7 : 0; }

struct Leaf {
  Address at;
  u8 dep = ON_NOTHING;
  bool quotient = false;
  std::vector<Digits> tau = {Digits{}};  // by variant
  std::vector<F> c;                      // x^tau + 1
  const Digits& digits(int d) const { return tau[variant(dep, d)]; }
  F weight(int d) const { return c[variant(dep, d)]; }
};
struct Row {
  int node[2 * SIDE];         // five on the left, five on the right
  int quotient_pos = -1;      // digit i has its quotient at entry quotient_pos + i; -1 for a row of the cap
  int quotient_bits = 0;
};
// An array of a lane block: planes of 16 bits, one bit an entry
struct Array {
  int pos = 0, planes = 0;
  int bit(int entry, int plane) const { return pos + 16 * plane + entry; }
};

struct KeyWitness {
  std::vector<int> r, e, t1, h;  // 256 coefficients a polynomial
};

struct Stages;
struct Lane {
  Spec spec;
  std::shared_ptr<const Stages> stages;
  Array r, u[4], t1, e, h;       // h is not in the lane blocks: the prover copies it behind them
  int sums_pos = 0;              // the cap's partial sums and rest
  int bits = 0, stride = 0;      // committed bits of a lane block; with the copy of h
  int nodes = 0;                 // nodes in use; node number 'nodes' is all ones
  std::vector<Leaf> leaves;      // 64 n + 16 a + 4 b + k
  std::vector<Row> rows;
  int quotient_bits[5] = {};
  u8 group_dep[NODES / 8] = {};  // what the constants of eight nodes depend on

  // Builds rows and nodes and runs (N1)-(N3); gives the name of the test that fails, or ""
  std::string load(const Spec&);
  std::string check_quotients() const;  // (N1)
  std::string check_sums() const;       // (N2)
  static std::string check_order();     // (N3)

  // The planes of h and t1 as strings: bit p of polynomial j is plane rows p + j, and eight planes share the bytes
  int string_bit(int j, int x, int entry, int p) const {
    int plane = spec.rows * p + j;
    return 2048 * (plane / 8) + 128 * entry + 8 * x + plane % 8;
  }
  int packs() const { return 16 * ((spec.rows * t1.planes + 7) / 8); }  // 128-bit packs of one key's t1

  // One byte a bit, block d at stride (d + 1); block -1 is a guard whose first byte is 1
  typedef std::vector<u8> Bits;
  Bits fill(const KeyWitness w[KEYS]) const;
  void fill_quotients(Bits&) const;
  u8 read(const Bits& b, const Address& a, int d) const {
    if (a.kind == Address::ONE) return 1;
    const u8* p = &b[size_t(a.block(d) + 1) * stride + a.shift(d)];
    return a.kind == Address::XOR ? p[a.pos] ^ p[a.pos2] : p[a.pos];
  }
  int false_rows(const Bits&) const;  // lane rows whose two products differ
};

Spec one_message_spec(const u32* matrix);
Spec many_message_spec(const u32* matrix);
}  // namespace lane
