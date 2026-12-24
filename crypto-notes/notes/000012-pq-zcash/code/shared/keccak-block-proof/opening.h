// opening.h: where the front (steps 1 to 6) meets the commitment and its opening (steps 0, 7 and 8).
#pragma once
#include <memory>
#include <string>
#include "calls.h"
namespace block {
using namespace seal;

/// The committed bits: units of 2^ubits bits, 64-byte aligned. A unit holds 2^a slots and 2^b places, and bit z of place p of slot s
/// has the address z + 64 (p + 2^b s), so ubits = 6 + b + a. The opening fixes which address bits select the cell, the row and the coefficient.
struct Table { const u8* bits; int ubits; size_t units; };

/// What step 6 leaves: v is the sum of the bits under the weights sum_t unit_t[u] eq(point_t, address).
/// The points agree on the address bits below 6 + b, and b >= 6.
struct Claim {
  struct Term { Vec unit, point; };
  F v; std::vector<Term> terms;
  /// The prover's only: entry x < 2^12 is the sum over the bits whose address is x mod 2^12, without the factors of eq for these 12 bits.
  Vec low;
};

enum Kind { UNIQUE, CUBE_ROOT, LISTS, MULTIPLIERS, ONE_ROW };
/// An entry of a level list.
struct Entry {
  Kind kind; int lambda;       // the protocol, and -log2 of the error of a round
  int a, b; size_t units;      // the shape of a unit, and the most units that the entry holds
  int list;                    // the factor on the errors of steps 1 to 6: the list size at level 0, or 1
  std::vector<std::vector<u32>> levels;   // as each protocol reads them
  /// Grinding bits of a round of degree d in steps 1 to 7.
  int grind(int d) const { return kind == LISTS || kind == CUBE_ROOT ? std::max(4, lambda - 128 + lg(u64(d) * list)) : std::max(4, lambda - 128) + lg(d); }
  bool fourTermClosing() const { return kind == ONE_ROW; }
  bool codedNonces() const { return kind == ONE_ROW; }
};

struct OpeningProver { virtual ~OpeningProver() {} virtual void commit(Writer&, const Table&) = 0; virtual void open(Writer&, const Claim&) = 0; };
struct OpeningVerifier { virtual ~OpeningVerifier() {} virtual void commit(Reader&) = 0; virtual void open(Reader&, const Claim&) = 0; };
/// units is the number of units in use, at most the entry's; the table is 0 past them.
std::unique_ptr<OpeningProver> listsProver(const Entry&), oneRowProver(const Entry&);
std::unique_ptr<OpeningVerifier> listsVerifier(const Entry&, size_t units), oneRowVerifier(const Entry&, size_t units);
}
