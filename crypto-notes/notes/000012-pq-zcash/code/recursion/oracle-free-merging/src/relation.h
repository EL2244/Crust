// relation.h: a relation on Keccak calls, as the row proof of step 2 reads it (Section D of cross-prover-batching.md, Assumption P).
// Call c lies at positions 64 (c mod 4) .. + 63 of the HR lanes (one for each round r) of group c div 4, and of output row c div 4. Components 0-24 of lane r hold
// the state before chi of round r, word x + 5y in component x + 5y. Components 25-29 are spare, and gate 25 says spare 0 * spare 1 = spare 2
// at every position of every lane. All else is glue.
#pragma once
#include "base.h"

enum { SPARE_A, SPARE_B, SPARE_PRODUCT, SPARE_X, SPARE_Y, SPARES };
constexpr int GLUE_BITS = 512;

// Bits lo .. lo + n - 1 of a source go to bits at .. at + n - 1 of an equation; if spread, bit lo goes to all n.
// Bit i of a source is bit i mod 64 of word i div 64: IN, OUT: lanes of the input or output of the call; SPARE: rounds of the call, in component part;
// PORT: words of port number call; PUBLIC: words that the statement gives; CONSTANT: the one word value.
struct Term {
  enum Kind : u8 { IN, OUT, SPARE, PORT, PUBLIC, CONSTANT } kind;
  u8 part = 0; bool spread = false;
  u16 call = 0, lo = 0, n = 0, at = 0;
  u64 value = 0;
};
typedef std::vector<Term> Glue;          // the sum of the terms is zero, on each of at most GLUE_BITS bits

struct Relation {
  int calls = 0, ports = 0, public_words = 0;
  std::vector<Glue> glue; std::vector<int> site;      // site: see circuit.h
};
struct Assignment {
  std::vector<State> in;                                   // by call
  std::vector<std::array<std::array<u64, SPARES>, HR>> spare;      // by call and round
};

// The value of a sum of terms. out: the outputs of the calls
struct Bits512 { u64 w[8] = {};
  bool bit(int i) const { return w[i >> 6] >> (i & 63) & 1; } void flip(int i, bool b) { w[i >> 6] ^= (u64)b << (i & 63); }
  bool zero() const { u64 s = 0; for (u64 x : w) s |= x; return !s; } };
inline Bits512 evaluate(const Glue& g, const Assignment& a, const State* out, const u8 (*ports)[64], const u64* pub) {
  Bits512 s;
  for (const Term& t : g) {
    auto word = [&](int i) -> u64 { switch (t.kind) {
      case Term::IN: return a.in[t.call].lane[i]; case Term::OUT: return out[t.call].lane[i]; case Term::SPARE: return a.spare[t.call][i][t.part];
      case Term::PORT: return ((const u64*)ports[t.call])[i]; case Term::PUBLIC: return pub[i]; default: return t.value; } };
    if (t.spread) { if (word(t.lo >> 6) >> (t.lo & 63) & 1) for (int i = 0; i < t.n; i++) s.flip(t.at + i, 1); continue; }
    for (int i = 0; i < t.n;) {      // up to a word at a time
      int from = t.lo + i, to = t.at + i, k = std::min({t.n - i, 64 - (from & 63), 64 - (to & 63)});
      s.w[to >> 6] ^= (word(from >> 6) >> (from & 63) & (k == 64 ? ~0ULL : (1ULL << k) - 1)) << (to & 63); i += k;
    }
  }
  return s;
}
// The number of the first broken equation, glue.size() for a broken product, or -1 if all hold
inline int first_broken(const Relation& r, const Assignment& a, const u8 (*ports)[64], const u64* pub) {
  std::vector<State> out(a.in); for (auto& s : out) kp(s.lane);
  for (size_t e = 0; e < r.glue.size(); e++) if (!evaluate(r.glue[e], a, out.data(), ports, pub).zero()) return e;
  for (auto& c : a.spare) for (auto& w : c) if ((w[SPARE_A] & w[SPARE_B]) != w[SPARE_PRODUCT]) return r.glue.size();
  return -1;
}
