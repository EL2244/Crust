// The odd half of a batch slot: what its program, its records and its tests share.
// A record is: listed item | the link's record, without its item in the one-message form | the rows' parts.
#pragma once
#include "../../../shared/wallet-proof/keccak.h"
#include "../../../shared/wallet-proof/program.h"

namespace slot {
using namespace wallet;
enum { ROWS = 2, RATE = 17, ITEM = 32, BYTES = 128, STEPS = 60 };

// Words of a row, in the order of the circuit file: those below w and from free to end are committed as they stand,
// w is hashed, t is the key, and c is the challenge.
struct Form {
  bool many;
  int words, w, t, c, free, end;
  u64 mu_tag;
  int chain() const { return (c - t) / MESSAGE_LANES; }            // calls for one key
  int digest_calls() const { return (8 + t - w) / RATE + 1; }          // for the hash of mu and w
  int read_words() const { return t + end - free; }                  // of a row's part of the record
  int ball_hints() const { return many ? 0 : BYTES + 4 + 2 * STEPS + 4; }
  int row_bytes() const { return 8 * read_words() + 16 * ball_hints(); }
  int lanes_at() const { return many ? 69696 : 57376; }                // in the lane section
};
inline constexpr Form ONE{false, 1656, 1200, 1328, 1648, 1656, 1656, 1 << 16};
inline constexpr Form MANY{true, 1824, 1112, 1304, 1656, 1660, 1817, 3 << 16};

// ---- The ball. Twenty products of bits a_i b_i are coefficients of one product in the field: PLACE has no three terms in
// arithmetic progression, so coefficient 2 PLACE[i] of (sum a_i x^PLACE[i]) (sum b_i x^PLACE[i]) is a_i b_i, and the degree is below 128.
inline constexpr int PLACE[20] = {0, 1, 4, 6, 10, 15, 17, 18, 23, 25, 37, 38, 41, 43, 47, 52, 54, 55, 60, 62};
constexpr bool progression_free() {
  for (int a : PLACE) for (int b : PLACE) for (int c : PLACE) if (a != b && a + b == 2 * c) return false;
  return true;
}
static_assert(progression_free() && 2 * PLACE[19] < 128);

// An affine form in bits: a set of named bits and a constant.
// The hint of byte t holds the product for the gates below, except that the places of ACCEPT and BORROW hold the counter D_t.
enum Gate { ACCEPT, BORROW, N23 = 7, N45, A0, A1, A01, CARRY, GATES = 20 };
struct ByteBits {  // a form in the bits of the stream's byte, of the hint before (p) and of this hint
  u64 byte = 0, before = 0, here = 0;  // before and here: by gate
  bool one = false;
  ByteBits operator+(const ByteBits& o) const { return {byte ^ o.byte, before ^ o.before, here ^ o.here, one != o.one}; }
};
inline ByteBits beta(int b) { return {1ull << b}; }
inline ByteBits p(int b) { return {0, 1ull << b}; }
inline ByteBits n(int b) { return {0, 0, 1ull << b}; }
inline ByteBits carry(int b) { return {0, 0, ((2ull << b) - 1) << CARRY & ((1ull << GATES) - 1)}; }  // C_b; C_{-1} = 0 is carry_in(0)
inline ByteBits carry_in(int b) { return b ? carry(b - 1) : ByteBits(); }
inline const ByteBits UNIT{0, 0, 0, true}, TAKEN = p(0) + n(0);
struct ByteGate { ByteBits a, b, added; };  // a b = (bit of the hint) + added
inline ByteGate byte_gate(int g) {
  if (g == ACCEPT) return {carry(7) + UNIT, p(6) + UNIT, p(0)};
  if (g < N23) return {n(g - 1), p(g - 1) + UNIT, p(g)};
  if (g == N23) return {n(2), n(3)};
  if (g == N45) return {n(4), n(5)};
  if (g == A0) return {TAKEN, p(0)};
  if (g == A1) return {TAKEN, p(1)};
  if (g == A01) return {n(A0), p(1)};
  int b = g - CARRY;
  return {beta(b) + carry_in(b), (b < 6 ? p(b) : ByteBits()) + carry_in(b)};
}
inline ByteBits quarter(int h) { return h == 0 ? UNIT + p(4) + p(5) + p(N45) : h == 1 ? p(4) + p(N45) : h == 2 ? p(5) + p(N45) : p(N45); }  // [p / 16 mod 4 = h]
// x^(unit k) is the sum of factors(s, unit) over the subsets s of the bits of k
inline F factors(int s, int unit) { F f(1); for (int i = 0; i < 3; i++) if (s >> i & 1) f *= F::bit(unit << i) + F(1); return f; }
inline constexpr u64 START = 59 | 1 << N45, END = 127;  // D_{-1} with its two products, by gate

// The hint of a step holds nine products of bits of j, then j, then x^(j mod 32).
enum { J_AT = 48, HOT_AT = 64, STEP_GATES = 9 };
// gate g multiplies two monomials in the bits of j, given as sets
inline constexpr int STEP_GATE[STEP_GATES][2] = {{1, 2}, {1, 4}, {2, 4}, {3, 4}, {8, 16}, {32, 64}, {32, 128}, {64, 128}, {96, 128}};
inline int monomial_bit(int set) {  // where the hint holds a monomial
  if (!(set & (set - 1))) return J_AT + __builtin_ctz(set);
  for (int g = 0;; g++) if ((STEP_GATE[g][0] | STEP_GATE[g][1]) == set) return 2 * PLACE[g];
}

// ---- The witness of the ball constraints. A fault makes one constraint false and solves the others.
struct Fault { enum { NONE, BYTE, POSITIONS, STEP, READ, RESULT } part = NONE; int index = 0, bit = 0; };
inline u64 gates_of(const F& h) { u64 g = 0; for (int i = 0; i < GATES; i++) g |= u64(h.test(2 * PLACE[i])) << i; return g; }
// stream: 17 words of SampleInBall's block. out: ball_hints() words. Returns the last counter.
inline int solve_ball(const u64* stream, F* out, Fault fault = {}) {
  auto hit = [&](int part, int index) { return fault.part == part && fault.index == index ? F::bit(fault.bit) : F(); };
  F *H = out, *J = H + BYTES, *M = J + 4, *T = M + STEPS, *C = T + STEPS;
  u64 before = START, S[8] = {};
  for (int h = 0; h < 4; h++) J[h] = hit(Fault::POSITIONS, h);
  for (int t = 0; t < BYTES; t++) {
    u64 byte = ((const u8*)stream)[8 + t], here = 0;
    auto value = [&](const ByteBits& f) { return u64(__builtin_parityll((f.byte & byte) | (f.before & before) << 8 | (f.here & here) << 32) ^ f.one); };
    F a, b, added, flip = hit(Fault::BYTE, t);
    for (int i = 0; i < GATES; i++) {  // carries first
      int g = (i + CARRY) % GATES;
      ByteGate k = byte_gate(g);
      here |= ((value(k.a) & value(k.b)) ^ value(k.added) ^ flip.test(2 * PLACE[g])) << g;
    }
    for (int g = 0; g < GATES; g++) {
      ByteGate k = byte_gate(g);
      if (value(k.a)) a += F::bit(PLACE[g]);
      if (value(k.b)) b += F::bit(PLACE[g]);
      if (value(k.added)) added += F::bit(2 * PLACE[g]);
    }
    H[t] = a * b + added + flip;
    auto shift = [&](int unit, u64 all, u64 low, u64 high, u64 both) { F s; for (int k = 0; k < 4; k++) if ((k & 2 ? k & 1 ? both : high : k & 1 ? low : all)) s += factors(k, unit); return s; };
    F y = F(byte) * shift(8, value(TAKEN), value(n(A0)), value(n(A1)), value(n(A01))) * shift(32, 1, value(p(2)), value(p(3)), value(p(N23)));
    for (int h = 0; h < 4; h++)
      if (value(quarter(h))) J[h] += y;
    before = here;
  }
  for (int e = 0; e < STEPS; e++) {
    F flip = hit(Fault::STEP, e), a, b, m = F(u64(((u8*)J)[59 - e]) << J_AT) + (fault.bit >= J_AT && fault.bit < HOT_AT ? flip : F());
    for (int g = 0; g < STEP_GATES; g++) {
      bool x = m.test(monomial_bit(STEP_GATE[g][0])), y = m.test(monomial_bit(STEP_GATE[g][1]));
      if ((x && y) != flip.test(2 * PLACE[g])) m += F::bit(2 * PLACE[g]);
      if (x) a += F::bit(PLACE[g]);
      if (y) b += F::bit(PLACE[g]);
    }
    auto power = [&](int from, int count, auto term) {  // sum over the monomials in these bits that the hint holds as 1
      F s = term(0);
      for (int k = 1; k < 1 << count; k++) if (m.test(monomial_bit(k << from))) s += term(k);
      return s;
    };
    F hot = power(0, 3, [&](int k) { return factors(k, 1); }) * power(3, 2, [&](int k) { return factors(k, 8); });
    M[e] = a * b + F(m.lo >> J_AT << J_AT, hot.lo) + (fault.bit >= J_AT && fault.bit < HOT_AT ? F() : flip);
    m = M[e];
    F up, down, x;
    for (int i = 0; i < 32; i++) if (m.test(HOT_AT + i)) up += F::bit(2 * i), down += F::bit(62 - 2 * i);
    auto bit = [&](int k) { return !k || m.test(monomial_bit(k << 5)); };
    for (int k = 0; k < 8; k++) if (bit(k & 3) && bit(k & 4)) x += F(S[k]);
    T[e] = down * x + hit(Fault::READ, e);
    u64 v = T[e].lo >> 62, w = (stream[0] >> e & 1 ? 2 : 1) ^ v;
    for (int k = 0; k < 8; k++) {  // S[k] is the sum of the chunks whose number is a subset of k
      bool in = false;
      for (int s = 0; s < 8; s++) if (!(s & k)) in ^= bit(s);
      if (in) S[k] ^= (F(w) * up).lo;
      if ((k & (196 + e) / 32) == (196 + e) / 32) S[k] ^= v << 2 * ((196 + e) % 32);
    }
  }
  auto chunk = [&](int h) { u64 c = 0; for (int k = 0; k < 8; k++) if ((k & h) == k) c ^= S[k]; return c; };
  for (int h = 0; h < 4; h++) C[h] = F(chunk(2 * h), chunk(2 * h + 1)) + hit(Fault::RESULT, h);
  return before & 127;
}
}  // namespace slot
