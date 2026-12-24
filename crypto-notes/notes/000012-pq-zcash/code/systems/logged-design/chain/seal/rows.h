// rows.h: pieces of programs that check hashed strings (Ref.lean, LoadTests.lean), and the strings' calls.
// The first factor of every product is its pivot.
#pragma once
#include "seal.h"
#ifndef FORGE   // hooks by which test_rows.cpp alters a call, or a value that a wire leaves out
#define FORGE(...)
#endif
namespace seal {
using LaneList = std::vector<u32>;
inline LaneList operator+(LaneList a, const LaneList& b) { a.insert(a.end(), b.begin(), b.end()); return a; }
/// Lane l of the data absorbed by call b of a string that starts at call s, and lane j of that string.
inline LaneList absorbed(u32 s, u32 b, u32 l) { LaneList r{inLane(s + b, l)}; if (b) r.push_back(outLane(s + b - 1, l)); return r; }
inline LaneList laneOf(u32 s, u32 j) { return absorbed(s, j / 17, j % 17); }
/// The last lane of a framed string with tag t and number i.
inline u64 frameLane(u64 t, u64 i) { return (i + (t << 51)) | 0x9FULL << 56; }
constexpr u64 ROOTS = 5ULL << 40, MESSAGE = 6ULL << 40, SHARED = 7ULL << 40;   // subtags of tag 31

struct Rows {
  Program& P;
  u32 identity = 0, tower, symbol[4];
  explicit Rows(Program& P) : P(P) {
    tower = P.map(ZE.data());
    for (int j = 0; j < 4; j++) symbol[j] = map([&](int i) { return i / 16 == j ? ZE[i % 16] : F(); });
  }
  template <class Fn> u32 map(Fn f) { F im[128]; for (int i = 0; i < 128; i++) im[i] = f(i); return P.map(im); }
  template <class Fn> u32 mask(Fn keep) { bool all = true; for (int i = 0; i < 128; i++) all &= keep(i); return all ? identity : map([&](int i) { return keep(i) ? F::x(i) : F(); }); }
  /// Views and words are made once. Call fresh() where the second part of a program starts.
  u32 view(u32 m, const LaneList& lo, const LaneList& hi) {
    std::array<u32, 5> k{m, NOL, NOL, NOL, NOL}; for (size_t i = 0; i < lo.size(); i++) k[1 + i] = lo[i]; for (size_t i = 0; i < hi.size(); i++) k[3 + i] = hi[i];
    auto r = views.emplace(k, 0); if (r.second) r.first->second = P.view(m, lo, hi); return r.first->second;
  }
  u32 word(u32 k, Kind t = WORD) { auto r = words.emplace(std::make_pair(k, t), 0); if (r.second) r.first->second = P.word(t, k); return r.first->second; }
  void fresh() { words.clear(); }
  /// Word i (16 bytes) of a string, word i of a call's output, and symbol j after the first 32 bytes of a string.
  u32 data(u32 m, u32 s, u32 i) { return view(m, laneOf(s, 2 * i), laneOf(s, 2 * i + 1)); }
  u32 out(u32 m, u32 c, u32 i) { return view(m, {outLane(c, 2 * i)}, {outLane(c, 2 * i + 1)}); }
  u32 sym(u32 s, u32 j) { return view(symbol[j % 4], laneOf(s, 4 + j / 4), {}); }
  void equal(std::vector<u32> xs, F c = 0) { P.row(xs.size() == 1 && c.zero() ? xs[0] : P.sum(c, xs)); }

  /// The output of call c is the half of the next call's input that word k names.
  void step(u32 c, u32 k) {
    for (u32 i = 0; i < 8; i += 2) {
      u32 a = view(identity, {outLane(c, i), inLane(c + 1, i)}, {outLane(c, i + 1), inLane(c + 1, i + 1)});
      u32 d = view(identity, {inLane(c + 1, i), inLane(c + 1, 8 + i)}, {inLane(c + 1, i + 1), inLane(c + 1, 9 + i)});
      P.row(P.sum(0, {a}, {}, {{word(k), d}}));
    }
  }
  /// The output of call c is the root that the n words from k on name, among roots q, q + 1, .. in the string at s.
  void root(u32 c, u32 s, u32 q, u32 k, u32 n) {
    for (u32 i = 0; i < 4; i++) {
      std::vector<std::pair<u32, u32>> ps; for (u32 j = 0; j < n; j++) ps.push_back({data(identity, s, 7 + 4 * (q + j) + i), word(k + j)});
      P.row(P.sum(0, {out(identity, c, i)}, {}, ps));
    }
  }
  /// The first 60 bytes of the output of call c are the words from k on.
  void digest(u32 c, u32 k) { for (int i = 0; i < 4; i++) equal({out(mask([&](int b) { return b < 480 - 128 * i; }), c, i), word(k + i)}); }
  /// Fixed rows: the capacities of a string of n + 1 calls; a framed string of k lanes; a digest inside a string; copied lanes.
  void capacities(u32 s, u32 n) { for (u32 b = 0; b <= n; b++) for (u32 l = 17; l < 25; l++) P.link(absorbed(s, b, l), 0); }
  void framed(u32 s, u32 k, u64 t, u64 i) {
    capacities(s, k / 17); P.link(absorbed(s, k / 17, 16), frameLane(t, i));
    for (u32 l = k % 17; l < 16; l++) P.link(absorbed(s, k / 17, l), 0);
  }
  void chained(u32 s, u32 j, u32 c) { for (u32 l = 0; l < 8; l++) P.link(laneOf(s, j + l) + LaneList{outLane(c, l)}, 0); }
  void copied(u32 s, u32 t, u32 j, u32 n) { for (u32 l = 0; l < n; l++) P.link({inLane(s, l), inLane(t, j + l)}, 0); }
 private:
  std::map<std::array<u32, 5>, u32> views; std::map<std::pair<u32, u32>, u32> words;
};

/// Writes the calls of H on the framed string (t, i, a | b) from In on, and gives the 64 bytes of output.
using Hash = std::array<u8, 64>;
inline Hash hashCalls(State* In, u64 t, u64 i, const u8* a, size_t na, const u8* b = nullptr, size_t nb = 0) {
  size_t n = na + nb, blocks = (n + 8 + 135) / 136; State s{};
  for (size_t k = 0; k < blocks; k++) {
    u8 x[136] = {}; size_t lo = 136 * k, hi = std::min(n, lo + 136);
    if (lo < na) memcpy(x, a + lo, std::min(hi, na) - lo);
    if (hi > na) { size_t f = std::max(lo, na); memcpy(x + f - lo, b + f - na, hi - f); }
    for (int l = 0; l < 17; l++) { u64 w; memcpy(&w, x + 8 * l, 8); s[l] ^= w; }
    if (k + 1 == blocks) s[16] ^= frameLane(t, i);
    FORGE(forge::call(In + k, s)); In[k] = s; s = perm(s);
  }
  Hash h; memcpy(h.data(), s.data(), 64); return h;
}
/// Climbs depth levels from the hash y at place p; the calls start at In.
inline Hash climbCalls(State* In, Hash y, u32 p, const u8* siblings, int depth) {
  for (int l = 0; l < depth; l++) y = p >> l & 1 ? hashCalls(In + l, 29, l + 1, siblings + 64 * l, 64, y.data(), 64) : hashCalls(In + l, 29, l + 1, y.data(), 64, siblings + 64 * l, 64);
  return y;
}
/// Lagrange weights at r on wt(0), .., wt(n - 1), given the inverses of the denominators.
inline Vec lagrangeDen(u32 n) { Vec d(n, F(1)); for (u32 i = 0; i < n; i++) for (u32 j = 0; j < n; j++) if (i != j) d[i] *= wt(i ^ j); return inverses(d); }
inline Vec lagrange(const Vec& den, F r) {
  size_t n = den.size(); Vec o(n); F a = 1;
  for (size_t i = 0; i < n; i++) o[i] = a * den[i], a *= r + wt(i);
  a = 1; for (size_t i = n; i--;) o[i] *= a, a *= r + wt(i);
  return o;
}
}
