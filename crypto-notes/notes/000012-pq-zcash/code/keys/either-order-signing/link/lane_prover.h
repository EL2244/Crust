// The prover's side of the lane's 68 steps, and its weights on the committed bits
#pragma once
#include <functional>
#include "lane.h"

namespace lane {
constexpr int STEPS = 68, BLINDS = 22;
struct Step {
  bool values;  // sends values; otherwise a round of sumcheck
  int words;    // the degree of a round, or the number of values
  int degree;
};
// Level 0 is that of the lane rows, levels 1 to 3 descend the trees. Each has D rounds on d, top bit first, then rounds on its own index, then values.
constexpr int INDEX_BITS[4] = {5, 7, 9, 11}, BLIND_AT[4] = {30, 126, 500, 2008};
inline std::vector<Step> steps() {
  std::vector<Step> s;
  for (int l = 0; l < 4; l++) {
    for (int i = 0; i < D; i++) s.push_back({false, l ? 4 : 5, l ? 4 : 5});
    for (int i = 0; i < INDEX_BITS[l]; i++) s.push_back({false, l < 2 ? 5 : 4, l < 2 ? 5 : 4});
    s.push_back({true, l ? 4 : 10, l ? 7 : 10});
  }
  return s;
}

// Constants of a lane in the prover's order: c0, c1, c0 c1, c2, c3, c2 c3 for eight nodes, and where their bits lie
struct ProverTables {
  const Lane& lane;
  int groups;
  size_t first[NODES / 8];
  Table<F8> c;
  std::vector<int32_t> base, base2, by_j, by_x;  // (4 ab + k) NODES + n
  Table<F8> across;                              // for a leaf that reads across j or x: its constants, side by side in that index
  std::vector<int> first_across, slot_x, slot_j; // by leaf; by vector of a block, its number among those read across x or j, or -1
  int slots_x = 0, slots_j = 0;
  explicit ProverTables(const Lane&);
  const F8* at(int g, int d, int ab) const { return &c[first[g] + (size_t(variant(lane.group_dep[g], d)) * 16 + ab) * 6]; }
};

class Prover {
 public:
  explicit Prover(const ProverTables&);
  void load(const Lane::Bits&);  // builds the trees
  // xi has D + 5 coordinates, omega is the constant of the radix rounds, blind has BLINDS pads
  void start(const F* xi, F mu, F omega, const F* blind);
  F coordinate() const;     // xi_0 of the next round
  void message(F* out);     // coefficients 1 to degree of the round's polynomial, or the values
  void bind(F y);
  // After the last step, the lane's term is a constant plus weights on bits: those of lane block (key, d) are
  // eq(key_point(), key) / scale[d] times out[width d ..], d < 128, and those of h go to on_h(d, vector behind the committed bits, weights).
  F constant() const;
  F key_point() const { return pd[D - 1]; }
  void weights(const F* scale, F8* out, int width, const std::function<void(int, int, const F8&)>& on_h);

 private:
  const ProverTables& tb;
  const Lane& ln;
  int G, level = 0, round = 0, width = 0;
  Table<u8> mask;             // ((16 d + ab) 4 + k) 16 + group
  Table<F8> T[4][10];         // by level: row d, 'width' vectors
  std::vector<F8> column;     // weights of a row's entries
  Table<F8> kept, own[3], across_x, across_j, before;
  std::vector<int> kept_variant;
  std::vector<F> t[10], pt;   // tables and point once d is folded
  F pd[D], s0, omega, blind[BLINDS];
  int tables() const { return level ? 4 : 10; }
  void open_level();
  void close_rows();
  void first_round(F* out);
  template <int made, int folds> void quartic_round(F* out);
  template <int made, int folds> void entry(F8* f, int g, int d, int ab, int slots, const F8* y) const;
  void four_leaves(F8* x, int g, int d, int a) const;
  void keep_first_fold(int g, int d, int slot);
  void after_first_fold(F8* f, int g, int d, int ab, int slot) const;
};
}  // namespace lane
