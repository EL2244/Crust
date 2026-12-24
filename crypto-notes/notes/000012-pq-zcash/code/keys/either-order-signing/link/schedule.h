// Which step of the wallet proof's layers 3, 2 and 1 shares each of the lane's steps
#pragma once
#include "link_file.h"

namespace link_proof {
struct Shared {
  lane::Step lane;
  enum { ALONE, EQ, RADIX, FACTOR } wallet;  // EQ and RADIX are merged with the lane's round; FACTOR is appended
  int layer, index;                          // bit of the block's index, or number of the radix round
  int words() const { return lane.words + (wallet == FACTOR); }
  int degree() const { return std::max(lane.degree, wallet == FACTOR && layer == 3 ? 4 : 3 * (wallet == EQ || wallet == RADIX)); }
};
inline std::vector<Shared> schedule() {
  std::vector<Shared> s;
  int layer = 3, i = 0;
  for (auto& step : lane::steps()) {
    bool factor = i == HASH_BITS + 12;
    if (layer == 0 || (step.values && !factor)) { s.push_back({step, Shared::ALONE, layer, 0}); continue; }
    s.push_back({step, factor ? Shared::FACTOR : i < HASH_BITS ? Shared::EQ : Shared::RADIX, layer, i < HASH_BITS ? i : i - HASH_BITS});
    if (factor) layer--, i = 0;
    else i++;
  }
  if (layer) throw std::logic_error("the lane has too few steps");
  return s;
}
inline F radix_constant() { return wallet::point(3); }  // a_1 of the lane's radix rounds
}  // namespace link_proof
