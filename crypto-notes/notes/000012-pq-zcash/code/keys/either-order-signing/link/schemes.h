// The two signature schemes of ../../../shared/shifted-keys, at the tower design's network and chain
#pragma once
#include "../../../shared/shifted-keys/include/shifted_keys.h"
#include "lane.h"

namespace link_proof {
constexpr u64 NETWORK = 1, CHAIN[4] = {8907948279173692782ull, 12611823981365463931ull, 17578339714442516188ull, 4438065298588769690ull};
using Word = std::array<u64, 4>;

struct Scheme {
  bool many;
  const sk_params_t* one_params;
  const skm_params_t* many_params;
  u64 pid[4];
  explicit Scheme(bool many) : many(many), one_params(sk_params(1, NETWORK, (const u8*)CHAIN)), many_params(skm_params(NETWORK, (const u8*)CHAIN)) {
    many ? skm_pid(many_params, (u8*)pid) : sk_pid(one_params, (u8*)pid);
  }
  lane::Spec spec() const {
    std::vector<int32_t> a(66 * 256);
    std::vector<u32> m;
    many ? skm_matrix(many_params, 0, a.data()) : sk_matrix(one_params, 0, a.data());
    for (int i = 0; i < (many ? 66 : 56); i++)
      for (int n = 0; n < 256 && !(many && i % 11 == 10); n++) m.push_back((a[256 * i + n] + lane::Q) % lane::Q);
    return many ? lane::many_message_spec(m.data()) : lane::one_message_spec(m.data());
  }
  Word hash(u64 tag, const std::vector<Word>& w) const {
    Word out;
    sk_hash(one_params, tag, (const u8*)w.data(), w.size(), (u8*)out.data());
    return out;
  }
};
}  // namespace link_proof
