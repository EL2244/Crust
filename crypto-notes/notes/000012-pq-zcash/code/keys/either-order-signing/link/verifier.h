// The link's verifier: the wallet proof's, with the lane's steps between step 1 and layer 0
#pragma once
#include "lane_verifier.h"
#include "schedule.h"

namespace link_proof {
using namespace wallet;

template <class Channel>
struct Verifier : wallet::Verifier<Channel> {
  using Base = wallet::Verifier<Channel>;
  using T = typename Base::T;
  using V = typename Base::V;
  using Base::channel, Base::claim, Base::f, Base::first, Base::one, Base::pads, Base::points, Base::r;
  const Link& link;
  T kappa{F(1)};  // the product of the factors epsilon(y), which stays on the wallet proof's weights

  Verifier(const Link& l, Channel& c) : Base(l.circuit, c), link(l) {}

  // Move (P) at layer l, after its positions are folded: a is sent, and the challenges start at number c
  void factor(int l, const V& open_high, const V& open_low, const V& high, const V& low, const T& a, const Step<T>& y, int c) {
    T u = this->folded_weight(l, open_high, open_low), gamma = y.challenge(c), ua = u * a;
    this->high = high, this->low.clear();
    for (const T& z : {gamma, ua, u, gamma + ua + u, y.challenge(c + 1)}) this->low.push_back(tensor(low, V{z}));
    this->pull(l);
    claim.push_back(kappa * gamma * a);
    pads.push_back(kappa * (high[63] * this->low[0][63]));
    if (l < 3) return;
    this->public_weight = tensor(bit_tensor(table(3, [&](int i) { return V{one, y.challenge(c + 3 + i)}; }), 0, 3), V{y.challenge(c + 2)});
    V x = table(4, [&](int i) { return view(this->word_power[0], this->head[i]); });
    claim.push_back(kappa * inner(this->public_weight, V{one, x[0], x[1], x[2], x[3], T(embed_word(f.id))}));
    for (int k = 0; k < 3; k++)
      for (int s = 0; s < GLUE_SLOTS; s++) this->glue_weight.push_back(this->low[k][s] * high[GLUE_ROW]);
  }

  void shared_steps(lane::Verifier<T>& ln) {
    Vec<V> open(12), secret(12);  // by bit of the position
    for (const Shared& s : schedule()) {
      Step<T> y = this->step(16 * s.words(), f.grind(s.degree()));
      V m = table(s.lane.words, [&](int i) { return y.message(i); });
      T c = y.challenge(0);
      if (s.lane.values) ln.values(m, c, claim, pads);
      else {
        T xi = ln.coordinate(), c2 = frob(c, 1), c4 = frob(c, 2);
        V u{c + xi, c2 + xi, c2 * c + xi, c4 + xi};
        if (s.lane.words == 5) u.push_back(c4 * c + xi);
        claim.push_back(inner(u, m)), append(pads, u);
        if (s.wallet == Shared::EQ || s.wallet == Shared::RADIX) {
          T both = xi * (xi + one);
          if (!ln.radix()) channel.nonzero(both, "the lane's coordinate is 0 or 1");
          T i = inverse(both), at0 = (c + one) * (i * xi), at1 = c * (i * (xi + one));
          if (s.wallet == Shared::RADIX) open[11 - s.index] = {at0, at1}, secret[11 - s.index] = {c + one, c};
          else kappa = kappa * ((r[s.index] + one) * at0 + r[s.index] * at1), r[s.index] = c;
          if (s.wallet == Shared::EQ && s.index == HASH_BITS - 1) points.push_back(r);
        }
        ln.bind(c);
      }
      if (s.wallet == Shared::FACTOR)
        factor(s.layer, bit_tensor(open, 6, 12), bit_tensor(open, 0, 6), bit_tensor(secret, 6, 12), bit_tensor(secret, 0, 6), y.message(s.lane.words), y, 1);
    }
  }

  // keys: the planes of the two shifted keys, 128 bits an element
  void run(const V& keys) {
    const lane::Lane& L = link.lane;
    this->weigh();
    T mu2 = link.tie ? this->quotient.challenge(2) : T();
    lane::Verifier<T> ln(L, slice(first, 0, lane::D + 5), this->quotient.challenge(1), radix_constant());
    V on_pack = lane::Verifier<T>::eq(first, 0, 8), on_key = tensor(V{mu2}, V{first[8] + one, first[8]});
    claim.push_back(inner(on_key, V{inner(slice(on_pack, 0, L.packs()), keys), inner(slice(on_pack, 0, L.packs()), keys, L.packs())}));
    shared_steps(ln);

    this->eq_rounds();
    auto rounds = this->radix_rounds({4, 4, 4, 4, 4, 4}, 3);
    this->take(rounds);
    Step<T> y = this->step(16, f.grind(4));
    using Round = typename Base::Round;
    factor(0, Base::tensor3(rounds, 0, &Round::open), Base::tensor3(rounds, 3, &Round::open), Base::tensor3(rounds, 0, &Round::secret),
           Base::tensor3(rounds, 3, &Round::secret), y.message(0), y, 0);
    Round kind = this->radix_round(KINDS, 2);  // lane blocks, and the two parts of hash blocks
    this->take({kind});
    for (int k = 0; k < KINDS; k++) {
      int n = (link.first_row(k + 1) - link.first_row(k)) / 16;
      T upper = kind.secret[k] * r[7];
      this->runs.push_back({link.first_row(k) / 16, std::min(n, 8), upper + kind.secret[k]});
      if (n > 8) this->runs.push_back({link.first_row(k) / 16 + 8, n - 8, upper});
    }

    Vec<V> ratio = table(HASH_BITS, [&](int i) {  // eq(after, .) / eq(before, .) for layer 0's eq rounds
      const T &before = points[2][i], &after = points[3][i];
      T both = before * (before + one);
      channel.nonzero(both, "a coordinate of r is 0 or 1");
      T q = inverse(both);
      return V{(after + one) * (q * before), after * (q * (before + one))};
    });
    V low = bit_tensor(ratio, 0, 4), upper = tensor(V{kind.open[2]}, bit_tensor(ratio, 4, 8)), on_message;
    ratio[7] = tensor(V{kind.open[0]}, ratio[7]);
    Vec<V> on_lane(L.bits);
    ln.weights(ratio, [&](int block) { return upper[block / 16] * low[block % 16]; }, on_lane, on_message, claim);
    lane::tie_weights(L, on_pack, inner(on_key, ratio[7]), ratio, on_lane);
    on_lane.resize(64 * ROW_WORDS);
    for (int i = 0; i < 512; i++) on_lane[lane::HASH_MESSAGE - 64 * ROW_WORDS + i].push_back(on_message[i]);
    this->own_bits = [&](const V& s, const V& fold) {
      T second = inner(this->weigh_symbols(s, ROW_WORDS, 8 * f.call_cells() - 4 * ROW_WORDS), fold) + this->glue(this->fold_words(s, fold, ROW_WORDS));
      V terms{kappa * (kind.open[1] * inner(this->weigh_symbols(s, 0, 4 * ROW_WORDS), fold) + kind.open[2] * second)};
      for (size_t i = 0; i < fold.size(); i++) {
        V w;
        for (size_t j = 0, p; j < 16; j++)
          if (p = 64 * (2 * (i / 8) + j / 8) + 8 * (i % 8) + j % 8, p < on_lane.size() && !on_lane[p].empty()) w.push_back(sum(on_lane[p]) * s[j]);
        if (!w.empty()) terms.push_back(sum(w) * fold[i]);
      }
      return sum(terms);
    };
    this->ring_switch();
    this->shorten();
    this->open();
    channel.finish();
  }
};

// The record that the channel reads: item, digests of the keys, proof
inline Vec<u8> record_of(const Link& l, const u8* item, const u8* keys, const u8* proof) {
  Vec<u8> rec(l.table.record_bytes());
  memcpy(rec.data(), item, 32);
  for (int n = 0; n < lane::KEYS; n++) memcpy(&rec[32 + 32 * n], key_digest(l, n, keys + n * l.key_bytes()).data(), 32);
  memcpy(&rec[96], proof, l.proof_bytes());
  return rec;
}
// The checks that a proof of proof_bytes() fails, for this item and these planes of the two keys; empty if it is accepted
inline Vec<std::string> verify(const Link& l, const u8* item, const u8* keys, const u8* proof) {
  Vec<u8> rec = record_of(l, item, keys, proof);
  ValueChannel channel(l.circuit, rec.data());
  Vec<F> packs(lane::KEYS * l.lane.packs());
  memcpy(packs.data(), keys, 16 * packs.size());
  Verifier<ValueChannel>(l, channel).run(packs);
  return channel.failed;
}
}  // namespace link_proof
