// The verifier's side of the lane, on values or on terms (see ../../../shared/wallet-proof/verifier.h)
#pragma once
#include <map>
#include "../../../shared/wallet-proof/verifier.h"
#include "lane_prover.h"

namespace lane {
template <class T>
struct Verifier {
  using V = std::vector<T>;
  const Lane& ln;
  const T one{F(1)};
  F omega;
  V pd, pt, node_weight;
  T s0;
  int level = 0, round = 0;

  Verifier(const Lane& l, const V& xi, const T& mu, F omega) : ln(l), omega(omega), pd(wallet::slice(xi, 0, D)), pt(wallet::slice(xi, D, 5)), s0(mu) {}
  static V eq(const V& r, int from, int to) { return wallet::bit_tensor(wallet::eq_pairs(r), from, to); }
  bool radix() const { return level == 1 && round >= D; }  // the coordinate is the constant omega
  T& coordinate() { return round < D ? pd[D - 1 - round] : pt[pt.size() - 1 - (round - D)]; }
  void bind(const T& y) { coordinate() = y, round++; }

  // The step that sends the values m. Gives the terms that the value gains, and the weights of the blinding pads.
  void values(const V& m, const T& y, V& claim, V& pads) {
    using namespace wallet;
    int n = pt.size(), at = BLIND_AT[level];
    auto pairs = eq_pairs(pt);
    T upper = one;  // eq(pt, at) and eq(pt, at + 1) share all factors but the first
    for (int b = 1; b < n; b++) upper = b == 1 ? pairs[b][at >> b & 1] : upper * pairs[b][at >> b & 1];
    T second = upper * pt[0], first = upper + second;
    if (level == 0) {
      V z = bit_tensor(pairs, 0, 5), p{y};
      for (int a = 1; a < 10; a++) p.push_back(a % 2 ? frob(p[a / 2], 1) : p[a - 1] * y);
      claim.push_back(s0 * ((m[0] * m[1]) * (m[2] * m[3]) * m[4] + (m[5] * m[6]) * (m[7] * m[8]) * m[9]));
      claim.push_back(inner(p, m));
      for (int a = 0; a < 10; a++) pads.push_back(p[a] * (a % 5 == 4 ? second : first));
      Vec<V> c(NODES);
      for (int a = 0; a < 10; a++) {
        std::map<int, V> rows;
        for (size_t r = 0; r < ln.rows.size(); r++) rows[ln.rows[r].node[a]].push_back(z[r]);
        for (auto& [node, w] : rows) c[node].push_back(p[a] * sum(w));
      }
      node_weight = table(ln.nodes + 1, [&](int i) { return sum(c[i]); });
      pt.assign(7, T(omega));
    } else {
      if (level == 1) {
        F a = inv(omega + F(1)), b = inv(omega);
        s0 = inner(node_weight, bit_tensor(table(7, [&](int i) { return V{scale(a, pt[i] + one), scale(b, pt[i])}; }), 0, 7));
      }
      T y2 = frob(y, 1), y4 = frob(y, 2), high = y * y4;
      V e = tensor(V{y + high, high}, V{y2 + one, y2});
      claim.push_back(s0 * ((m[0] * m[1]) * (m[2] * m[3])));
      claim.push_back(inner(e, m));
      claim.push_back(y * upper);
      for (int k = 0; k < 4; k++) pads.push_back(e[k] * (k == 3 ? second : first));
      pt.insert(pt.begin(), {y2, y4}), s0 = y;
    }
    level++, round = 0;
  }

  // After the last step. ratio[b] is the pair of factors for bit b of a lane block's index, and hash(I) the factor of hash block I.
  // Gives the weights on the bits of the folded lane block and on the message bits of the folded hash block, and the constant term.
  void weights(const wallet::Vec<V>& ratio, const std::function<T(int)>& hash, wallet::Vec<V>& on_lane, V& on_message, V& claim) {
    using namespace wallet;
    V ex = eq(pd, 0, 4), ej = eq(pd, 4, 7), ek = eq(pd, 7, 8), tx = bit_tensor(ratio, 0, 4), tj = bit_tensor(ratio, 4, 7);
    V low = eq(pt, 0, 6), upper = tensor(V{s0}, eq(pt, 6, 13));
    T key = inner(ek, ratio[7]);
    V wx = table(16, [&](int x) { return ex[x] * tx[x]; }), wj = table(8, [&](int j) { return ej[j] * tj[j]; });
    T key_j = key * sum(wj), key_x = key * sum(wx);
    // factors that do not depend on the leaf's constants: 0 none, 1 own block, 2 + x0 across x, 18 + j0 across j, 26 + j0 the same for fixed constants
    V factor{one, key_j * sum(wx)};
    for (int x = 0; x < 16; x++) factor.push_back(key_j * tx[x]);
    for (int j = 0; j < 8; j++) factor.push_back(key * tj[j]);
    for (int j = 0; j < 8; j++) factor.push_back(key_x * tj[j]);
    std::map<std::pair<int, int>, T> scaled;
    auto weight = [&](int i, int kind) {
      auto it = scaled.find({i / LEAVES, kind});
      if (it == scaled.end()) it = scaled.emplace(std::pair{i / LEAVES, kind}, kind ? upper[i / LEAVES] * factor[kind] : upper[i / LEAVES]).first;
      return it->second * low[i % LEAVES];
    };
    auto combine = [&](const F* c, const V& w) {
      V t;
      for (size_t v = 0; v < w.size(); v++) if (!c[v].zero()) t.push_back(scale(c[v], w[v]));
      return sum(t);
    };
    V by_x = table(16, [&](int x) { return wx[x] * key_j; }), by_j = table(8, [&](int j) { return wj[j] * key_x; }), both, before;
    if (ln.spec.cap) {
      both = tensor(ej, ex);
      V t = tensor(tensor(V{key}, tj), tx);
      before = table(128, [&](int d) { return d ? both[d] * t[d - 1] : T(); });
    }
    Vec<V> across(ln.bits), message(512);
    std::vector<int> moved(ln.bits);
    std::map<std::pair<int, int>, T> hashed;
    claim.push_back(s0);
    for (int i = 0; i < LEAVES * ln.nodes; i++) {
      const Leaf& l = ln.leaves[i];
      const Address& a = l.at;
      if (a.kind == Address::ONE) {
        if (l.dep) claim.push_back(weight(i, 0) * combine(l.c.data(), both));
      } else if (a.kind == Address::PREVIOUS) {
        on_lane[a.pos].push_back(weight(i, 0) * combine(l.c.data(), before));
      } else if (a.x0 >= 0) {
        T y = weight(i, 2 + a.x0);
        for (int x = 0; x < 16; x++) across[a.pos + x].push_back(scale(l.weight(x), y)), moved[a.pos + x] = x;
      } else if (a.j0 >= 0) {
        T y = weight(i, (l.dep ? 18 : 26) + a.j0);
        for (int j = 0; j < 8; j++) across[a.pos + j].push_back(l.dep ? y * combine(&l.c[16 * j], wx) : scale(l.c[0], y)), moved[a.pos + j] = 16 + j;
      } else if (a.pos >= ln.h.pos) {
        T y = weight(i, 0);
        for (int j = 0; j < ln.spec.rows; j++) {
          int at = ln.string_bit(j, 0, (a.pos - ln.h.pos) % 16, (a.pos - ln.h.pos) / 16), b = at / 512;
          auto it = hashed.find({b, j});
          if (it == hashed.end()) {
            if (!hashed.count({b, -1})) hashed.emplace(std::pair{b, -1}, inner(ek, V{hash(ln.spec.hash_blocks[0][b]), hash(ln.spec.hash_blocks[1][b])}));
            it = hashed.emplace(std::pair{b, j}, hashed.at({b, -1}) * ej[j]).first;
          }
          message[at % 512].push_back(scale(l.weight(16 * j), y * it->second));
        }
      } else {
        T z = l.dep == ON_NOTHING ? scale(l.c[0], weight(i, 1)) : weight(i, 0) * combine(l.c.data(), l.dep == ON_X ? by_x : by_j);
        on_lane[a.pos].push_back(z);
        if (a.kind == Address::XOR) on_lane[a.pos2].push_back(z);
      }
    }
    for (int p = 0; p < ln.bits; p++)
      if (!across[p].empty()) on_lane[p].push_back(sum(across[p]) * (moved[p] < 16 ? ex[moved[p]] : ej[moved[p] - 16]));
    V first = table(512, [&](int p) { return sum(message[p]); });
    on_message = table(512, [&](int p) { return first[p & ~120] * ex[p >> 3 & 15]; });
  }
};

// The constraints that the committed bits of t1 are the public ones, 128 to a pack, under mu eq(xi; pack, key): their weights on the folded lane block
template <class T>
void tie_weights(const Lane& ln, const std::vector<T>& on_pack, const T& key, const wallet::Vec<std::vector<T>>& ratio, wallet::Vec<std::vector<T>>& on_lane) {
  using namespace wallet;
  auto tx = bit_tensor(ratio, 0, 4), tj = bit_tensor(ratio, 4, 7);
  T common = key * sum(table(16, [&](int x) { return scale(F::bit(8 * x), tx[x]); }));
  for (int p = 0; p < ln.t1.planes; p++) {
    std::map<int, std::vector<T>> by_byte;
    for (int j = 0; j < ln.spec.rows; j++) { int at = ln.string_bit(j, 0, 0, p); by_byte[at / 128].push_back(scale(F::bit(at % 8), tj[j])); }
    for (auto& [pack, t] : by_byte) {
      T z = common * sum(t);
      for (int en = 0; en < 16; en++) on_lane[ln.t1.bit(en, p)].push_back(on_pack[pack + en] * z);
    }
  }
}
}  // namespace lane
