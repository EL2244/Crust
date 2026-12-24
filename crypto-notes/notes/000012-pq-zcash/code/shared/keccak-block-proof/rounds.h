// rounds.h: the prover's quadratic rounds and closings.
#pragma once
#include "slices.h"
#include "type.h"
namespace block {
struct Rounds {
  const Entry& e; Writer& tr;
  F coin(int d) { return tr.round(e.grind(d), 1)[0]; }
  /// k rounds from the values S of their polynomial on {0, 1, infinity}^k, where digit j to base 3 belongs to round j.
  /// With eq, the rounds are eq rounds at r. The challenges go to r.
  void grid(Vec S, int k, F* r, bool eq) {
    for (int j = 0; j < k; j++) {
      Vec w = eq ? eqt(r + j + 1, 1, k - j - 1) : Vec(1 << (k - j - 1), F(1)); F h[3];
      for (size_t x = 0; x < w.size(); x++) { size_t g = 0; for (int b = k - j - 1; b--;) g = 3 * g + ((x >> b) & 1); for (int i = 0; i < 3; i++) h[i] += w[x] * S[3 * g + i]; }
      F m[2] = {eq ? h[0] + h[1] + h[2] : h[0], h[2]}; tr.send(m, 2); r[j] = coin(2); collapse(S, r[j]);
    }
  }
  static void collapse(Vec& S, F y) { for (size_t g = 0; g < S.size() / 3; g++) { F* s = &S[3 * g]; S[g] = s[0] + y * (s[0] + s[1] + s[2] + y * s[2]); } S.resize(S.size() / 3); }
  /// Closes the claim <a, b> + c.
  Closing close(Vec a, Vec b, bool four) {
    size_t keep = four ? 4 : 1; Vec y; F pi = 1;
    for (size_t h = a.size() / 2; h >= keep; h /= 2) {
      F m[2] = {dot(&a[0], &b[h], h), dot(&a[h], &b[0], h)}; tr.send(m, 2); F c = coin(2); y.push_back(c); pi *= c;
      scale(&a[h], &a[h], c, h); scale(&b[0], &b[0], c, h); for (size_t i = 0; i < h; i++) a[i] += a[h + i], b[i] += b[h + i];
    }
    a.resize(keep); tr.send(a); return {y, a, tr.round(e.grind(1), keep), pi};
  }
};

/// The claim sum_i [eq(r, i)] (<a_i, b_i> + c_i) over nodes with increasing numbers. Missing nodes have a = 0, c = 0 and b = idle.
/// Rounds take the low bits first, two at a time, and the tables shrink in place.
struct Nodes {
  size_t len; std::vector<u64> id; F *a, *b; Vec c, idle; bool eq;
  Vec factor;   // if set, entry j of a node counts with factor[j / 4096]
  Nodes(size_t len, std::vector<u64> id, F* a, F* b, bool eq) : len(len), id(std::move(id)), a(a), b(b), c(this->id.size()), idle(len), eq(eq), zero(len) {}
  /// r holds the coins of all the bits that remain. A producer calls ready(n) whenever the nodes below n are in place.
  void begin(F* r, int bits) { coins = r; left = bits; start(); }
  void ready(size_t n) {
    for (size_t j; done < n; done = j) {
      for (j = done; j < id.size() && id[j] >> k == id[done] >> k;) j++;
      if (j > n) return;
      k == 2 ? sums<2>(done, j) : sums<1>(done, j);
    }
  }
  void run(Rounds& R) {
    while (left) {
      ready(id.size()); R.grid(S, k, coins, eq);
      Vec w = eqt(coins, 1, k); int k0 = k; std::vector<u64> old = id; Vec c0 = c;
      id.clear(); for (u64 x : old) if (id.empty() || id.back() != x >> k0) id.push_back(x >> k0);
      coins += k; left -= k; start();
      for (size_t i = 0, n = 0, j; i < old.size(); i = j) {
        const F *pa[4], *pb[4]; F s; for (int t = 0; t < 4; t++) pa[t] = zero.data(), pb[t] = idle.data();
        for (j = i; j < old.size() && old[j] >> k0 == old[i] >> k0; j++) { int t = old[j] & ((1 << k0) - 1); pa[t] = a + len * j; pb[t] = b + len * j; s += w[t] * c0[j]; }
        k0 == 2 ? fold<4>(pa, w, a + len * n), fold<4>(pb, w, b + len * n) : (fold<2>(pa, w, a + len * n), fold<2>(pb, w, b + len * n));
        c[n++] = s; if (left) ready(n);
      }
    }
  }
 private:
  Vec zero, S, weight; F* coins; int left, k; size_t done;
  void start() { k = std::min(left, 2); done = 0; S.assign(k == 2 ? 9 : 3, F()); if (eq && left) weight = eqt(coins + k, 1, left - k); }
  template <int n> void fold(const F* const* p, const Vec& w, F* out) {
    F4 k[n]; for (int t = 0; t < n; t++) k[t] = spread4(w[t]);
    for (size_t i = 0; i < len; i += 4) { Sum4 s; UNROLL for (int t = 0; t < n; t++) s.add(load4(p[t] + i), k[t]); store4(out + i, s.lanes()); }
  }
  static void three(const F* a0, const F* a1, const F* a2, const F* a3, const F* b0, const F* b1, const F* b2, const F* b3, size_t len, F* out) {
    Sum4 s0, s1, s2;   // on the pair (a0 + a2, a1 + a3), or (a0, a1) if a2 is null
    for (size_t i = 0; i < len; i += 4) {
      F4 x = load4(a0 + i), y = load4(a1 + i), u = load4(b0 + i), v = load4(b1 + i);
      if (a2) x = add4(x, load4(a2 + i)), y = add4(y, load4(a3 + i)), u = add4(u, load4(b2 + i)), v = add4(v, load4(b3 + i));
      s0.add(x, u); s1.add(y, v); s2.add(add4(x, y), add4(u, v));
    }
    out[0] = s0.total(); out[1] = s1.total(); out[2] = s2.total();
  }
  template <int K> void sums(size_t i, size_t j) {
    const F *pa[4], *pb[4]; F s[9]; for (int t = 0; t < 4; t++) pa[t] = zero.data(), pb[t] = idle.data();
    for (size_t n = i; n < j; n++) { int t = id[n] & ((1 << K) - 1); pa[t] = a + len * n; pb[t] = b + len * n; }
    const size_t step = 512;   // a piece that stays in the first cache
    for (size_t o = 0; o < len; o += step) {
      F t[9]; size_t m = std::min(step, len - o);
      three(pa[0] + o, pa[1] + o, 0, 0, pb[0] + o, pb[1] + o, 0, 0, m, t);
      if (K == 2) three(pa[2] + o, pa[3] + o, 0, 0, pb[2] + o, pb[3] + o, 0, 0, m, t + 3),
        three(pa[0] + o, pa[1] + o, pa[2] + o, pa[3] + o, pb[0] + o, pb[1] + o, pb[2] + o, pb[3] + o, m, t + 6);
      for (int g = 0; g < 9; g++) s[g] += factor.empty() ? t[g] : factor[o / 4096] * t[g];
    }
    for (size_t n = i; n < j; n++) { int t = id[n] & ((1 << K) - 1); s[(t & 1) + 3 * (t >> 1)] += c[n]; }
    for (size_t g = 0; g < S.size(); g++) S[g] += eq ? weight[id[i] >> K] * s[g] : s[g];
  }
};
}
