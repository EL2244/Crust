// The two sumcheck rounds of Lemma 13, on the nodes H1 = {0, ..., h1 - 1} and H2 = {0, ..., h2 - 1}.
#pragma once
#include "relation.h"

namespace fold {

// The Lagrange basis of n nodes at the points 0, ..., points - 1, eight points to a vector.
inline Lanes<V> basis_table(int n, int points) {
  int blocks = (points + 7) / 8;
  Lanes<V> t(blocks * n);
  auto den = lagrange_denominators(n);
  for (int x = 0; x < 8 * blocks; x++) {
    auto l = lagrange(den, K(x));
    for (int a = 0; a < n; a++) t[x / 8 * n + a][x % 8] = montgomery(l[a].c[0]);
  }
  return t;
}
inline void store(const KVSum &s, int block, std::vector<K> &out) {
  KV v = s.get();
  for (int l = 0; l < 8 && 8 * block + l < (int)out.size(); l++)
    for (int c = 0; c < 4; c++) out[8 * block + l].c[c] = lane(v.c[c], l) % P;
}

// The first round: the sum of all terms over H2 and the lanes, at each point of X1.
inline std::vector<K> first_round(const std::vector<Strip> &strips, const Witness &w, const Lanes<V> &basis, int points) {
  int h1 = w.h1, blocks = (points + 7) / 8;
  V coef[FUNCTIONS][DEGREE + 1];
  for (int f = 0; f < FUNCTIONS; f++)
    for (int d = 0; d <= DEGREE; d++) coef[f][d] = splat(montgomery(functions[f].coef[d]));
  const V minus7 = splat(neg(montgomery(7)));
  Lanes<KVSum> total(blocks);
  std::vector<u64> twice(D * h1);
  std::vector<K> slot_weight;
  for (size_t s = 0; s < strips.size(); s++) {
    bool used[FUNCTIONS] = {false};
    slot_weight.clear();
    for (const Term &t : strips[s]) {
      used[t.function] = true;
      for (int a = 0; t.slot < 0 && a < h1; a++) slot_weight.push_back(montgomery(t.slot_weight[a]));
    }
    for (int a = 0; a < h1; a++)
      for (int t = 0; t < D; t++) twice[t * h1 + a] = 2 * w.slot(s, a)[t];
    for (int b = 0; b < blocks; b++) {
      const V *l = &basis[b * h1];
      V value[FUNCTIONS][D];
      for (int t = 0; t < D; t++) {
        V u[DEGREE + 1], even = minus7, odd = _mm512_setzero_si512();
        for (int a = 0; a + 1 < h1; a += 2)
          even = lo(even, l[a], splat(twice[t * h1 + a])), odd = lo(odd, l[a + 1], splat(twice[t * h1 + a + 1]));
        if (h1 & 1) even = lo(even, l[h1 - 1], splat(twice[t * h1 + h1 - 1]));
        u[1] = vadd(even, odd), u[2] = pmul(u[1], u[1]), u[3] = pmul(u[2], u[1]), u[4] = pmul(u[2], u[2]);
        u[5] = pmul(u[4], u[1]), u[6] = pmul(u[3], u[3]), u[7] = pmul(u[4], u[3]), u[8] = pmul(u[4], u[4]);
#pragma GCC unroll 8
        for (int f = 0; f < FUNCTIONS; f++) {
          if (!used[f]) continue;
          // All functions but SELECT are a constant plus an even or an odd polynomial.
          VSum sum;
          if (f == VALUE) sum.add(u[1], coef[f][1]);
          if (f == RANGE) sum.add(u[8], coef[f][8]);
          if (f == RANGE || f == XOR01 || f == SELECT)
            for (int d = 2; d < DEGREE; d += 2) sum.add(u[d], coef[f][d]);
          if (f != RANGE && f != XOR01 && f != VALUE)
            for (int d = 1; d < DEGREE; d += 2) sum.add(u[d], coef[f][d]);
          value[f][t] = vadd(sum.get(), coef[f][0]);
        }
      }
      const K *sw = slot_weight.data();
      for (const Term &t : strips[s]) {
        const V *v = &value[t.function][t.first];
        KV weight;
        if (t.slot < 0) {
          KVSum sum;
          for (int a = 0; a < h1; a++) sum.add(*sw++, l[a]);
          weight = sum.get();
        }
        if (t.narrow) {
          VSum s0, s1;
          for (int i = 0; i + 1 < t.count; i += 2) s0.add(v[i], splat(t.narrow[i])), s1.add(v[i + 1], splat(t.narrow[i + 1]));
          if (t.count & 1) s0.add(v[t.count - 1], splat(t.narrow[t.count - 1]));
          total[b].add(weight, vadd(s0.get(), s1.get()));
        } else {
          KVSum sum;
          for (int i = 0; i < t.count; i++) sum.add(t.wide[i], v[i]);
          if (t.slot < 0) total[b].add(weight, sum.get());
          else total[b].add(sum.get(), l[t.slot]);
        }
      }
    }
    if (s % 8 == 7)  // keeps the sums within their capacity
      for (KVSum &t : total)
        for (VSum &c : t.s) c.h = vadd(c.h, _mm512_srli_epi64(c.l, 52)), c.l = _mm512_and_si512(c.l, splat((1ULL << 52) - 1));
  }
  std::vector<K> out(points);
  for (int b = 0; b < blocks; b++) store(total[b], b, out);
  return out;
}

// The weight of each function at each lane of a strip, once X1 is fixed: factor[a] multiplies slot a.
using LaneSums = std::array<std::array<KSum, D>, FUNCTIONS>;
inline void fix_first_variable(const Strip &strip, const std::vector<K> &factor, LaneSums &out) {
  for (const Term &t : strip) {
    K weight;
    if (t.slot >= 0) weight = factor[t.slot];
    else {
      KSum s;
      for (size_t a = 0; a < factor.size(); a++) s.add(t.slot_weight[a], factor[a]);
      weight = s.get();
    }
    KSum *o = &out[t.function][t.first];
    if (t.narrow)
      for (int i = 0; i < t.count; i++) o[i].add(weight, t.narrow[i]);
    else
      for (int i = 0; i < t.count; i++) o[i].add(weight, t.wide[i]);
  }
}

// The same weights by power of u. Where the committed entry is 7 - w, its u has the opposite sign.
using LanePowers = std::array<std::array<K, DEGREE + 1>, D>;
inline void by_power(const LaneSums &in, u64 flips, LanePowers &out) {
  for (int t = 0; t < D; t++) {
    KSum s[DEGREE + 1];
    for (int f = 0; f < FUNCTIONS; f++) {
      K x = in[f][t].get();
      if (x == K()) continue;
      for (int d = 0; d <= DEGREE; d++)
        if (u64 c = functions[f].coef[d]) s[d].add(x, c);
    }
    for (int d = 0; d <= DEGREE; d++) out[t][d] = d & flips >> t & 1 ? K() - s[d].get() : s[d].get();
  }
}

// The second round. For column i and node b, weight[i * h2 + b] holds the weights and u[(i * h2 + b) * 64 + t]
// the value of u at lane t. The lane's mask is twice mu, and multiplies the vanishing polynomial of H2.
inline std::vector<K> second_round(int k, int h2, const std::vector<LanePowers> &weight, const std::vector<K> &u,
                                   const std::vector<K> &mask, const Lanes<V> &basis, int points) {
  int blocks = (points + 7) / 8;
  Lanes<KVSum> total(blocks);
  Lanes<V> zero(blocks);
  for (int x = 0; x < 8 * blocks; x++) zero[x / 8][x % 8] = montgomery(vanishing(h2, K(x)).c[0]);
  std::vector<K> value(h2), constant(h2);
  for (int i = 0; i < k; i++)
    for (int t = 0; t < D; t++) {
      for (int b = 0; b < h2; b++) value[b] = montgomery(u[(i * h2 + b) * D + t]), constant[b] += weight[i * h2 + b][t][0];
      K m = montgomery(mask[i * D + t]);
      for (int block = 0; block < blocks; block++) {
        const V *l = &basis[block * h2];
        KVSum sum;
        for (int b = 0; b < h2; b++) sum.add(value[b], l[b]);
        sum.add(m, zero[block]);
        KV x = sum.get(), horner;
        for (int d = DEGREE; d >= 1; d--) {
          KVSum s;
          for (int b = 0; b < h2; b++) s.add(weight[i * h2 + b][t][d], l[b]);
          if (d < DEGREE) s.add(horner, x);
          horner = s.get();
        }
        total[block].add(horner, x);
      }
    }
  std::vector<K> out(points);
  for (int block = 0; block < blocks; block++) {
    for (int b = 0; b < h2; b++) total[block].add(constant[b], basis[block * h2 + b]);
    store(total[block], block, out);
  }
  return out;
}

// A polynomial given by its values at 0, ..., n - 1, evaluated at x.
inline K interpolate(const std::vector<K> &values, const std::vector<u64> &den, const K &x) {
  auto l = lagrange(den, x);
  KSum s;
  for (size_t i = 0; i < values.size(); i++) s.add(values[i], l[i]);
  return s.get();
}

}  // namespace fold
