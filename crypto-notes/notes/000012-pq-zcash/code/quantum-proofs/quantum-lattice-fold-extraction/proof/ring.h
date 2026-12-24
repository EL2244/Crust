// Products in Z[X]/(X^64 + 1), by a number-theoretic transform modulo a 50-bit prime.
// The transform takes eight ring elements at a time, one in each lane.
#pragma once
#include "hash.h"

namespace fold {

using Poly = std::array<i64, D>;
using Polys = std::vector<Poly>;

constexpr u64 Q = 1125899906840833ULL;   // 2^50 - 1791, which is 1 modulo 128
constexpr u64 PSI = 900675728376939ULL;  // a root of X^64 + 1 modulo Q

struct Twiddles {
  u64 forward[D], backward[D], scale;
  static u64 mulq(u64 a, u64 b) { return (u128)a * b % Q; }
  Twiddles() {
    u64 pw[2 * D] = {1}, r = ((u128)1 << 52) % Q;
    for (int i = 1; i < 2 * D; i++) pw[i] = mulq(pw[i - 1], PSI);
    for (int i = 0; i < D; i++) {
      int j = 0;
      for (int b = 0; b < 6; b++) j |= (i >> b & 1) << (5 - b);
      forward[i] = mulq(pw[j], r), backward[i] = mulq(pw[(2 * D - j) % (2 * D)], r);
    }
    // Undoes the factor 64 of the two transforms and the 2^-52 of one pointwise product.
    scale = mulq(mulq(r, r), Q - (Q - 1) / D);
  }
};
inline const Twiddles twiddles;

inline V below(V a, u64 bound) { return _mm512_min_epu64(a, vsub(a, splat(bound))); }

// Inputs and outputs are below 4Q.
inline void ntt(V *a) {
  for (int len = D / 2, k = 1; len; len /= 2)
    for (int s = 0; s < D; s += 2 * len) {
      V w = splat(twiddles.forward[k++]);
      for (int j = s; j < s + len; j++) {
        V x = below(a[j], 2 * Q), t = vmul<Q>(a[j + len], w);
        a[j] = vadd(x, t), a[j + len] = vsub(vadd(x, splat(2 * Q)), t);
      }
    }
}
// Inputs are below 2Q. Outputs are the representatives in (-Q/2, Q/2).
inline void inverse_ntt(V *a) {
  for (int len = 1; len < D; len *= 2)
    for (int s = 0, k = D / (2 * len); s < D; s += 2 * len) {
      V w = splat(twiddles.backward[k++]);
      for (int j = s; j < s + len; j++) {
        V x = a[j], y = a[j + len];
        a[j] = below(vadd(x, y), 2 * Q), a[j + len] = vmul<Q>(vsub(vadd(x, splat(2 * Q)), y), w);
      }
    }
  for (int j = 0; j < D; j++) {
    V x = below(vmul<Q>(a[j], splat(twiddles.scale)), Q);
    a[j] = _mm512_mask_sub_epi64(x, _mm512_cmpgt_epu64_mask(x, splat(Q / 2)), x, splat(Q));
  }
}

// The transform of a vector of ring elements whose coefficients are below Q in size.
struct Hat {
  int size = 0, groups = 0;
  Lanes<V> v;  // [coefficient][group of eight elements]
  Hat() = default;
  Hat(const Poly *x, int n) : size(n), groups((n + 7) / 8), v(D * groups) {
    const V index = _mm512_set_epi64(7 * D, 6 * D, 5 * D, 4 * D, 3 * D, 2 * D, D, 0);
    for (int g = 0; g < groups; g++) {
      V a[D];
      __mmask8 live = n - 8 * g >= 8 ? 0xff : (1 << (n - 8 * g)) - 1;
      for (int t = 0; t < D; t++) {
        V y = _mm512_mask_i64gather_epi64(_mm512_setzero_si512(), live, index, x[8 * g].data() + t, 8);
        a[t] = vadd(y, splat(Q));
      }
      ntt(a);
      for (int t = 0; t < D; t++) v[t * groups + g] = a[t];
    }
  }
  explicit Hat(const Polys &x) : Hat(x.data(), x.size()) {}
};

// Brings a reduced sum back below 2Q, using 2^50 = 1791 modulo Q.
inline V shrink(V t) {
  return lo(_mm512_and_si512(t, splat((1ULL << 50) - 1)), _mm512_srli_epi64(t, 50), splat(1791));
}

// The sum of c_i x_i over the integers, for ring elements c_i. Its coefficients must stay below Q/2.
inline Polys combine(const Polys &c, const std::vector<Hat> &x) {
  Hat ch(c);
  int groups = x[0].groups;
  Polys out(8 * groups);
  for (int g = 0; g < groups; g++) {
    V a[D];
    for (int t = 0; t < D; t++) {
      Sum<Q> s;
      for (size_t i = 0; i < x.size(); i++)
        s.add(x[i].v[t * groups + g], splat(lane(ch.v[t * ch.groups + i / 8], i % 8)));
      a[t] = shrink(s.get());
    }
    inverse_ntt(a);
    for (int t = 0; t < D; t++)
      for (int l = 0; l < 8; l++) out[8 * g + l][t] = lane(a[t], l);
  }
  out.resize(x[0].size);
  return out;
}

// A uniform matrix over R_p. Each entry is split as a0 + 2^18 a1 with |a0|, |a1| <= 2^17, so that a
// product with a vector x is exact while 2^17 times the 1-norm of x, or 2^17 sqrt(64 cols) |x|, is below Q/2.
class Matrix {
  int groups;
  Lanes<V> key;  // [coefficient][row][half][group of eight columns]

  template <int B>
  void run(const Hat *const *x, Polys *out) const {
    int halves = 2 * rows, padded = (halves + 7) / 8 * 8;
    Lanes<u64> l(B * D * padded), h(B * D * padded);
    for (int t = 0; t < D; t++)
      for (int r = 0; r < halves; r++) {
        const V *k = &key[(size_t)(t * halves + r) * groups];
        Sum<Q> s[B];
        for (int g = 0; g < x[0]->groups; g++)
          for (int b = 0; b < B; b++) s[b].add(k[g], x[b]->v[t * x[b]->groups + g]);
        for (int b = 0; b < B; b++) {
          l[(b * D + t) * padded + r] = _mm512_reduce_add_epi64(s[b].l);
          h[(b * D + t) * padded + r] = _mm512_reduce_add_epi64(s[b].h);
        }
      }
    for (int b = 0; b < B; b++) {
      out[b].resize(rows);
      for (int r = 0; r < halves; r += 8) {
        V a[D];
        for (int t = 0; t < D; t++) {
          Sum<Q> s;
          s.l = _mm512_load_si512(&l[(b * D + t) * padded + r]);
          s.h = _mm512_load_si512(&h[(b * D + t) * padded + r]);
          a[t] = shrink(s.get());
        }
        inverse_ntt(a);
        for (int j = 0; j < 8 && r + j < halves; j += 2)
          for (int t = 0; t < D; t++) {
            u64 a0 = from_int(lane(a[t], j)), a1 = from_int(lane(a[t], j + 1));
            out[b][(r + j) / 2][t] = (a0 + (a1 << 18)) % P;
          }
      }
    }
  }

 public:
  int rows = 0, cols = 0;
  Matrix() = default;
  Matrix(int rows, int cols, Stream s) : groups((cols + 7) / 8), rows(rows), cols(cols) {
    key.resize((size_t)D * 2 * rows * groups);
    Polys half[2] = {Polys(cols), Polys(cols)};
    for (int r = 0; r < rows; r++) {
      for (int c = 0; c < cols; c++)
        for (int t = 0; t < D; t++) {
          i64 a = centered(s.residue()), a1 = (a + (1 << 17)) >> 18;
          half[0][c][t] = a - a1 * (1 << 18), half[1][c][t] = a1;
        }
      for (int j = 0; j < 2; j++) {
        Hat h(half[j]);
        for (int t = 0; t < D; t++)
          for (int g = 0; g < groups; g++)
            key[(size_t)(t * 2 * rows + 2 * r + j) * groups + g] = below(below(h.v[t * groups + g], 2 * Q), Q);
      }
    }
  }
  // The products with several vectors of equal length, at most cols, as residues modulo p.
  std::vector<Polys> apply(const std::vector<const Hat *> &x) const {
    std::vector<Polys> out(x.size());
    size_t i = 0;
    for (; i + 8 <= x.size(); i += 8) run<8>(&x[i], &out[i]);
    for (; i + 4 <= x.size(); i += 4) run<4>(&x[i], &out[i]);
    for (; i + 2 <= x.size(); i += 2) run<2>(&x[i], &out[i]);
    for (; i < x.size(); i++) run<1>(&x[i], &out[i]);
    return out;
  }
  size_t bytes() const { return key.size() * sizeof(V); }
  Polys apply(const Hat &x) const { return apply(std::vector<const Hat *>{&x})[0]; }
};

}  // namespace fold
