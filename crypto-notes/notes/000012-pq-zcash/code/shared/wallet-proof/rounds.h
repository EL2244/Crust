// rounds.h: the prover's radix rounds, and the response of the polynomial-multiplier test.
#pragma once
#include "commit.h"
#include "verifier.h"

namespace wallet {
// Constants of a round that folds a digit below m.
struct Radix {
  enum { MAX = 1 << Format::MAX_BLOCK_BITS };
  int m;
  Vec<Vec<F>> secret, open, pair;  // coefficients of L_d, L_d / a_d and, at m d + e, L_d L_e / a_d
  Vec<F> mean;                     // sum_d a_d omega(d)^i
  explicit Radix(int radix) : m(radix), pair(m * m, Vec<F>(2 * m - 1)) {
    for (int d = 0; d < m; d++) {
      F u = inv(radix_weight(m, d));
      secret.push_back(lagrange(m, d)), open.push_back(table(m, [&](int i) { return secret[d][i] * u; }));
    }
    for (int d = 0; d < m; d++)
      for (int e = 0; e < m; e++)
        for (int i = 0; i < m; i++) add_scaled(&pair[m * d + e][i], open[d][i], secret[e].data(), m);
    mean = table(3 * m - 2, [&](int i) { return radix_mean(m, i); });
  }
  static const Radix& of(int m) {
    thread_local std::map<int, Radix> made;
    return made.try_emplace(m, m).first->second;
  }
  void at(const F& x, F* on_secret, F* on_open) const {
    for (int d = 0; d < m; d++) {
      F a, b;
      for (int i = m; i--;) a = a * x + secret[d][i], b = b * x + open[d][i];
      on_secret[d] = a, on_open[d] = b;
    }
  }
  // Coefficients 0 .. 2(m - 1) of the folded inner product of a public and a secret table of m n entries.
  void product(F* h, const F* open_table, const F* secret_table, size_t n) const {
    std::fill(h, h + 2 * m - 1, F());
    for (int d = 0; d < m; d++)
      for (int e = 0; e < m; e++) add_scaled(h, dot(open_table + d * n, secret_table + e * n, n), pair[m * d + e].data(), 2 * m - 1);
  }
};
// Coefficients 0..9 of the folded sum of U (A B + C) over tables of 4 n entries; space holds 19 n entries.
inline void triple_product(F* h, const F* U, const F* A, const F* B, const F* C, size_t n, F* space) {
  auto coefficients = [&](F* c, const F* y) {  // of the cubics through the four values
    for (size_t i = 0; i < n; i++) c[i] = y[i], c[n + i] = y[i] + y[n + i], c[3 * n + i] = c[n + i] + y[2 * n + i] + y[3 * n + i], c[2 * n + i] = y[2 * n + i] + y[3 * n + i];
    fold_digit(c + 2 * n, c + 2 * n, &CANTOR[1], 1, n);
    for (size_t i = 0; i < n; i++) c[2 * n + i] += y[i] + y[2 * n + i], c[n + i] += c[2 * n + i], c[2 * n + i] += c[3 * n + i];
  };
  F *a = space, *b = a + 4 * n, *c = b + 4 * n, *d = c + 4 * n;
  coefficients(a, A), coefficients(b, B), coefficients(c, C);
  for (int k = 0; k < 7; k++)
    for (size_t i = 0; i < n; i += 4) {
      if (n < 4) {
        d[k] = k < 4 ? c[k] : F();
        for (int j = std::max(0, k - 3); j <= std::min(k, 3); j++) d[k] += a[j] * b[k - j];
        continue;
      }
      Wide w;
      for (int j = std::max(0, k - 3); j <= std::min(k, 3); j++) w.add(load(a + j * n + i), load(b + (k - j) * n + i));
      store(d + k * n + i, k < 4 ? w.reduce() ^ load(c + k * n + i) : w.reduce());
    }
  std::fill(h, h + 10, F());
  for (int e = 0; e < 4; e++)
    for (int k = 0; k < 7; k++) add_scaled(h + k, dot(U + e * n, d + k * n, n), Radix::of(4).open[e].data(), 4);
}

// The multipliers z_k = sum_j xi_j alpha_j^k X_j over K, and the response g = offset + sum_k z_k f_k.
struct Multipliers {
  enum { SLICE = 8 };
  const Format& f;
  int coset, points;        // the multipliers are evaluated coset by coset, on the first points
  int columns;              // values of k that are tabulated
  Buffer<u64> coefficient;  // [j * columns + k]
  Vec<u64> point_word;      // omega(a) as a word of K
  Matrix symbol_word[2];      // from the two bytes of a symbol to a word
  explicit Multipliers(const Format& format)
      : f(format), coset(1 << f.seed_bits()), points(1 << f.sent_bits()), columns((f.tested_rows() + 255) / 256 * 256 + 8), coefficient(size_t(f.seeds) * columns),
        sum(2 * points * threads()) {
    LinearMap basis = LinearMap::of([](int i) { return constants().theta[i % 64] * F::bit(i / 64); }), inverse;
    if (!basis.invert(inverse)) abort();
    F image[16];
    for (int i = 0; i < 16; i++) image[i] = inverse(CANTOR[i]), word_of_basis[i] = image[i].lo;
    for (int h = 0; h < 2; h++) symbol_word[h] = byte_matrices(image + 8 * h).lo;
    point_word = table(points, [&](int a) { return word_of(a); });
    for (int t = 0; t < threads(); t++) space.emplace_back(2 * coset * SLICE);
  }
  u64 word_of(u32 a) const {
    u64 w = 0;
    for (; a; a &= a - 1) w ^= word_of_basis[__builtin_ctz(a)];
    return w;
  }
  void set(const u64* seeds) {
    for (int j = 0; j < f.seeds; j++) {
      u64 *c = coefficient + size_t(j) * columns, power = 1;
      for (int k = 0; k < 8; k++) c[k] = k_mul(seeds[2 * j], power), power = k_mul(power, seeds[2 * j + 1]);
      for (int k = 8; k < columns; k += 8) store(c + k, k_mul8(load(c + k - 8), splat(power)));
    }
  }
  void respond(u64* g, const Commitment& c) {
    int cells = f.column_cells(), ring = f.data_cells();
    sum.clear();
    parallel_for((cells + SLICE - 1) / SLICE, [&](int slice, int thread) {
      int first = SLICE * slice, n = std::min<int>(SLICE, cells - first);
      Simd *start = space[thread], *z = start + coset * SLICE, *total = sum + 2 * points * thread;
      for (int j = 0; j < coset; j++)
        for (int u = first; u < first + n; u++) {
          const u64* row = coefficient + size_t(j) * columns + 8 * u;
          // The upper four symbols of the cell of the ring rows are the coordinates of the offset.
          start[j * n + u - first] = j >= f.seeds ? zero() : u < ring ? load(row) : u > ring ? load(row - 4) : vec_of([&](int e) { return e < 4 ? row[e] : j ? 0 : 1ull << (e - 4); });
        }
      for (int base = 0; base < points; base += coset) {
        memcpy(z, start, 64 * coset * n);
        for (int k = f.seed_bits(); k--;)
          for (int s = 0, h = n << k; s < coset; s += 2 << k) {
            Simd t = splat(point_word[(base + s) >> k]), *a = z + s * n;
            for (int i = 0; i < h; i++) a[i] ^= k_mul8(a[i + h], t), a[i + h] ^= a[i];
          }
        for (int s = 0; s < coset; s++) {
          int x = base + s;
          const u64* column = c.first_columns + (size_t(x % Commitment::COSET) * c.width + 2 * first) * c.kept + x / Commitment::COSET;
          Simd even = total[2 * x], odd = total[2 * x + 1];
          for (int u = 0; u < n; u++, column += 2 * c.kept) {
            Simd y = transpose_bytes(affine(splat(column[0]), symbol_word[0]) ^ affine(splat(column[c.kept]), symbol_word[1]));
            even ^= clmul<0>(y, z[s * n + u]), odd ^= clmul<0x11>(y, z[s * n + u]);
          }
          total[2 * x] = even, total[2 * x + 1] = odd;
        }
      }
    });
    for (int x = 0; x < points; x++) {
      Simd t = zero();
      for (int thread = 0; thread < threads(); thread++) t = xor3(t, sum[2 * (points * thread + x)], sum[2 * (points * thread + x) + 1]);
      g[x] = k_reduce(sum4(t));
    }
    for (int k = 0; k < f.sent_bits(); k++)
      for (int s = 0, h = 1 << k; s < points; s += 2 * h)
        for (int i = s; i < s + h; i++) g[i + h] ^= g[i], g[i] ^= k_mul(point_word[s >> k], g[i + h]);
  }
  // out[k] = z_k at point x, for all tabulated k
  void at(u64* out, u32 x) const {
    Vec<u64> basis(f.seeds, 1);
    for (int j = 1; j < f.seeds; j++) basis[j] = k_mul(basis[j & (j - 1)], word_of(x >> __builtin_ctz(j)));
    for (int k = 0; k < columns; k += 8) {
      Simd even = zero(), odd = zero();
      for (int j = 0; j < f.seeds; j++) {
        Simd c = load(coefficient + size_t(j) * columns + k), t = splat(basis[j]);
        even ^= clmul<0>(c, t), odd ^= clmul<0x11>(c, t);
      }
      store(out + k, k_reduce8(even, odd));
    }
  }

 private:
  u64 word_of_basis[16];
  Buffer<Simd> sum;
  std::vector<Buffer<Simd>> space;
};
}  // namespace wallet
