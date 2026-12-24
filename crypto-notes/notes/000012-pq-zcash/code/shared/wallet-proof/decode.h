// decode.h: the extractor's decoder. From columns of the committed table it finds those that fit the response g,
// corrects up to r wrong ones among them, and interpolates the rows. Its input is public to it, so it uses tables freely.
#pragma once
#include <optional>
#include <random>
#include "rounds.h"

namespace wallet {
struct Symbols {  // products in B by logarithms
  std::vector<u16> power, log;
  Symbols() : power(2 * 65535), log(65536) {
    for (u32 generator = 256; std::count(power.begin(), power.begin() + 65535, 1) != 1; generator++) {  // until one has full order
      F x(1);
      for (int i = 0; i < 65535; i++, x *= point(generator)) power[i] = power[i + 65535] = symbol_of(x), log[power[i]] = i;
    }
  }
  u16 mul(u16 a, u16 b) const { return a && b ? power[log[a] + log[b]] : 0; }
  u16 inverse(u16 a) const { return power[65535 - log[a]]; }
  // 1 / prod_(i != j) (x_j + x_i) for each j
  std::vector<u16> dual_weights(const std::vector<u32>& x) const {
    std::vector<u16> v;
    for (u32 a : x) {
      u64 s = 0;
      for (u32 b : x) s += log[a ^ b] * (a != b);
      v.push_back(power[65535 - s % 65535]);
    }
    return v;
  }
};

struct Decoder {
  const Format& f;
  int width;
  Symbols B;
  explicit Decoder(const Format& format) : f(format), width(2 * f.column_cells()) {}
  struct Column {
    u32 point;
    std::vector<u64> cells;  // without the salt
    u16 symbol(int o) const { return cell_symbol(F(cells[o / 8 * 2], cells[o / 8 * 2 + 1]), o % 8); }
  };

  // offset + g + sum_k z_k U_k at the column's point; zero if the column fits g
  F misfit(const Column& c, const u64* g, const Multipliers& z) const {
    static const TableMap embed(constants().word);
    Buffer<u64> at(z.columns);
    Buffer<F> basis(1 << f.sent_bits());
    F factor[16], sum;
    for (int k = 0; k < f.sent_bits(); k++) factor[k] = point(c.point >> k);
    tensor_table(basis, F(1), nullptr, factor, f.sent_bits()), z.at(at, c.point);
    for (int n = 0; n < f.response_length(); n++) sum += basis[n] * embed(F(g[n]));
    for (int k = 0, ring = 8 * f.data_cells() + 4; k < f.tested_rows(); k++) sum += embed(F(at[k])) * point(c.symbol(k < ring ? k : k + 4));
    for (int q = 0; q < 4; q++) sum += constants().theta[q] * point(c.symbol(8 * f.data_cells() + 4 + q));
    return sum;
  }

  // The places of the wrong columns, if rows of degree below k fit all but at most e. The rows are mixed with fresh weights.
  std::optional<std::vector<int>> locate(const std::vector<Column>& columns, int e, std::mt19937_64& fresh) const {
    int n = columns.size(), checks = n - f.dimension();
    if (checks < 2 * e) return {};
    std::vector<F> weight(8 * f.column_cells()), term(n), x(n), syndrome(checks);
    for (int o = 0; o < 8 * f.column_cells(); o++) weight[o] = o / 4 == 2 * f.data_cells() + 1 ? F() : F(fresh(), fresh());  // the offset has a higher degree
    std::vector<u32> points;
    for (auto& c : columns) points.push_back(c.point);
    std::vector<u16> dual = B.dual_weights(points);
    std::vector<F> row(weight.size());
    for (int j = 0; j < n; j++) {
      for (size_t o = 0; o < row.size(); o++) row[o] = point(columns[j].symbol(o));
      term[j] = dot(weight.data(), row.data(), row.size()) * point(dual[j]), x[j] = point(points[j]) + F::bit(1);  // shifted off zero
    }
    for (int l = 0; l < checks; l++)
      for (int j = 0; j < n; j++) syndrome[l] += term[j], term[j] *= x[j];
    // Berlekamp-Massey
    std::vector<F> now{F(1)}, before{F(1)};
    F last(1);
    int degree = 0;
    for (int l = 0, gap = 1; l < checks; l++, gap++) {
      F d;
      for (int i = 0; i <= degree && i < int(now.size()); i++) d += now[i] * syndrome[l - i];
      if (d.zero()) continue;
      std::vector<F> old = now;
      now.resize(std::max(now.size(), before.size() + gap));
      add_scaled(&now[gap], d * inv(last), before.data(), before.size());
      if (2 * degree <= l) degree = l + 1 - degree, before = old, last = d, gap = 0;
      if (degree > e) return {};
    }
    std::vector<int> wrong;
    for (int j = 0; j < n; j++) {
      F s;
      for (int i = 0; i <= degree; i++) s = s * x[j] + now[i];
      if (s.zero()) wrong.push_back(j);
    }
    if (int(wrong.size()) != degree) return {};
    return wrong;
  }

  // The coefficients of the rows, from k right columns: out[n * width + w].
  std::vector<u64> interpolate(const std::vector<Column>& columns) const {
    const u32 SIZE = 1 << f.sent_bits(), BASE = 65536 - SIZE;  // the last coset
    int k = f.dimension(), vectors = (width / 2 + 7) / 8;
    std::vector<u32> points;
    for (int j = 0; j < k; j++) points.push_back(columns[j].point);
    std::vector<u16> dual = B.dual_weights(points);
    Buffer<Simd> in(size_t(k) * 2 * vectors), value(size_t(SIZE) * 2 * vectors);  // low planes and high planes of eight cells
    for (int j = 0; j < k; j++)
      for (int w = 0; w < width; w++) words(in + (size_t(j) * vectors + w / 16) * 2 + w % 2)[w / 2 % 8] = columns[j].cells[w];
    auto add = [&](Simd* to, const Simd* from, u16 t) {
      Uniform m[4];
      for (int i = 0; i < 4; i++) m[i] = symbol_matrices().get(t, i);
      for (int v = 0; v < 2 * vectors; v += 2) add_product(to + v, from + v, m);
    };
    for (u32 y = 0; y < SIZE; y++) {  // f(y) = N(y) sum_j f(x_j) dual_j / (y + x_j)
      if (auto known = std::find(points.begin(), points.end(), BASE + y); known != points.end()) {
        add(value + size_t(y) * 2 * vectors, in + size_t(known - points.begin()) * 2 * vectors, 1);
        continue;
      }
      u64 s = 0;
      for (u32 x : points) s += B.log[x ^ (BASE + y)];
      for (int j = 0; j < k; j++) add(value + size_t(y) * 2 * vectors, in + size_t(j) * 2 * vectors, B.power[(s + B.log[dual[j]] + 65535 - B.log[points[j] ^ (BASE + y)]) % 65535]);
    }
    for (int level = 0; level < f.sent_bits(); level++)
      for (u32 s = 0, h = 1 << level; s < SIZE; s += 2 * h)
        for (u32 i = s; i < s + h; i++) {
          Simd *a = value + size_t(i) * 2 * vectors, *b = a + size_t(h) * 2 * vectors;
          for (int v = 0; v < 2 * vectors; v++) b[v] ^= a[v];
          add(a, b, (BASE + s) >> level);
        }
    std::vector<u64> out(size_t(k) * width);
    for (int n = 0; n < k; n++)
      for (int w = 0; w < width; w++) out[size_t(n) * width + w] = words(value + (size_t(n) * vectors + w / 16) * 2 + w % 2)[w / 2 % 8];
    return out;
  }

  // The witness, in the prover's layout, from the found columns; nothing if too few fit or too many of those are wrong.
  std::optional<std::vector<u64>> witness(const std::vector<Column>& found, const u64* g, const Multipliers& z, std::mt19937_64& fresh) const {
    std::vector<Column> fit, right;
    for (auto& c : found)
      if (int(fit.size()) < f.agreement && misfit(c, g, z).zero()) fit.push_back(c);
    auto wrong = int(fit.size()) < f.agreement ? std::nullopt : locate(fit, f.seeds - 1, fresh);
    if (!wrong) return {};
    for (int j = 0; j < int(fit.size()); j++)
      if (!std::count(wrong->begin(), wrong->end(), j)) right.push_back(fit[j]);
    std::vector<u64> rows = interpolate(right), w;
    for (int I = 0; I < f.blocks; I++)
      for (int j = 0; j < f.words; j++) w.push_back(rows[size_t(f.mask_places() + (I >> f.block_bits)) * width + 2 * f.block_cells() * (I & ((1 << f.block_bits) - 1)) + WIRES + j]);
    return w;
  }
};
}  // namespace wallet
