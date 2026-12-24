// layers.h: the committed bits of all blocks, the four layers over them, and the tables that the eq rounds fold.
#pragma once
#include "circuit.h"
#include "kernels.h"

namespace wallet {
// Rows of pairs (p, q) with a total for each row: the inner product of p and q plus terms that are linear in the row.
// An eq round reads the totals at the points {0, 1, infinity} of one or two bits of the row's index.
struct PairTable {
  Buffer<F> p, q, total, cross;
  int width = 0, rows = 0;
  void resize(int max_rows, int w) {
    width = (w + 3) / 4 * 4, max_rows = (max_rows + 3) / 4 * 4;
    p.resize(size_t(max_rows) * width), q.resize(size_t(max_rows) * width), total.resize(max_rows), cross.resize(5 * max_rows / 2);
  }
  void inner_totals() { for (int i = 0; i < rows; i++) total[i] = dot(p + size_t(i) * width, q + size_t(i) * width, width); }
  // Adds, under weight[group], the values at x + 3 y (two bits) or x (one bit), where digit 2 is infinity.
  void values(F* out, int bits, const F* weight) {
    for (; rows % (1 << bits); rows++) {
      std::fill(p + size_t(rows) * width, p + size_t(rows + 1) * width, F()), std::fill(q + size_t(rows) * width, q + size_t(rows + 1) * width, F());
      total[rows] = F();
    }
    for (int g = 0; g < rows >> bits; g++) {
      const F *a = p + (size_t(g) * width << bits), *b = q + (a - p), *t = total + (g << bits);
      F* c = cross + 5 * g;
      if (bits == 1) {
        Wide s;
        for (int i = 0; i < width; i += 4) s.add(load(a + i) ^ load(a + width + i), load(b + i) ^ load(b + width + i));
        c[0] = sum4(s.reduce());
        out[0] += weight[g] * t[0], out[1] += weight[g] * t[1], out[2] += weight[g] * c[0];
        continue;
      }
      Wide s[5];
      for (int i = 0; i < width; i += 4) {
        Simd a0 = load(a + i), a1 = load(a + width + i), a2 = load(a + 2 * width + i), a3 = load(a + 3 * width + i);
        Simd b0 = load(b + i), b1 = load(b + width + i), b2 = load(b + 2 * width + i), b3 = load(b + 3 * width + i);
        s[0].add(a0 ^ a1, b0 ^ b1), s[1].add(a2 ^ a3, b2 ^ b3), s[2].add(a0 ^ a2, b0 ^ b2), s[3].add(a1 ^ a3, b1 ^ b3);
        s[4].add(xor3(a0, a1, a2) ^ a3, xor3(b0, b1, b2) ^ b3);
      }
      static constexpr int corner[4] = {0, 1, 3, 4}, edge[5] = {2, 5, 6, 7, 8};
      for (int i = 0; i < 5; i++) out[edge[i]] += weight[g] * (c[i] = sum4(s[i].reduce()));
      for (int i = 0; i < 4; i++) out[corner[i]] += weight[g] * t[i];
    }
  }
  void fold(int bits, const F& x, const F& y) {
    F e[4], wx[3] = {x + F(1), x, square(x) + x}, wy[3] = {y + F(1), y, square(y) + y}, r[2] = {x, y};
    eq_table(e, r, bits);
    for (int g = 0; g < rows >> bits; g++) {
      for (F* t : {p.p, q.p}) fold_digit(t + size_t(g) * width, t + (size_t(g) * width << bits), e, 1 << bits, width);
      const F *t = total + (g << bits), *c = cross + 5 * g;
      F first = wx[0] * t[0] + wx[1] * t[1] + wx[2] * c[0];
      total[g] = bits == 1 ? first : wy[0] * first + wy[1] * (wx[0] * t[2] + wx[1] * t[3] + wx[2] * c[1]) + wy[2] * (wx[0] * c[2] + wx[1] * c[3] + wx[2] * c[4]);
    }
    rows >>= bits;
  }
};

struct Layers {
  enum { GRID = 729, W0 = 1, CHUNKS = 64 };  // place 0 of an arena is zero
  const Circuit& circuit;
  int words, octets, highs;  // words of a block, with the two of the ring rows; octets and values of high in use
  std::vector<int> product_chunks, linear_chunks;  // runs of 64 positions where A or B, and where C, has a form
  PairTable folded;                                // after the six low bits: p = U A and q = B

  Layers(const Circuit& c, int instances) : circuit(c), words(2 * c.format.call_cells() + 2), octets((instances + 511) / 512), highs((instances + 63) / 64) {
    size_t t0 = W0 + 64 * words, nodes = t0 + 4 * POSITIONS;
    for (int l = 0; l < 4; l++) {
      auto place = [&](int v) { return u32(v < 0 ? 0 : v < POSITIONS ? t0 + (l - 1) * POSITIONS + v : v < FIRST_NODE ? W0 + v - POSITIONS : nodes + v - FIRST_NODE); };
      for (auto& n : c.layers[l].nodes) node[l].push_back({place(n[0]), place(n[1]), place(n[2])});
      for (int p = 0; p < POSITIONS; p++) gate[l].push_back({place(c.layers[l].gate[0][p]), place(c.layers[l].gate[1][p]), place(c.layers[l].gate[2][p]), place(c.layers[l].gate[3][p]), place(c.layers[l].gate[4][p])});
      arena_size = std::max(arena_size, nodes + node[l].size());
    }
    for (int k = 0; k < CHUNKS; k++) {
      bool product = false, linear = false;
      for (int l = 0; l < 4; l++)
        for (int p = 64 * k; p < 64 * k + 64; p++) product |= gate[l][p][0] | gate[l][p][1] | gate[l][p][3], linear |= gate[l][p][2] | gate[l][p][3] | gate[l][p][4];
      if (product) product_chunks.push_back(k);
      if (linear) linear_chunks.push_back(k);
    }
    int n = product_chunks.size();
    first_table = t0, first_node = nodes;
    arena.resize(arena_size * octets), word_bytes.resize(size_t(64) * words * octets), word_rows.resize(size_t(64) * words * octets);
    for (auto& t : bytes) t.resize(size_t(64) * CHUNKS * octets);
    grid.resize(size_t(GRID) * octets), folded.resize(8 * octets, 64 * n), matrices.resize(16 * (n + CHUNKS + words)), fold_matrices.resize(64 * octets);
    for (int t = 0; t < threads(); t++) scratch.emplace_back(64 * (2 * n + CHUNKS) + 81 * n);
  }

  // block[w * stride + I] is word w of block I. Fills in the wires (w < 44); false if a constraint within a block fails.
  bool load(u64* block, size_t stride) {
    std::vector<u8> ok(octets);
    parallel_for(octets, [&](int o, int) {
      Simd* a = arena + arena_size * o;
      auto at = [&](int w, int low) { return block + w * stride + 512 * o + low; };
      for (int w = WIRES; w < words; w++) {
        for (int low = 0; low < 64; low++) a[W0 + 64 * w + low] = vec_of([&](int e) { return at(w, low)[64 * e]; });
        transpose_64(a + W0 + 64 * w);
      }
      wires(a + W0);
      if (tamper) tamper(a + W0, o);
      for (int w = 0; w < words; w++) {
        size_t k = 64 * (size_t(o) * words + w);
        sliced_to_bytes(word_bytes + k, a + W0 + 64 * w), bytes_to_rows(word_rows + k, word_bytes + k);
        if (w >= WIRES) continue;
        Simd t[64];
        memcpy(t, a + W0 + 64 * w, sizeof t);
        transpose_64(t);
        for (int low = 0; low < 64; low++)
          for (int e = 0; e < 8; e++) at(w, low)[64 * e] = wallet::words(t + low)[e];
      }
      Simd bad = zero();
      for (int l = 0; l < 4; l++) {
        evaluate_nodes(a, l);
        for (int p = 0; p < POSITIONS; p++) {
          auto& g = gate[l][p];
          Simd t = and_xor(a[g[0]] ^ a[g[3]], a[g[1]] ^ a[g[3]], xor3(a[g[2]], a[g[3]], a[g[4]]));
          a[first_table + l * POSITIONS + p] = t;
          if (l == 3 || circuit.layers[l].check[p]) bad |= t;
        }
      }
      ok[o] = is_zero(bad);
      MARK_PUBLIC(&ok[o], 1);
    });
    return valid = std::count(ok.begin(), ok.end(), 0) == 0;
  }
  void (*tamper)(Simd* bits, int octet) = nullptr;  // for tests: changes committed bits before the layers are computed

  // Starts layer l with weights U on its positions and u on the bits: the values of the claim's summand on {0, 1, infinity}^6 of the low bits.
  void begin(int l, const F* U, const F* u) {
    int n = product_chunks.size(), read = l < 2 ? words - 2 : AND + 1;  // the glue puts weights on free words after layer 2
    bool corners = l < 3 || !valid;  // for a valid table, layer 3 vanishes
    Matrix *on_products = matrices, *on_table = matrices + 16 * n, *on_words = on_table + 16 * CHUNKS;
    for (int k = 0; k < GLUE_ROW; k++) row_matrices(on_table + 16 * k, U + 64 * k);
    for (int i = 0; i < n; i++) memcpy(on_products + 16 * i, on_table + 16 * product_chunks[i], 16 * sizeof(Matrix));
    for (int w = 0; w < read && l < 3; w++) row_matrices(on_words + 16 * w, u + 64 * w);
    weight = U;
    parallel_for(octets, [&](int o, int thread) {
      Simd *a = arena + arena_size * o, *rows[2] = {scratch[thread], scratch[thread] + 64 * n}, *table = rows[1] + 64 * n, *products = table + 64 * CHUNKS, t[64];
      Split* out = grid + size_t(GRID) * o;
      evaluate_nodes(a, l);
      for (int side = 0; side < 2; side++)
        for (int i = 0; i < n; i++) {
          int k = product_chunks[i];
          for (int p = 0; p < 64; p++) t[p] = a[gate[l][64 * k + p][side]] ^ a[gate[l][64 * k + p][3]];
          sliced_to_bytes(chunk(side, o, k), t), bytes_to_rows(rows[side] + 64 * i, chunk(side, o, k));
        }
      for (int k : linear_chunks) {
        for (int p = 0; p < 64; p++) t[p] = xor3(a[gate[l][64 * k + p][2]], a[gate[l][64 * k + p][3]], a[gate[l][64 * k + p][4]]);
        sliced_to_bytes(chunk(2, o, k), t);
      }
      Simd *half[2] = {products + 9 * n, products + 41 * n}, *quarter[2] = {table, table + 16 * n}, *eighth[2] = {table + 32 * n, table + 40 * n};
      auto restrict_all = [&]<int size>(Simd* const* to, Simd* const* from, int digit) {
        for (int side = 0; side < 2; side++)
          for (int i = 0; i < n; i++) {
            const Simd* x = restrict_top<size>(from[side] + 2 * size * i, digit, to[side] + size * i);
            if (digit < 2) memcpy(to[side] + size * i, x, 64 * size);
          }
      };
      for (int top = 0; top < 81; top++) {  // the digits of the low bits 2 to 5
        if (top % 27 == 0) restrict_all.template operator()<32>(half, rows, top / 27);
        if (top % 9 == 0) restrict_all.template operator()<16>(quarter, half, top / 9 % 3);
        if (top % 3 == 0) restrict_all.template operator()<8>(eighth, quarter, top / 3 % 3);
        for (int i = 0; i < n; i++) nine_products(products + i, n, restrict_top<4>(eighth[0] + 8 * i, top % 3, t), restrict_top<4>(eighth[1] + 8 * i, top % 3, t + 4));
        std::fill(out + 9 * top, out + 9 * top + 9, Split{zero(), zero()});
        weigh_rows(out + 9 * top, products, 9, n, 1, n, on_products);
      }
      Split sums[64] = {};
      if (corners) {
        for (int k = 0; k < GLUE_ROW; k++) sliced_to_bytes(t, a + first_table + l * POSITIONS + 64 * k), bytes_to_rows(table + 64 * k, t);
        weigh_rows(sums, table, 64, 1, 64, GLUE_ROW, on_table);
      }
      if (l < 3) weigh_rows(sums, word_rows + size_t(64) * words * o, 64, 1, 64, read, on_words);
      for (int i = 0; i < 64; i++) out[ternary(i, 6)] = sums[i];
    });
  }
  static int ternary(int bits, int n) {
    int g = 0;
    while (n--) g = 3 * g + (bits >> n & 1);
    return g;
  }
  // out[g] = sum over high of by_high[high] * grid value; by_high has 8 * octets entries.
  void sum_grid(F* out, const F* by_high) const {
    for (int g = 0; g < GRID; g++) {
      SplitSum s;
      for (int o = 0; o < octets; o++) {
        Split x = grid[size_t(GRID) * o + g], w = load_split(by_high + 8 * o);
        s.add(x.lo, x.hi, x.lo ^ x.hi, w.lo, w.hi, w.lo ^ w.hi);
      }
      Split r = s.reduce();
      F lo = sum4(r.lo), hi = sum4(r.hi);
      out[g] = F(lo.lo ^ lo.hi, hi.lo ^ hi.hi);
    }
  }
  // Folds the six low bits at r; by_point[g] is the weight of grid point g in the value at r.
  void fold_low(const F* r, const F* by_point) {
    F e[64];
    Matrices m[8];
    eq_table(e, r, 6);
    for (int a = 0; a < 8; a++) m[a] = byte_matrices(e + 8 * a);
    folded.rows = highs;
    parallel_for(octets, [&](int o, int) {
      SplitSum s;
      for (int g = 0; g < GRID; g++) {
        Split x = grid[size_t(GRID) * o + g];
        s.add(x.lo, x.hi, x.lo ^ x.hi, splat(by_point[g].lo), splat(by_point[g].hi), splat(by_point[g].lo ^ by_point[g].hi));
      }
      store_split(folded.total + 8 * o, s.reduce());
      for (int high = 8 * o; high < std::min(highs, 8 * o + 8); high++)
        for (size_t i = 0; i < product_chunks.size(); i++) {
          int k = product_chunks[i];
          F *p = folded.p + size_t(high) * folded.width + 64 * i, *q = folded.q + (p - folded.p);
          fold_bytes(p, chunk(0, o, k) + 8 * (high % 8), 8, [](int a) { return a; }, m);
          fold_bytes(q, chunk(1, o, k) + 8 * (high % 8), 8, [](int a) { return a; }, m);
          multiply(p, p, weight + 64 * k, 64);
        }
    });
  }
  // After all eq rounds: A, B and C folded by eq[I].
  void finish(F* A, F* B, F* C, const F* eq) {
    set_fold(eq);
    for (F* t : {A, B, C}) std::fill(t, t + POSITIONS, F());
    int n = product_chunks.size();
    for (int i = 0; i < n; i++) memcpy(B + 64 * product_chunks[i], folded.q + 64 * i, 1024);
    parallel_for(n + linear_chunks.size(), [&](int i, int) {
      int k = i < n ? product_chunks[i] : linear_chunks[i - n];
      fold_bytes((i < n ? A : C) + 64 * k, chunk(i < n ? 0 : 2, 0, k), 8 * highs, [](int j) { return j / 64 * 64 * CHUNKS + j % 64; }, fold_matrices);
    });
  }
  // out[64 w + b] = sum_I weight[I] * bit b of word w of block I
  void fold_words(F* out, const F* by_instance) {
    set_fold(by_instance);
    parallel_for(words, [&](int w, int) { fold_bytes(out + 64 * w, word_bytes + 64 * w, 8 * highs, [&](int j) { return j / 64 * 64 * words + j % 64; }, fold_matrices); });
  }

 private:
  std::vector<std::array<u32, 3>> node[4];
  std::vector<std::array<u32, 5>> gate[4];
  size_t arena_size = 0, first_table, first_node;
  Buffer<Simd> arena, word_bytes, word_rows, bytes[3];
  Buffer<Matrix> matrices;
  Buffer<Split> grid;
  Buffer<Matrices> fold_matrices;
  std::vector<Buffer<Simd>> scratch;
  const F* weight = nullptr;
  bool valid = false;

  Simd* chunk(int side, int octet, int k) const { return bytes[side] + 64 * (size_t(octet) * CHUNKS + k); }
  void set_fold(const F* by_instance) { for (int i = 0; i < 8 * highs; i++) fold_matrices[i] = byte_matrices(by_instance + 8 * i); }
  void evaluate_nodes(Simd* a, int l) const {
    Simd* out = a + first_node;
    for (auto& n : node[l]) *out++ = xor3(a[n[0]], a[n[1]], a[n[2]]);
  }
  // BLAKE3 on sliced bits; writes the carries and rotated bits of plane 0.
  static void wires(Simd* bit) {
    Simd v[16][32], t[32];
    for (int i = 0; i < 32; i++) {
      for (int w = 0; w < 8; w++) v[w][i] = bit[64 * KEY + 32 * w + i];
      for (int w = 0; w < 4; w++) v[8 + w][i] = BLAKE3_IV[w] >> i & 1 ? bit[64 * FLAGS + 56] : zero();
      for (int w = 0; w < 4; w++) v[12 + w][i] = w < 2 || i < 8 ? bit[64 * COUNTER + 32 * w + i] : zero();
    }
    for (int i = 0; i < 64 * WIRES; i++) bit[i] = zero();
    int order[16], next[16];
    for (int i = 0; i < 16; i++) order[i] = i;
    for (int g = 0; g < 56; g++) {
      auto add = [&](int adder, Simd* x, const Simd* y) {
        Simd carry = zero();
        for (int i = 0; i < 32; i++) {
          if (i && i % 4 == 0) bit[wire_place(g, adder, i / 4)] = carry;
          Simd s = xor3(x[i], y[i], carry);
          carry = majority(x[i], y[i], carry), x[i] = s;
        }
      };
      auto xor_rotate = [&](Simd* x, const Simd* y, int n) {
        for (int i = 0; i < 32; i++) t[i] = x[(i + n) % 32] ^ y[(i + n) % 32];
        memcpy(x, t, sizeof t);
      };
      Simd *a = v[state_index(g, 0)], *b = v[state_index(g, 1)], *c = v[state_index(g, 2)], *d = v[state_index(g, 3)];
      for (int half = 0; half < 2; half++) {
        add(3 * half, a, b), add(3 * half + 1, a, bit + 64 * MESSAGE + 32 * order[2 * (g % 8) + half]);
        xor_rotate(d, a, half ? 8 : 16), add(3 * half + 2, c, d), xor_rotate(b, c, half ? 7 : 12);
      }
      for (int j = 0; j < 8; j++) bit[wire_place(g, 6, j)] = b[4 * j];
      if (g % 8 == 7) {
        for (int i = 0; i < 16; i++) next[i] = order[BLAKE3_PERMUTATION[i]];
        memcpy(order, next, sizeof order);
      }
    }
  }
};
}  // namespace wallet
