// commit.h: the committed table, its encoding, the salted columns and their tree.
#pragma once
#include "kernels.h"
#include "shape.h"

namespace wallet {
// The prover's draws: H(seed, fresh, digest of the input, tag), one block of SHAKE128 of which 16 words are used.
struct Draws {
  Digest seed{}, fresh{}, input{};
  enum { WORDS = 16 };
  void call(Simd* s, u64 kind, Simd index) const {  // eight calls
    for (int i = 0; i < 4; i++) s[i] = splat(seed[i]), s[4 + i] = splat(fresh[i]), s[8 + i] = splat(input[i]);
    for (int i = 12; i < 25; i++) s[i] = zero();
    s[TAG_LANE] = index | splat(tag(kind, 0));
    keccak8(s);
  }
  void fill(u64* out, size_t n, u64 number) const {  // n words of stream number
    for (size_t o = 0; o < n; o += 8 * WORDS) {
      Simd s[25];
      call(s, MASK, vec_of([&](int i) { return (o / WORDS + i) | number << 40; }));
      hash_calls += 8;
      memcpy(out + o, s, 8 * std::min<size_t>(8 * WORDS, n - o));
    }
  }
};

// Products by a symbol t on the two byte planes of cells: low ^= m[0] low' + m[1] high', high ^= m[2] low' + m[3] high'.
struct SymbolMatrices {
  u64 columns[16][4];
  Uniform low[512][4], high[128][4];
  SymbolMatrices() {
    for (int b = 0; b < 16; b++) {
      F image[16];
      for (int k = 0; k < 16; k++) image[k] = F(cell_symbol(constants().cell_inverse(CANTOR[b] * CANTOR[k]), 0));
      Split from_low = byte_columns(image), from_high = byte_columns(image + 8);
      for (int i = 0; i < 4; i++) columns[b][i] = words(i % 2 ? &from_high.lo : &from_low.lo)[i / 2];
    }
    for (int i = 0; i < 4; i++) {
      for (int t = 0; t < 512; t++) low[t][i] = uniform(from_columns(splat(columns_of(t, i))), 0);
      for (int t = 0; t < 128; t++) high[t][i] = uniform(from_columns(splat(columns_of(t << 9, i))), 0);
    }
  }
  u64 columns_of(u32 t, int i) const {
    u64 c = 0;
    for (t &= 0xffff; t; t &= t - 1) c ^= columns[__builtin_ctz(t)][i];
    return c;
  }
  Uniform get(u32 t, int i) const { return low[t & 511][i] ^ high[t >> 9 & 127][i]; }
  void lanes(Matrix* m, const u32* t) const {  // one symbol a word
    for (int i = 0; i < 4; i++) m[i] = from_columns(vec_of([&](int e) { return columns_of(t[e], i); }));
  }
};
inline const SymbolMatrices& symbol_matrices() {
  static const SymbolMatrices m;
  return m;
}
inline u16 symbol_of(const F& a) {  // of a public element of B
  static const TableMap inverse(constants().cell_inverse);
  return cell_symbol(inverse(a), 0);
}
template <class M>
WALLET_INLINE void add_product(Simd* a, const Simd* b, const M* m) {
  a[0] = xor3(a[0], affine(b[0], m[0]), affine(b[1], m[1])), a[1] = xor3(a[1], affine(b[0], m[2]), affine(b[1], m[3]));
}

struct Commitment {
  enum { COSET = 512, SALT = 10, SLICE = 16 };
  Format f;
  int width;                       // words of a column without its salt
  int chunks;                      // a row has up to this many runs of 512 coefficients
  size_t stride;
  int kept;                        // cosets whose columns are kept for the response
  Buffer<u64> table;               // table[w * stride + n]: word w of the cells at coefficient n
  Buffer<u64> key;                 // the column key
  Buffer<u64> first_columns;       // unsalted columns at the 512 points of each kept coset: [(s * width + w) * kept + coset]
  std::vector<Buffer<u64>> level;  // digests by height
  Draws draws;

  explicit Commitment(const Format& format) : f(format), width(2 * f.column_cells()), chunks(2 * f.sent_parts()), stride(chunks * COSET + 24), kept((1 << f.sent_bits()) / COSET),
                                              table((width + 2) * stride), key(f.key_words() + 16), first_columns(size_t(COSET) * width * kept), cell_inverse(constants().cell_inverse), key_sums(39 * f.column_cells()) {
    for (int h = 0; h <= f.levels(); h++) level.emplace_back(4 * ((size_t(groups()) * 8 * COSET >> 2 * h) + 32));
    for (int t = 0; t < threads(); t++) scratch.emplace_back(COSET * (SLICE + SALT + 4));
  }
  u64* row(int w) const { return table + w * stride; }
  int extra = 0;  // for tests: coefficients beyond the dimension
  int length(int cell) const { return cell == f.data_cells() ? std::max(f.dimension(), f.response_length()) : f.dimension() + extra; }
  const u64* root(int i) const { return level.back() + 4 * i; }

  void commit() {
    prepare_key();
    parallel_for(groups(), [&](int g, int thread) { commit_group(g, scratch[thread]); });
    hash_calls += u64(groups()) * 8 * (COSET * f.column_calls() + COSET * SALT / Draws::WORDS + (COSET - (COSET >> 2 * inner_levels())) / 3);
    for (int h = inner_levels() + 1; h <= f.levels(); h++)
      for (int i = 0; i < f.points() >> 2 * h; i += 8) {
        Simd x[16];
        for (int e = 0; e < 8; e++) x[e] = load(level[h - 1] + 16 * (i + e)), x[8 + e] = load(level[h - 1] + 16 * (i + e) + 8);
        transpose_words(x), transpose_words(x + 8);
        hash_node(x, x, h, vec_of([&](int e) { return i + e; }));
        hash_calls += 8;
        for (int e = 0; e < 8; e++)
          for (int w = 0; w < 4; w++) level[h][4 * (i + e) + w] = words(x + w)[e];
      }
  }
  // The unsalted columns at the points x[0..count), one after another.
  void columns(u64* out, const u32* x, int count) const {
    enum { TOGETHER = 4 };
    int bits = f.sent_bits(), blocks = chunks * COSET / 8;
    Buffer<Uniform> by_block(4 * blocks * TOGETHER);  // matrices of X_(8 b)
    Buffer<F> basis(1 << (bits - 3));
    for (int first = 0; first < count; first += TOGETHER) {
      Matrix within[TOGETHER][4];  // of X_0 .. X_7
      for (int i = 0; i < TOGETHER; i++) {
        F factor[16];
        u32 t[8];
        for (int k = 0; k < bits; k++) factor[k] = point(x[std::min(first + i, count - 1)] >> k);
        tensor_table(basis, F(1), nullptr, factor, 3);
        for (int e = 0; e < 8; e++) t[e] = symbol_of(basis[e]);
        symbol_matrices().lanes(within[i], t);
        tensor_table(basis, F(1), nullptr, factor + 3, bits - 3);
        for (int b = 0; b < blocks; b++)
          for (int k = 0, symbol = symbol_of(basis[b]); k < 4; k++) by_block[4 * (TOGETHER * b + i) + k] = symbol_matrices().get(symbol, k);
      }
      for (int w = 0; w < width; w += 2) {
        Simd sum[TOGETHER][2] = {};
        for (int n = 0; n < length(w / 2); n += 8) {
          Simd c[2] = {load(row(w) + n), load(row(w + 1) + n)};
          UNROLL for (int i = 0; i < TOGETHER; i++) {
            add_product(sum[i], c, by_block + 4 * (TOGETHER * n / 8 + i));
          }
        }
        for (int i = 0; i < TOGETHER && first + i < count; i++) {
          Simd value[2] = {};
          add_product(value, sum[i], within[i]);
          for (int h = 0; h < 2; h++) out[size_t(first + i) * width + w + h] = sum4(value[h]).lo ^ sum4(value[h]).hi;
        }
      }
    }
  }
  // Writes the opening of point x, given its unsalted column: salt, salted cells, siblings, the other root.
  u8* open(u8* out, u32 x, const u64* plain) const {
    static const ByteMap inverse(constants().cell_inverse);
    Simd s[25];  // the salts of all points are one stream of words
    u64 first = u64(SALT) * x;
    draws.call(s, Kind::SALT, vec_of([&](int e) { return first / Draws::WORDS + e; }));
    hash_calls += 8;
    auto put = [&](const void* p, size_t n) { memcpy(out, p, n), out += n; };
    auto word = [&](int i) { i += first % Draws::WORDS; return words(s + i % Draws::WORDS)[i / Draws::WORDS]; };
    F salt[SALT / 2];
    for (int i = 0; i < SALT / 2; i++) salt[i] = F(word(2 * i), word(2 * i + 1));
    put(salt, 8 * SALT);
    Buffer<F> shift((f.column_cells() + 7) / 8 * 8);
    for (int u = 0; u < f.column_cells(); u++) shift[u] = dot(salt, (const F*)key.p + u, SALT / 2);
    inverse.apply(shift, shift, shift.n);
    for (int u = 0; u < f.column_cells(); u++) shift[u] += F(plain[2 * u], plain[2 * u + 1]);
    put(shift, 16 * f.column_cells());
    for (int h = 0; h < f.levels(); h++)
      for (u32 i = 1; i < 4; i++) put(level[h] + 4 * (x >> 2 * h ^ i), 32);
    if (f.root_bits) put(root(x >> f.depth ^ 1), 32);
    return out;
  }

 private:
  ByteMap cell_inverse;
  Buffer<u64> key_sums;
  std::vector<Buffer<Simd>> scratch;
  int groups() const { return (f.points() + 8 * COSET - 1) / (8 * COSET); }
  int inner_levels() const { return std::min(4, f.levels()); }

  void hash_node(Simd* out, const Simd* children, int height, Simd index) const {
    static const Simd none[4] = {};
    Simd t = index | splat(tag(NODE + 16 * f.domain, height));
    keccak8_digest(children, children + 4, children + 8, children + 12, none, &t, out);
  }
  // Cell u is stored as the cell of (its value + sum_i salt_i key_(u + i)). Four cells at once take 13 products in place of 20:
  // sums of salts (prepare_salt) are multiplied by sums of key elements (prepare_key). Each element is kept as low, high, low ^ high.
  static WALLET_INLINE void prepare_salt(Simd (*out)[10], const Simd* salt) {
    UNROLL for (int h = 0; h < 2; h++) {
      Simd s0 = salt[h], s1 = salt[2 + h], s2 = salt[4 + h], s3 = salt[6 + h], *o = out[h];
      o[1] = s0 ^ s2, o[2] = s1 ^ s3, o[0] = o[1] ^ o[2], o[3] = s0 ^ s1, o[4] = s0, o[5] = s1, o[6] = s2 ^ s3, o[7] = s2, o[8] = s3, o[9] = salt[8 + h];
    }
    UNROLL for (int i = 0; i < 10; i++) out[2][i] = out[0][i] ^ out[1][i];
  }
  void prepare_key() {
    for (int u = 0; u < f.column_cells(); u++) {
      auto k = [&](int i) { return F(key[2 * (u + i)], key[2 * (u + i) + 1]); };
      F c[13] = {k(3), k(2) + k(3), k(3) + k(4), k(1) + k(3), k(0) + k(2) + k(1) + k(3), k(1) + k(3) + k(2) + k(4),
                 k(3) + k(5), k(2) + k(4) + k(3) + k(5), k(3) + k(5) + k(4) + k(6), k(4), k(5), k(6), k(7)};
      for (int i = 0; i < 13; i++) key_sums[39 * u + i] = c[i].lo, key_sums[39 * u + 13 + i] = c[i].hi, key_sums[39 * u + 26 + i] = c[i].lo ^ c[i].hi;
    }
  }
  template <int parity>
  static WALLET_INLINE void four_products(Simd* y, const Simd* s, const u64* k) {
    auto p = [&](int i, int j) { return clmul<parity>(s[i], splat(k[j])); };
    Simd m = p(0, 0), a = m ^ p(1, 1), b = m ^ p(2, 2), low = p(3, 3), high = p(6, 6);
    y[0] = xor3(a, low, p(4, 4)) ^ p(9, 9), y[6] = xor3(b, low, p(5, 5)) ^ p(9, 10);
    y[12] = xor3(a, high, p(7, 7)) ^ p(9, 11), y[18] = xor3(b, high, p(8, 8)) ^ p(9, 12);
  }
  // Salts cells u .. u + n - 1, n <= 8.
  WALLET_INLINE void add_salt(Simd* cells, const Simd (*salt)[10], int u, int n) const {
    Split shift[8];
    for (int first = 0; first < n; first += 4) {
      SplitSum sum[4];
      Simd* y = &sum[0].l0;
      const u64* k = key_sums + 39 * (u + first);
      four_products<0>(y, salt[0], k), four_products<0x11>(y + 1, salt[0], k), four_products<0>(y + 2, salt[1], k + 13);
      four_products<0x11>(y + 3, salt[1], k + 13), four_products<0>(y + 4, salt[2], k + 26), four_products<0x11>(y + 5, salt[2], k + 26);
      UNROLL for (int i = 0; i < 4; i++) shift[first + i] = sum[i].reduce();
    }
    cell_inverse.add_images(reinterpret_cast<Split*>(cells), shift, n);
  }
  // The matrices of three levels of butterflies, k + 2 down to k, from point s on; base[j] holds those of the cosets' own offsets at level j.
  static WALLET_INLINE void twiddles(Matrix (*m)[4], int k, int s, const Matrix (*base)[4]) {
    for (int j = 0; j < 7; j++) {
      int up = j < 1 ? 2 : j < 3 ? 1 : 0, t = (s >> (k + up)) + 2 * (j - (j < 1 ? 0 : j < 3 ? 1 : 3));
      UNROLL for (int i = 0; i < 4; i++) m[j][i] = base[k + up][i] ^ spread(symbol_matrices().low[t][i]);
    }
  }
  // Part is a vector, or in the shuffle back end the share of it that fits a register; part names which.
  template <int side>
  static WALLET_INLINE void add_part(Part* a, const Part* b, const Matrix* m, int part) {
    a[0] = xor3(a[0], affine_side<side>(b[0], m[0], part), affine_side<side>(b[1], m[1], part));
    a[1] = xor3(a[1], affine_side<side>(b[0], m[2], part), affine_side<side>(b[1], m[3], part));
  }
  template <int side>
  static WALLET_INLINE void butterflies(Part (*x)[2], const Matrix (*m)[4], int part) {
    auto butterfly = [&](Part* a, Part* b, const Matrix* t) WALLET_LAMBDA { add_part<side>(a, b, t, part), b[0] ^= a[0], b[1] ^= a[1]; };
    UNROLL for (int j = 0; j < 4; j++) butterfly(x[j], x[j + 4], m[0]);
    UNROLL for (int j = 0; j < 4; j++) butterfly(x[j / 2 * 4 + j % 2], x[j / 2 * 4 + j % 2 + 2], m[1 + j / 2]);
    UNROLL for (int j = 0; j < 4; j++) butterfly(x[2 * j], x[2 * j + 1], m[3 + j]);
  }
  template <int side>
  static WALLET_INLINE void radix8_cell(Simd* p, size_t step, const Matrix (*m)[4]) {
    for (int part = 0; part < PARTS; part++) {
      Part x[8][2];
      UNROLL for (int j = 0; j < 8; j++) x[j][0] = part_of(p + j * step, part), x[j][1] = part_of(p + j * step + 1, part);
      butterflies<side>(x, m, part);
      UNROLL for (int j = 0; j < 8; j++) part_of(p + j * step, part) = x[j][0], part_of(p + j * step + 1, part) = x[j][1];
    }
  }
  // These levels on the 8 << k points from s on, in a[COSET][count]; count is a multiple of 4.
  static void radix8(Simd* a, int count, int k, int s, const Matrix (*base)[4]) {
    Matrix m[7][4];
    Simd* p = a + size_t(s) * count;
    twiddles(m, k, s, base);
    for (size_t i = 0, step = size_t(count) << k; i < step; i += 4) radix8_cell<0>(p + i, step, m), radix8_cell<1>(p + i + 2, step, m);
  }
  template <int side>
  WALLET_INLINE void enter_cell(Simd* a, int count, int w, int s, const Matrix (*chunk)[4], const Matrix (*m)[4]) const {
    const u64* lo = row(w) + s;
    auto at = [&](int h, int n) WALLET_LAMBDA { return splat_side<side>(lo + h * stride + n, lo + (h + 2) * stride + n); };
    for (int part = 0; part < PARTS; part++) {
      Part x[8][2];
      UNROLL for (int j = 0; j < 8; j++) x[j][0] = at(0, 64 * j), x[j][1] = at(1, 64 * j);
      for (int q = 1, left = std::max(length(w / 2), length(w / 2 + 1)) - s - COSET; left > 0; q++, left -= COSET) {
        UNROLL for (int j = 0; j < 8; j++)
          if (64 * j < left) {
            Part y[2] = {at(0, COSET * q + 64 * j), at(1, COSET * q + 64 * j)};
            add_part<side>(x[j], y, chunk[q], part);
          }
      }
      butterflies<side>(x, m, part);
      UNROLL for (int j = 0; j < 8; j++) part_of(a + 64 * j * count, part) = x[j][0], part_of(a + 64 * j * count + 1, part) = x[j][1];
    }
  }
  // Reduces the rows from w0 on to the cosets, where X_(512 q) is the constant of chunk[q], and runs the top three levels.
  void enter(Simd* a, int w0, int count, const Matrix (*chunk)[4], const Matrix (*base)[4]) const {
    Matrix m[7][4];
    twiddles(m, 6, 0, base);
    for (int s = 0; s < 64; s++)
      for (int w = 0; w < count; w += 4) enter_cell<0>(a + s * count + w, count, w0 + w, s, chunk, m), enter_cell<1>(a + s * count + w + 2, count, w0 + w, s, chunk, m);
  }
  // Eight cosets of 512 points, one a lane: encode, salt and hash the columns one block of the hash at a time.
  void commit_group(int g, Simd* space) {
    Simd *values = space, *salts = values + COSET * SLICE, *digest = salts + COSET * SALT;
    Matrix base[9][4];
    Buffer<Matrix[4]> chunk(chunks);
    u32 t[8];
    for (int k = 0; k < 9; k++) {
      for (int e = 0; e < 8; e++) t[e] = COSET * (8 * g + e) >> k;
      symbol_matrices().lanes(base[k], t);
    }
    for (int q = 1; q < chunks; q++) {
      for (int e = 0; e < 8; e++) {
        F x(1);
        for (int bits = q; bits; bits &= bits - 1) x *= point((8 * g + e) >> __builtin_ctz(bits));
        t[e] = symbol_of(x);
      }
      symbol_matrices().lanes(chunk[q], t);
    }
    Simd start = vec_of([&](int e) { return COSET * (8 * g + e); });
    for (int i = 0, calls = COSET * SALT / Draws::WORDS; i < calls; i++) {
      Simd x[25];
      draws.call(x, Kind::SALT, vec_of([&](int e) { return calls * (8 * g + e) + i; }));
      memcpy(salts + Draws::WORDS * i, x, Draws::WORDS * 64);
    }
    for (int j = 0, w0 = 0; j < f.column_calls(); j++) {
      int count = std::min(j ? SLICE : 20 - SALT, width - w0), pitch = (count + 3) / 4 * 4;
      enter(values, w0, pitch, chunk, base);
      for (int s = 0; s < COSET; s++) {
        if (s % 64 == 0) radix8(values, pitch, 3, s, base);
        if (s % 8 == 0) radix8(values, pitch, 0, s, base);
        Simd salt[3][10], *data = values + s * pitch, t = start | splat(tag(COLUMN + 16 * f.domain, j, s));
        for (int w = 0; w < pitch; w += 4) unmix(data[w], data[w + 2]), unmix(data[w + 1], data[w + 3]);
        for (int w = 0; w < count && 8 * g < kept; w++) {
          u64* to = first_columns + (size_t(s) * width + w0 + w) * kept + 8 * g;
          kept < 8 ? memcpy(to, data + w, 32) : memcpy(to, data + w, 64);
        }
        prepare_salt(salt, salts + SALT * s);
        if (count == SLICE) {
          add_salt(data, salt, w0 / 2, 8);
          keccak8_digest(digest + 4 * s, data, data + 4, data + 8, data + 12, &t, digest + 4 * s);
          continue;
        }
        Simd block[20], *cells = block + (j ? 4 : SALT);
        memcpy(block, j ? digest + 4 * s : salts + SALT * s, 64 * (cells - block)), memcpy(cells, data, 64 * count);
        add_salt(cells, salt, w0 / 2, count / 2);
        std::fill(cells + count, block + 20, zero());
        keccak8_digest(block, block + 4, block + 8, block + 12, block + 16, &t, digest + 4 * s);
      }
      w0 += count;
    }
    for (int h = 0; h <= inner_levels(); h++) {
      int n = COSET >> 2 * h;
      for (int i = 0; h && i < n; i++) hash_node(digest + 4 * i, digest + 16 * i, h, vec_of([&](int e) { return n * (8 * g + e) + i; }));
      for (int i = 0; i < n; i += 2) {
        Simd x[8];
        memcpy(x, digest + 4 * i, 512);
        transpose_words(x);
        for (int e = 0; e < 8; e++) store(level[h] + 4 * (n * (8 * g + e) + i), x[e]);
      }
    }
  }
};
}  // namespace wallet
