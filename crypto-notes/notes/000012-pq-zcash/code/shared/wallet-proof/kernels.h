// kernels.h: the prover's inner loops on field elements, linear maps and tables of bits.
#pragma once
#include "simd.h"

namespace wallet {
// ---- Arrays of field elements, four to a vector. Lengths are multiples of 4 unless said otherwise.
struct Wide {  // an unreduced sum of products
  Simd l = zero(), m = zero(), h = zero();
  WALLET_INLINE void add(Simd x, Simd y) { l ^= clmul<0>(x, y), h ^= clmul<0x11>(x, y), m = xor3(m, clmul<1>(x, y), clmul<0x10>(x, y)); }
  WALLET_INLINE Simd reduce() const {
    const Simd p = splat(u64(0x87));
    Simd t = m ^ clmul<1>(h, p);
    return xor3(l, low_to_high(t), clmul<0>(h ^ high_to_low(t), p));
  }
};
WALLET_INLINE Simd mul4(Simd x, Simd y) { Wide w; w.add(x, y); return w.reduce(); }
WALLET_INLINE F sum4(Simd a) {
  const u64* q = words(&a);
  return F(q[0] ^ q[2] ^ q[4] ^ q[6], q[1] ^ q[3] ^ q[5] ^ q[7]);
}
inline F dot(const F* a, const F* b, size_t n) {  // any n
  Wide w;
  for (size_t i = 0; i + 4 <= n; i += 4) w.add(load(a + i), load(b + i));
  F r = sum4(w.reduce());
  for (size_t i = n / 4 * 4; i < n; i++) r += a[i] * b[i];
  return r;
}
inline void add_scaled(F* out, const F& c, const F* a, size_t n) {  // any n
  Simd x = splat(c);
  size_t i = 0;
  for (; i + 4 <= n; i += 4) store(out + i, load(out + i) ^ mul4(x, load(a + i)));
  for (; i < n; i++) out[i] += c * a[i];
}
inline void multiply(F* out, const F* a, const F* b, size_t n) {
  for (size_t i = 0; i < n; i += 4) store(out + i, mul4(load(a + i), load(b + i)));
}
inline void square_all(F* a, size_t n) {
  for (size_t i = 0; i < n; i += 4) {
    Simd x = load(a + i);
    Wide w;
    w.l = clmul<0>(x, x), w.h = clmul<0x11>(x, x);
    store(a + i, w.reduce());
  }
}
// out[i] = first * product over the set bits b of i of high[b], over the clear bits of low[b]; low = null means 1.
inline void tensor_table(F* out, const F& first, const F* low, const F* high, int bits) {
  out[0] = first;
  for (int b = 0; b < bits; b++) {
    size_t s = size_t(1) << b;
    std::fill(out + s, out + 2 * s, F());
    add_scaled(out + s, high[b], out, s);
    if (low) add_scaled(out, low[b] + F(1), out, s);
  }
}
inline void eq_table(F* out, const F* r, int bits) {  // eq(r, i), low bit first
  out[0] = F(1);
  for (int b = 0; b < bits; b++) {
    size_t s = size_t(1) << b;
    std::fill(out + s, out + 2 * s, F());
    add_scaled(out + s, r[b], out, s);
    for (size_t i = 0; i < s; i++) out[i] += out[s + i];
  }
}
// out[i] = sum_d c[d] in[d n + i], d < m; out may be in.
inline void fold_digit(F* out, const F* in, const F* c, int m, size_t n) {
  if (n % 4) {
    for (size_t i = 0; i < n; i++) {
      F s;
      for (int d = 0; d < m; d++) s += c[d] * in[d * n + i];
      out[i] = s;
    }
    return;
  }
  for (size_t i = 0; i < n; i += 4) {
    Wide w;
    for (int d = 0; d < m; d++) w.add(splat(c[d]), load(in + d * n + i));
    store(out + i, w.reduce());
  }
}
// The additive transform on the first 2^bits points, in the basis X_n.
inline void transform(F* a, int bits) {
  for (int k = bits; k--;)
    for (size_t s = 0, h = size_t(1) << k; s < size_t(1) << bits; s += 2 * h) {
      add_scaled(a + s, point(s >> k), a + s + h, h);
      for (size_t i = s; i < s + h; i++) a[i + h] += a[i];
    }
}
inline void inverse_transform(F* a, int bits) {
  for (int k = 0; k < bits; k++)
    for (size_t s = 0, h = size_t(1) << k; s < size_t(1) << bits; s += 2 * h) {
      for (size_t i = s; i < s + h; i++) a[i + h] += a[i];
      add_scaled(a + s, point(s >> k), a + s + h, h);
    }
}

// ---- Eight field elements, low words and high words apart.
struct Split {
  Simd lo, hi;
};
struct SplitSum {
  Simd l0 = zero(), l1 = zero(), h0 = zero(), h1 = zero(), m0 = zero(), m1 = zero();
  WALLET_INLINE void add(Simd al, Simd ah, Simd am, Simd bl, Simd bh, Simd bm) {  // am = al ^ ah, bm = bl ^ bh
    l0 ^= clmul<0>(al, bl), l1 ^= clmul<0x11>(al, bl), h0 ^= clmul<0>(ah, bh), h1 ^= clmul<0x11>(ah, bh);
    m0 ^= clmul<0>(am, bm), m1 ^= clmul<0x11>(am, bm);
  }
  WALLET_INLINE Split reduce() const {
    Simd a = xor3(m0, l0, h0), b = xor3(m1, l1, h1), w3 = unpack_high(h0, h1);
    Simd w2 = xor3(xor3(unpack_low(h0, h1), unpack_high(a, b), shift_right<63>(w3)), shift_right<62>(w3), shift_right<57>(w3));
    return {xor3(xor3(unpack_low(l0, l1), w2, shift_left<1>(w2)), shift_left<2>(w2), shift_left<7>(w2)),
            xor3(xor3(unpack_high(l0, l1), unpack_low(a, b), w3), shift_in<1>(w3, w2) ^ shift_in<2>(w3, w2), shift_in<7>(w3, w2))};
  }
};
WALLET_INLINE Split load_split(const F* a) { return {deinterleave<0>(load(a), load(a + 4)), deinterleave<1>(load(a), load(a + 4))}; }
WALLET_INLINE void store_split(F* a, Split s) { store(a, interleave<0>(s.lo, s.hi)), store(a + 4, interleave<1>(s.lo, s.hi)); }
// Eight products in K: even and odd hold the unreduced products of the even and the odd words.
WALLET_INLINE Simd k_reduce8(Simd even, Simd odd) {
  Simd l = unpack_low(even, odd), h = unpack_high(even, odd);
  h = xor3(h, shift_right<60>(h), shift_right<61>(h));  // a product has 127 bits
  return xor3(xor3(l, h, shift_left<1>(h)), shift_left<3>(h), shift_left<4>(h));
}
WALLET_INLINE Simd k_mul8(Simd a, Simd b) { return k_reduce8(clmul<0>(a, b), clmul<0x11>(a, b)); }

// ---- Linear maps over GF(2).
// The map that sends bit b of a byte to c[b]: word o of lo (hi) belongs to byte o (8 + o) of the image.
struct Matrices {
  Matrix lo, hi;
};
WALLET_INLINE Split byte_columns(const F* c) {
  alignas(64) F reversed[8];
  for (int b = 0; b < 8; b++) reversed[b] = c[7 - b];
  Split s = load_split(reversed);
  return {transpose_bytes(s.lo), transpose_bytes(s.hi)};
}
WALLET_INLINE Matrices byte_matrices(const F* c) {
  Split s = byte_columns(c);
  return {from_columns(s.lo), from_columns(s.hi)};
}
// A map from up to 16 bytes to F, applied to eight arguments at once.
struct ByteMap {
  Matrices m[16];
  ByteMap() = default;
  ByteMap(const F* image, int bytes) { for (int y = 0; y < bytes; y++) m[y] = byte_matrices(image + 8 * y); }
  explicit ByteMap(const LinearMap& map) : ByteMap(map.image.data(), 16) {}
  // Adds the images of eight words, read as bytes first..first + 7 of the arguments. The sum is kept transposed.
  WALLET_INLINE void add(Split& sum, Simd x, int first) const {
    alignas(64) u64 plane[8];
    store(plane, transpose_bytes(x));
    add_planes(sum, plane, first);
  }
  WALLET_INLINE void add_planes(Split& sum, const u64* plane, int first) const {  // plane[y] holds byte y of each word
    UNROLL for (int y = 0; y < 8; y += 2) {
      Simd a = splat(plane[y]), b = splat(plane[y + 1]);
      sum.lo = xor3(sum.lo, affine(a, m[first + y].lo), affine(b, m[first + y + 1].lo));
      sum.hi = xor3(sum.hi, affine(a, m[first + y].hi), affine(b, m[first + y + 1].hi));
    }
  }
  // Adds the images of n <= 8 groups of eight arguments.
  WALLET_INLINE void add_images(Split* out, const Split* x, int n) const {
#ifdef WALLET_SHUFFLE
    Simd planes[16], image[16];
    UNROLL for (int i = 0; i < 8; i++) planes[i] = transpose_bytes(x[i].lo), planes[8 + i] = transpose_bytes(x[i].hi);
    transpose_words(planes), transpose_words(planes + 8);
    fold_planes(image, planes, 16, [](int y) { return y; }, &m->lo);
    transpose_words(image), transpose_words(image + 8);
    for (int i = 0; i < n; i++) out[i].lo ^= transpose_bytes(image[i]), out[i].hi ^= transpose_bytes(image[8 + i]);
#else
    alignas(64) u64 plane[8][16];
    for (int i = 0; i < n; i++) store(plane[i], transpose_bytes(x[i].lo)), store(plane[i] + 8, transpose_bytes(x[i].hi));
    for (int i = 0; i < n; i++) {
      Split s{zero(), zero()};
      add_planes(s, plane[i], 0), add_planes(s, plane[i] + 8, 8);
      out[i].lo ^= transpose_bytes(s.lo), out[i].hi ^= transpose_bytes(s.hi);
    }
#endif
  }
  static WALLET_INLINE Split finish(Split sum) { return {transpose_bytes(sum.lo), transpose_bytes(sum.hi)}; }
  WALLET_INLINE Split operator()(Split x) const {
    Split s{zero(), zero()};
    add(s, x.lo, 0), add(s, x.hi, 8);
    return finish(s);
  }
  void apply(F* out, const F* in, size_t n) const {  // n a multiple of 8
    for (size_t i = 0; i < n; i += 64) {
      Split x[8] = {}, y[8] = {};
      int groups = std::min<size_t>(8, (n - i) / 8);
      for (int g = 0; g < groups; g++) x[g] = load_split(in + i + 8 * g);
      add_images(y, x, groups);
      for (int g = 0; g < groups; g++) store_split(out + i + 8 * g, y[g]);
    }
  }
  void apply_words(F* out, const u64* in, size_t n) const {
    for (size_t i = 0; i < n; i += 8) {
      Split s{zero(), zero()};
      add(s, load(in + i), 0);
      store_split(out + i, finish(s));
    }
  }
};

// ---- Tables of bits, indexed by an instance I = low + 64 high and a position. An octet is eight values of high.
// Sliced form: one vector a position; bit low of word e belongs to high = 8 octet + e.
// Byte form: for one high and 64 positions, eight vectors a; byte p holds the bits of low = 8 a .. 8 a + 7.
// Row form: for one low and 64 positions, one vector; bit i of byte e of word j belongs to high = 8 octet + e and position 8 j + 7 - i.

// Transposes, in each of the eight words, the 64 x 64 matrix of bits held by a[0..63].
inline void transpose_64(Simd* a) {
  auto stage = [&]<int s>(u64 mask) {
    Simd m = splat(mask);
    for (int i = 0; i < 64; i++)
      if (!(i & s)) {
        Simd t = (shift_right<s>(a[i]) ^ a[i + s]) & m;
        a[i] ^= shift_left<s>(t), a[i + s] ^= t;
      }
  };
  stage.template operator()<32>(0x00000000ffffffff), stage.template operator()<16>(0x0000ffff0000ffff), stage.template operator()<8>(0x00ff00ff00ff00ff);
  stage.template operator()<4>(0x0f0f0f0f0f0f0f0f), stage.template operator()<2>(0x3333333333333333), stage.template operator()<1>(0x5555555555555555);
}
// out[8 e + a] for e < 8, from 64 sliced vectors.
inline void sliced_to_bytes(Simd* out, const Simd* sliced) {
  Simd z[8][8];
  for (int j = 0; j < 8; j++) {
    Simd t[8];
    UNROLL for (int c = 0; c < 8; c++) t[c] = sliced[8 * j + c];
    transpose_words(t);
    UNROLL for (int e = 0; e < 8; e++) z[e][j] = transpose_bytes(t[e]);
  }
  for (int e = 0; e < 8; e++) {
    transpose_words(z[e]);
    UNROLL for (int a = 0; a < 8; a++) out[8 * e + a] = z[e][a];
  }
}
inline void bytes_to_rows(Simd* out, const Simd* bytes) {
  for (int a = 0; a < 8; a++) {
    Simd t[8];
    UNROLL for (int e = 0; e < 8; e++) t[e] = transpose_bytes(transpose_bits(bytes[8 * e + a]));
    transpose_words(t);
    UNROLL for (int b = 0; b < 8; b++) out[8 * a + b] = transpose_bytes(t[b]);
  }
}
// The 16 matrices that weigh a vector in row form by weight[0..63].
inline void row_matrices(Matrix* out, const F* weight) {
  Simd columns[16];
  for (int j = 0; j < 8; j++) {
    F c[8];
    for (int i = 0; i < 8; i++) c[i] = weight[8 * j + 7 - i];
    Split s = byte_columns(c);
    columns[j] = s.lo, columns[8 + j] = s.hi;
  }
  transpose_words(columns), transpose_words(columns + 8);
  for (int o = 0; o < 16; o++) out[o] = from_columns(columns[o]);
}
WALLET_INLINE Simd add_words(const Simd* t) {  // word o of the result is the XOR of the words of t[o]
  Simd s[4];
  UNROLL for (int i = 0; i < 4; i++) s[i] = unpack_low(t[2 * i], t[2 * i + 1]) ^ unpack_high(t[2 * i], t[2 * i + 1]);
  Simd y = even_lanes(s[0], s[1]) ^ odd_lanes(s[0], s[1]), z = even_lanes(s[2], s[3]) ^ odd_lanes(s[2], s[3]);
  return even_lanes(y, z) ^ odd_lanes(y, z);
}
// out[g] += the weighted sums, for eight values of high, of the bits of x[g * stride + k * step], k < count, under matrices[16 k ..].
inline void weigh_rows(Split* out, const Simd* x, int groups, size_t stride, size_t step, int count, const Matrix* matrices) {
#ifdef WALLET_SHUFFLE
  for (int g = 0; g < groups; g += 2) {
    Simd sums[4];
    weigh_two_groups(sums, x + g * stride, x + std::min(g + 1, groups - 1) * stride, step, count, matrices);
    for (int i = 0; i < 2 && g + i < groups; i++) out[g + i].lo ^= transpose_bytes(sums[2 * i]), out[g + i].hi ^= transpose_bytes(sums[2 * i + 1]);
  }
#else
  for (int half = 0; half < 2; half++)
    for (int g = 0; g < groups; g += 3) {
      const Simd *p = x + g * stride, *q = g + 1 < groups ? p + stride : p, *r = g + 2 < groups ? q + stride : p, *m = matrices + 8 * half;
      Simd a[8], b[8], c[8];
      UNROLL for (int o = 0; o < 8; o++) a[o] = b[o] = c[o] = zero();
      for (int k = 0; k < count; k++, m += 16, p += step, q += step, r += step) {
        Simd u = *p, v = *q, w = *r;
        UNROLL for (int o = 0; o < 8; o++) {
          Simd y = m[o];
          a[o] ^= affine(u, y), b[o] ^= affine(v, y), c[o] ^= affine(w, y);
        }
      }
      (half ? out[g].hi : out[g].lo) ^= transpose_bytes(add_words(a));
      if (g + 1 < groups) (half ? out[g + 1].hi : out[g + 1].lo) ^= transpose_bytes(add_words(b));
      if (g + 2 < groups) (half ? out[g + 2].hi : out[g + 2].lo) ^= transpose_bytes(add_words(c));
    }
#endif
}
// out[p] = sum over i < count of the bits of byte p of x[offset(i)], under matrices[i]; count is even.
template <class Offset>
inline void fold_bytes(F* out, const Simd* x, int count, Offset offset, const Matrices* matrices) {
  Simd c[16];
#ifdef WALLET_SHUFFLE
  fold_planes(c, x, count, offset, &matrices->lo);
#else
  UNROLL for (int o = 0; o < 16; o++) c[o] = zero();
  for (int i = 0; i < count; i += 2) {
    Simd u = x[offset(i)], v = x[offset(i + 1)];
    const u64 *m = words(&matrices[i].lo), *n = words(&matrices[i + 1].lo);
    UNROLL for (int o = 0; o < 16; o++) c[o] = xor3(c[o], affine(u, m[o]), affine(v, n[o]));
  }
#endif
  transpose_words(c), transpose_words(c + 8);
  UNROLL for (int j = 0; j < 8; j++) store_split(out + 8 * j, {transpose_bytes(c[j]), transpose_bytes(c[8 + j])});
}
// A multilinear function has the values x[0..2n); its values where the top variable is 0, 1 or infinity (digit 2). The last are written to space.
template <int n>
WALLET_INLINE const Simd* restrict_top(const Simd* x, int digit, Simd* space) {
  if (digit < 2) return x + n * digit;
  UNROLL for (int i = 0; i < n; i++) space[i] = x[i] ^ x[n + i];
  return space;
}
// The products of two functions of two variables at the nine points x + 3 y.
WALLET_INLINE void nine_products(Simd* out, size_t stride, const Simd* a, const Simd* b) {
  Simd p[9] = {a[0], a[1], a[0] ^ a[1], a[2], a[3], a[2] ^ a[3]}, q[9] = {b[0], b[1], b[0] ^ b[1], b[2], b[3], b[2] ^ b[3]};
  UNROLL for (int i = 0; i < 3; i++) p[6 + i] = p[i] ^ p[3 + i], q[6 + i] = q[i] ^ q[3 + i];
  UNROLL for (int i = 0; i < 9; i++) out[i * stride] = p[i] & q[i];
}
// Rank over GF(2) of n elements (public).
inline int rank(std::vector<F> a) {
  int r = 0;
  for (size_t i = 0; i < a.size() && r < 128; i++) {
    if (a[i].zero()) continue;
    r++;
    F pivot = a[i];
    u64 lo = pivot.lo & -pivot.lo, hi = lo ? 0 : pivot.hi & -pivot.hi;
    for (size_t k = i + 1; k < a.size(); k++) {
      u64 m = -u64(((a[k].lo & lo) | (a[k].hi & hi)) != 0);
      a[k].lo ^= pivot.lo & m, a[k].hi ^= pivot.hi & m;
    }
  }
  return r;
}
}  // namespace wallet
