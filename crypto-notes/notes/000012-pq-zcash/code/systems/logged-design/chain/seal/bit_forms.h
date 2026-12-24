// bit_forms.h: kernels for sums of field elements selected by bits, inverses of bit matrices, Hankel products and transforms on four lanes.
#pragma once
#include "rows.h"
namespace seal {
using Vec4 = std::vector<F4>;
/// Byte k of eight elements, last first, as quadword k of lo (k < 8) or of hi; then each quadword transposed by the unit vectors in order.
inline void byteBlocks(const F* v, F4 order, F4& lo, F4& hi) {
  static const auto index = [] { std::array<u8, 64> t; for (int k = 0; k < 8; k++) for (int i = 0; i < 8; i++) t[8 * k + 7 - i] = 16 * i + k; return t; }();
  F4 ix = _mm512_loadu_si512(index.data()), a = load4(v), b = load4(v + 4);
  lo = _mm512_gf2p8affine_epi64_epi8(order, _mm512_permutex2var_epi8(a, ix, b), 0);
  hi = _mm512_gf2p8affine_epi64_epi8(order, _mm512_permutex2var_epi8(a, _mm512_add_epi8(ix, _mm512_set1_epi8(8)), b), 0);
}
/// The form v -> (sum over j of bit b of v_j times u_j), b < 128, for n elements u (n a multiple of 16).
struct BitForm {
  std::vector<u64> m;   // an 8 x 8 matrix for each eight elements and each byte
  BitForm(const F* u, size_t n) : m(2 * n) {
    for (size_t j = 0; j < n; j += 8) { F4 lo, hi; byteBlocks(u + j, _mm512_set1_epi64(0x0102040810204080), lo, hi); _mm512_storeu_si512(&m[2 * j], lo); _mm512_storeu_si512(&m[2 * j + 8], hi); }
  }
  /// The bits of v, laid out for apply.
  static Vec4 bits(const F* v, size_t n) { Vec4 t(n / 4); for (size_t j = 0; j < n; j += 8) byteBlocks(v + j, _mm512_set1_epi64(0x8040201008040201), t[j / 8], t[n / 8 + j / 8]); return t; }
  void apply(const Vec4& t, F* out) const {
    size_t n = t.size() / 2;
    for (int h = 0; h < 2; h++) {
      F4 a[16];
      #pragma GCC unroll 16
      for (int o = 0; o < 16; o++) a[o] = _mm512_setzero_si512();
      for (size_t j = 0; j < n; j += 2) {
        F4 x = t[n * h + j], y = t[n * h + j + 1]; const u64* p = &m[16 * j];
        #pragma GCC unroll 16
        for (int o = 0; o < 16; o++) a[o] = _mm512_ternarylogic_epi64(a[o], _mm512_gf2p8affine_epi64_epi8(x, _mm512_set1_epi64(p[o]), 0), _mm512_gf2p8affine_epi64_epi8(y, _mm512_set1_epi64(p[16 + o]), 0), 0x96);
      }
      // a[o] holds byte o of 64 elements: a transposition in two steps
      F4 b[16];
      for (int o = 0; o < 16; o += 2) b[o / 2] = _mm512_unpacklo_epi8(a[o], a[o + 1]), b[8 + o / 2] = _mm512_unpackhi_epi8(a[o], a[o + 1]);
      alignas(64) u16 s[16][32]; for (int o = 0; o < 16; o++) _mm512_storeu_si512(s[o], b[o]);
      u16* w = (u16*)(out + 64 * h);
      for (int e = 0; e < 64; e++) for (int k = 0; k < 8; k++) w[8 * e + k] = s[8 * (e / 8 % 2) + k][8 * (e / 16) + e % 8];
    }
  }
};
/// An F2-linear map on many elements, eight at a time.
struct Map {
  F4 m[32];
  explicit Map(const F* images) {
    BitForm f(images, 128); alignas(64) u64 t[8];
    for (int h = 0; h < 2; h++) for (int s = 0; s < 8; s++) for (int g = 0; g < 2; g++) { for (int q = 0; q < 8; q++) t[q] = f.m[16 * (8 * h + (q + s) % 8) + 8 * g + q]; m[16 * h + 2 * s + g] = _mm512_load_si512(t); }
  }
  /// out may be in; n is a multiple of 8
  void operator()(const void* in, F* out, size_t n) const {
    static const auto index = [] { std::array<u8, 192> t; for (int i = 0; i < 64; i++) t[i] = 16 * (i % 8) + i / 8, t[64 + i] = i % 16 / 8 * 64 + 8 * (i % 8) + i / 16, t[128 + i] = t[64 + i] + 4; return t; }();
    F4 gather = _mm512_loadu_si512(&index[0]), high = _mm512_add_epi8(gather, _mm512_set1_epi8(8)), back0 = _mm512_loadu_si512(&index[64]), back1 = _mm512_loadu_si512(&index[128]);
    for (size_t i = 0; i < n; i += 8) {
      F4 a = load4((const F*)in + i), b = load4((const F*)in + i + 4), x = _mm512_permutex2var_epi8(a, gather, b), y = _mm512_permutex2var_epi8(a, high, b);
      F4 l = _mm512_setzero_si512(), h = l; const F4 turn = _mm512_setr_epi64(1, 2, 3, 4, 5, 6, 7, 0);
      #pragma GCC unroll 8
      for (int s = 0; s < 8; s++) {
        l = _mm512_ternarylogic_epi64(l, _mm512_gf2p8affine_epi64_epi8(x, m[2 * s], 0), _mm512_gf2p8affine_epi64_epi8(y, m[16 + 2 * s], 0), 0x96);
        h = _mm512_ternarylogic_epi64(h, _mm512_gf2p8affine_epi64_epi8(x, m[2 * s + 1], 0), _mm512_gf2p8affine_epi64_epi8(y, m[17 + 2 * s], 0), 0x96);
        if (s < 7) x = _mm512_maskz_permutexvar_epi64(0xff, turn, x), y = _mm512_maskz_permutexvar_epi64(0xff, turn, y);
      }
      store4(out + i, _mm512_permutex2var_epi8(l, back0, h)); store4(out + i + 4, _mm512_permutex2var_epi8(l, back1, h));
    }
  }
};
inline const Map phiMany(ZE.data()), phiInvMany(ZI.data());
/// Products by a fixed element t: with t x^64 at hand they take five carry-less products.
struct Times4 {
  F4 t, u;
  explicit Times4(F4 t, F4 u) : t(t), u(u) {}
  F4 operator()(F4 a) const {
    F4 lo = add4(_mm512_clmulepi64_epi128(a, t, 0x00), _mm512_clmulepi64_epi128(a, u, 0x01)), hi = add4(_mm512_clmulepi64_epi128(a, t, 0x10), _mm512_clmulepi64_epi128(a, u, 0x11));
    return _mm512_ternarylogic_epi64(lo, _mm512_bslli_epi128(hi, 8), _mm512_clmulepi64_epi128(hi, _mm512_set1_epi64(0x87), 0x01), 0x96);
  }
};
/// Sums of products with three carry-less products a term; halfSum(a) has the sum of the halves of a.
inline F4 halfSum(F4 a) { return add4(a, _mm512_shuffle_epi32(a, _MM_PERM_BADC)); }
struct Sum3 {
  F4 l = _mm512_setzero_si512(), m = l, h = l;
  void add(F4 a, F4 ha, F4 b, F4 hb) { l = add4(l, _mm512_clmulepi64_epi128(a, b, 0)); h = add4(h, _mm512_clmulepi64_epi128(a, b, 0x11)); m = add4(m, _mm512_clmulepi64_epi128(ha, hb, 0)); }
  F4 lanes() const { Sum4 s; s.l = l; s.h = h; s.m = _mm512_ternarylogic_epi64(m, l, h, 0x96); return s.lanes(); }
};
/// o_k = the set of rows of a that add up to x^k; false if a is singular.
inline bool invertRows(const F* a, F* o) {
  alignas(64) u64 w[4][128]; u64 free[2] = {~0ULL, ~0ULL}; u8 pivot[128];
  for (int i = 0; i < 128; i++) w[0][i] = a[i].lo(), w[1][i] = a[i].hi(), w[2][i] = i < 64 ? 1ULL << i : 0, w[3][i] = i < 64 ? 0 : 1ULL << (i - 64);
  for (int k = 0; k < 128; k++) {
    F4 bit = _mm512_set1_epi64(1ULL << k % 64); u8 m[16]; u64 has[2];
    for (int i = 0; i < 16; i++) m[i] = _mm512_test_epi64_mask(_mm512_load_si512(&w[k / 64][8 * i]), bit);
    memcpy(has, m, 16); u64 c0 = has[0] & free[0], c1 = has[1] & free[1]; if (!(c0 | c1)) return false;
    int p = c0 ? __builtin_ctzll(c0) : 64 + __builtin_ctzll(c1); pivot[k] = p; free[p / 64] ^= 1ULL << p % 64; m[p / 8] ^= 1 << p % 8;
    for (int c = k / 64; c < 4; c++) { F4 x = _mm512_set1_epi64(w[c][p]); for (int i = 0; i < 16; i++) { F4 y = _mm512_load_si512(&w[c][8 * i]); _mm512_storeu_si512(&w[c][8 * i], _mm512_mask_xor_epi64(y, m[i], y, x)); } }
  }
  for (int k = 0; k < 128; k++) o[k] = F(w[2][pivot[k]], w[3][pivot[k]]);
  return true;
}
/// out_s = sum over b < n of a_b h_(b + s), s < n, by three products of half the size down to 16
inline void hankel(const F4* h, const F4* a, u32 n, F4* out) {
  if (n == 16) {
    F4 ha[16], hh[31]; for (int b = 0; b < 16; b++) ha[b] = halfSum(a[b]);
    for (int i = 0; i < 31; i++) hh[i] = halfSum(h[i]);
    for (int s = 0; s < 16; s++) { Sum3 t; for (int b = 0; b < 16; b++) t.add(a[b], ha[b], h[b + s], hh[b + s]); out[s] = t.lanes(); }
    return;
  }
  u32 m = n / 2; F4 c[64], g[128], p[64];
  for (u32 i = 0; i < m; i++) c[i] = add4(a[i], a[m + i]);
  hankel(h + m, c, m, p);
  for (u32 k = 0; k < 2; k++) { for (u32 i = 0; i < n - 1; i++) g[i] = add4(h[k * m + i], h[k * m + m + i]); hankel(g, a + k * m, m, out + k * m); for (u32 i = 0; i < m; i++) out[k * m + i] = add4(out[k * m + i], p[i]); }
}
inline const Vec WT = [] { Vec t(65536); for (u32 i = 1; i < 65536; i++) t[i] = t[i & (i - 1)] + WC[__builtin_ctz(i)]; return t; }();
inline const Vec WT64 = [] { Vec t = WT; for (auto& x : t) x *= F::x(64); return t; }();
inline F4 cosetShift(const Vec& W, const u32* coset, int n, int k) { F t[4]; for (int l = 0; l < 4; l++) t[l] = W[coset[l] << n >> k]; return load4(t); }
/// From coordinates on the X_j, j < 2^n, to values at the points wt(2^n c + i), with c = coset[l] in lane l, and back. Coordinates from len on are 0.
inline void transform(F4* a, int n, const u32* coset, u32 len) {
  for (int k = n; k--;) {
    u32 h = 1u << k; F4 shift = cosetShift(WT, coset, n, k), shift64 = cosetShift(WT64, coset, n, k);
    for (u32 o = 0; o < 1u << n; o += 2 * h) {
      Times4 t(add4(shift, spread4(WT[o >> k])), add4(shift64, spread4(WT64[o >> k]))); u32 live = std::min(h, len > h ? len - h : 0), i = o;
      for (; i < o + live; i++) { F4 x = add4(a[i], t(a[i + h])); a[i] = x; a[i + h] = add4(x, a[i + h]); }
      for (; i < o + h; i++) a[i + h] = a[i];
    }
    len = std::min(len, h);
  }
}
inline void transformBack(F4* a, int n, const u32* coset) {
  for (int k = 0; k < n; k++) {
    u32 h = 1u << k; F4 shift = cosetShift(WT, coset, n, k), shift64 = cosetShift(WT64, coset, n, k);
    for (u32 o = 0; o < 1u << n; o += 2 * h) { Times4 t(add4(shift, spread4(WT[o >> k])), add4(shift64, spread4(WT64[o >> k]))); for (u32 i = o; i < o + h; i++) { F4 y = add4(a[i], a[i + h]); a[i + h] = y; a[i] = add4(a[i], t(y)); } }
  }
}
/// The values at wt(0), .., wt(count - 1) of the polynomial with len <= 2^n coordinates p; count is a multiple of 2^(n + 2).
inline Vec valuesAt(const F* p, u32 len, int n, u32 count) {
  Vec o(count); Vec4 a(size_t(1) << n);
  for (u32 c = 0; c < count >> n; c += 4) {
    u32 coset[4] = {c, c + 1, c + 2, c + 3}; for (u32 i = 0; i < 1u << n; i++) a[i] = i < len ? spread4(p[i]) : _mm512_setzero_si512();
    transform(a.data(), n, coset, len); for (u32 i = 0; i < 1u << n; i++) for (u32 l = 0; l < 4; l++) o[(c + l << n) + i] = ((F*)&a[i])[l];
  }
  return o;
}
/// The polynomial with n coordinates p at x.
inline F valueAt(const F* p, u32 n, F x) { Vec lo = Xt(x, 1, 5), hi = Xt(sb(x, 5), 1, lg((n + 31) / 32)); F r; for (u32 k = 0; k < n; k += 32) r += hi[k / 32] * dot(p + k, lo.data(), std::min(32u, n - k)); return r; }
}
