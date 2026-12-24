// leaf_kernels.h: SHA-256, transforms on vectors of symbols, inverses and Keccak's linear layer, for the proofs of a payment.
#pragma once
#include "base.h"
#define INLINE inline __attribute__((always_inline))

// ---------------------------------------------------------------- SHA-256
static const u32 SHA_K[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
struct Sha256 {
  u32 h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
  u64 blocks = 0;
  __attribute__((noinline)) void block(const void* p) {
    _mm256_zeroupper();      // the SHA instructions are slow while the upper halves of the vector registers are in use
    const __m128i swap = _mm_set_epi64x(0x0c0d0e0f08090a0bULL, 0x0405060700010203ULL);
    __m128i s0 = _mm_shuffle_epi32(_mm_unpacklo_epi64(kload(h + 4), kload(h)), 0xB1), s1 = _mm_shuffle_epi32(_mm_unpackhi_epi64(kload(h + 4), kload(h)), 0xB1);      // f e b a and h g d c
    __m128i a = s0, b = s1, m[4];
    UN for (int i = 0; i < 16; i++) {
      if (i < 4) m[i] = _mm_shuffle_epi8(kload((const u8*)p + 16 * i), swap);
      else m[i & 3] = _mm_sha256msg2_epu32(_mm_add_epi32(_mm_sha256msg1_epu32(m[i & 3], m[(i + 1) & 3]), _mm_alignr_epi8(m[(i + 3) & 3], m[(i + 2) & 3], 4)), m[(i + 3) & 3]);
      __m128i w = _mm_add_epi32(m[i & 3], kload(SHA_K + 4 * i));
      s1 = _mm_sha256rnds2_epu32(s1, s0, w); s0 = _mm_sha256rnds2_epu32(s0, s1, _mm_shuffle_epi32(w, 0x0E));
    }
    s0 = _mm_shuffle_epi32(_mm_add_epi32(s0, a), 0xB1); s1 = _mm_shuffle_epi32(_mm_add_epi32(s1, b), 0xB1);
    kstore(h, _mm_unpackhi_epi64(s0, s1)); kstore(h + 4, _mm_unpacklo_epi64(s0, s1)); blocks++;
  }
  void fill(const void* p, size_t n) { const u8* q = (const u8*)p; for (; n >= 64; n -= 64, q += 64) block(q); if (n) { u8 t[64] = {}; memcpy(t, q, n); block(t); } }      // with zeros up to a whole block
  void finish(void* out32) { u8 t[64] = {0x80}; u64 bits = __builtin_bswap64(512 * blocks); memcpy(t + 56, &bits, 8); block(t); u32 o[8]; for (int i = 0; i < 8; i++) o[i] = __builtin_bswap32(h[i]); memcpy(out32, o, 32); }
};
// One block on sixteen states. Same: the block is the same for all, and wk holds its 64 words with the constants added
template <bool Same> inline void sha_block16(V* h, V* w, const u32* wk = 0) {
  V s[8]; UN for (int i = 0; i < 8; i++) s[i] = h[i];
  auto add = [](V a, V b) { return _mm512_add_epi32(a, b); };
  _Pragma("GCC unroll 64") for (int i = 0; i < 64; i++) {
    if (!Same && i >= 16) { V a = w[(i + 1) & 15], b = w[(i + 14) & 15];
      w[i & 15] = add(add(w[i & 15], vx3(_mm512_ror_epi32(a, 7), _mm512_ror_epi32(a, 18), _mm512_srli_epi32(a, 3))), add(w[(i + 9) & 15], vx3(_mm512_ror_epi32(b, 17), _mm512_ror_epi32(b, 19), _mm512_srli_epi32(b, 10)))); }
    V &a = s[(64 - i) & 7], &b = s[(65 - i) & 7], &c = s[(66 - i) & 7], &d = s[(67 - i) & 7], &e = s[(68 - i) & 7], &f = s[(69 - i) & 7], &g = s[(70 - i) & 7], &x = s[(71 - i) & 7];
    V t = add(add(x, vx3(_mm512_ror_epi32(e, 6), _mm512_ror_epi32(e, 11), _mm512_ror_epi32(e, 25))), add(_mm512_ternarylogic_epi32(e, f, g, 0xca), _mm512_set1_epi32(Same ? wk[i] : SHA_K[i])));
    if (!Same) t = add(t, w[i & 15]);
    d = add(d, t); x = add(t, add(vx3(_mm512_ror_epi32(a, 2), _mm512_ror_epi32(a, 13), _mm512_ror_epi32(a, 22)), _mm512_ternarylogic_epi32(a, b, c, 0xe8)));
  }
  UN for (int i = 0; i < 8; i++) h[i] = add(h[i], s[i]);
}

inline void sha_padding_words(u64 blocks, u32* wk) { u32 w[64] = {0x80000000}; w[15] = 512 * blocks; auto r = [](u32 x, int n) { return x >> n | x << (32 - n); };
  for (int i = 16; i < 64; i++) w[i] = w[i - 16] + (r(w[i - 15], 7) ^ r(w[i - 15], 18) ^ w[i - 15] >> 3) + w[i - 7] + (r(w[i - 2], 17) ^ r(w[i - 2], 19) ^ w[i - 2] >> 10);
  for (int i = 0; i < 64; i++) wk[i] = w[i] + SHA_K[i]; }

// ---------------------------------------------------------------- transforms on pairs of planes (64 symbols at each place)
// Coefficients on X_I to values at the points base .. base + 2^m - 1, or back
inline void pair_fft(V* a, int m, int base, bool inverse) {
  for (int j = 0; j < m; j++) { int k = inverse ? j : m - 1 - j;
    for (int s = 0; s < 1 << m; s += 2 << k) { int q = (base + s) >> (k + 1); BM t = TW[q];
      for (V *x = a + 2 * s, *y = x + (2 << k), *e = y; x < e; x += 2, y += 2) { V l = x[0], h = x[1], c = y[0], d = y[1];
        if (inverse) c = vx(c, l), d = vx(d, h);
        if (q < 128) l = vx(l, af(c, t.a)), h = vx(h, af(d, t.a)); else bma(c, d, t, l, h);
        if (!inverse) c = vx(c, l), d = vx(d, h);
        x[0] = l; x[1] = h; y[0] = c; y[1] = d; } } }
}
// Values at the n points from base on to n coefficients. scratch: 2n vectors
inline void pair_interpolate(V* a, int n, int base, V* scratch) {
  int k = 31 - __builtin_clz(n), h = 1 << k, r = n - h, j = k; pair_fft(a, k, base, true); if (!r) return;
  V* t = scratch; memcpy(t, a, 128 * h);
  for (; j && r <= 1 << (j - 1);) { j--; BM m = TW[(base + h) >> (j + 1)]; for (int i = 0; i < 2 << j; i += 2) bma(t[(2 << j) + i], t[(2 << j) + i + 1], m, t[i], t[i + 1]); }
  pair_fft(t, j, base + h, false);
  V* b = a + 2 * h; for (int i = 0; i < 2 * r; i++) b[i] = vx(b[i], t[i]);
  pair_interpolate(b, r, base + h, scratch);
  BM m = TW[base >> (k + 1)]; for (int i = 0; i < 2 * r; i += 2) bma(b[i], b[i + 1], m, a[i], a[i + 1]);
}
// Coefficients on X^I to coefficients on X_I and back, for n a power of two. An entry is w values of T.
template <class T> inline void quarters(T* a, size_t n, size_t s, bool back) {
  for (size_t b = 0, q = s / 4; b < n; b += s) { T *x = a + b + q, *y = x + q, *z = y + q;
    if (back) for (size_t i = 0; i < q; i++) x[i] ^= y[i], y[i] ^= z[i]; else for (size_t i = 0; i < q; i++) y[i] ^= z[i], x[i] ^= y[i]; }
}
template <class T> inline void to_graded(T* a, int n, int w = 1) { for (int l = 1; 4 * l <= n; l *= 2) for (int s = n; s >= 4 * l; s /= 2) quarters(a, (size_t)n * w, (size_t)s * w, false); }
template <class T> inline void to_monomial(T* a, int n, int w = 1) { for (int l = n / 4; l >= 1; l /= 2) for (int s = 4 * l; s <= n; s *= 2) quarters(a, (size_t)n * w, (size_t)s * w, true); }

// ---------------------------------------------------------------- inverses
template <int N> AI void tower_inverse(const V* a, V* o) {
  if constexpr (N == 1) o[0] = _mm512_gf2p8affineinv_epi64_epi8(a[0], _mm512_set1_epi64(0x0102040810204080ULL), 0);
  else { constexpr int h = N / 2; V c[h], t[h], n[h], i[h];      // (a0 + a1 y)(c + a1 y) = a0 c + a1^2, with c = a0 + a1 g and y^2 = g y + 1
    mulb<h>(a + h, t); UN for (int k = 0; k < h; k++) c[k] = vx(a[k], t[k]);
    mul<h>(a, c, n); mul<h>(a + h, a + h, t); UN for (int k = 0; k < h; k++) n[k] = vx(n[k], t[k]);
    tower_inverse<h>(n, i); mul<h>(a + h, i, t); mul<h>(c, i, o); UN for (int k = 0; k < h; k++) o[h + k] = t[k]; }
}
NI void kinv(const KV* a, KV* o) { tower_inverse<16>(a->p, o->p); }
inline K fast_inv(K a) { KV x, y; kb(a, &x); kinv(&x, &y); return kget(&y, 0); }
static KV UNIT[2];      // beta_0 .. beta_127
// The inverse of an invertible F2-linear map, from and to the images of the beta_i: elimination on all 128 images at once, a byte of pivots at a time
NI void invert_images(const KV* im, KV* out) {
  V x[32], y[32]; for (int p = 0; p < 16; p++) x[p] = im[0].p[p], y[p] = im[1].p[p], x[16 + p] = UNIT[0].p[p], y[16 + p] = UNIT[1].p[p];
  const V identity = _mm512_set1_epi64(0x0102040810204080ULL); alignas(64) u8 pivot[128]; u64 free0 = ~0ULL, free1 = ~0ULL;
  for (int p = 0; p < 16; p++) { V u = x[p], v = y[p], c = ZV, d = ZV; u64 chosen = 0;
    for (int i = 0; i < 8; i++) { V b = _mm512_set1_epi8(1 << i); u64 m = _mm512_test_epi8_mask(u, b), n = _mm512_test_epi8_mask(v, b);
      int k = m & free0 ? __builtin_ctzll(m & free0) : 64 + __builtin_ctzll((n & free1) | 1ULL << 63);
      u64 o = 1ULL << (k & 63), o0 = k < 64 ? o : 0, o1 = o ^ o0; free0 &= ~o0; free1 &= ~o1; pivot[8 * p + i] = k; chosen = chosen << 8 | k;
      V j = _mm512_set1_epi8(k), s = permb2(u, j, v), t = vx(permb2(c, j, d), b), M = _mm512_movm_epi8(m & ~o0), N = _mm512_movm_epi8(n & ~o1);
      u = _mm512_ternarylogic_epi64(u, M, s, 0x78); v = _mm512_ternarylogic_epi64(v, N, s, 0x78); c = _mm512_ternarylogic_epi64(c, M, t, 0x78); d = _mm512_ternarylogic_epi64(d, N, t, 0x78); }
    V j = _mm512_set1_epi64(chosen);
    for (int q = p + 1; q < 32; q++) { V m = GA(identity, permb2(x[q], j, y[q])); x[q] = vx(x[q], GA(c, m)); y[q] = vx(y[q], GA(d, m)); } }
  for (int h = 0; h < 2; h++) { V j = VL(pivot + 64 * h); for (int p = 0; p < 16; p++) out[h].p[p] = permb2(x[16 + p], j, y[16 + p]); }
}
// An F2-linear map from K to B
struct alignas(64) ToSymbol {
  u64 m[2][16];
  void set(const V* lo, const V* hi) { for (int h = 0; h < 2; h++) VS(m[0] + 8 * h, LinearMap::matrices(lo[h])), VS(m[1] + 8 * h, LinearMap::matrices(hi[h])); }      // planes of the 128 images
  INLINE void apply(const KV* y, V& lo, V& hi) const { V a = ZV, b = ZV;
    UN for (int p = 0; p < 16; p += 2) a = vx3(a, af(y->p[p], m[0][p]), af(y->p[p + 1], m[0][p + 1])), b = vx3(b, af(y->p[p], m[1][p]), af(y->p[p + 1], m[1][p + 1]));
    lo = a; hi = b; }
};
// o += a (lo, hi), 64 products of K and B
AI void mul_symbols(const KV* a, V lo, V hi, KV* o, int planes = 16) { V m = vx(lo, gm(hi, VB0));
  UN for (int i = 0; i < planes; i += 2) { V e = a->p[i], f = a->p[i + 1]; o->p[i] = vx3(o->p[i], gm(e, lo), gm(f, hi)); o->p[i + 1] = vx3(o->p[i + 1], gm(e, hi), gm(f, m)); } }
AI void split_symbols(const void* p, V& lo, V& hi) { V a = VL(p), b = VL((const u8*)p + 64); lo = permb2(a, EVEN, b); hi = permb2(a, ODD, b); }
AI void join_symbols(V lo, V hi, void* p) { VS(p, permb2(lo, ZIP_LO, hi)); VS((u8*)p + 64, permb2(lo, ZIP_HI, hi)); }
// o[u] = sum_j w_j (bit u of byte j), accumulated over calls; read gives them out
struct BitSums { V a[16] = {};
  INLINE void add(V x, const KV* w) { V t = t8(x); UN for (int q = 0; q < 16; q++) a[q] = vx(a[q], GA(t, LinearMap::matrices(w->p[q]))); }
  void read(K* o) const { alignas(16) u8 b[8][16]; for (int q = 0; q < 16; q++) { u64 s = 0; for (int i = 0; i < 8; i++) s ^= a[q][i]; for (int u = 0; u < 8; u++) b[u][q] = s >> 8 * u; } memcpy(o, b, 128); }
};

// ---------------------------------------------------------------- Keccak's linear layer L
inline void keccak_linear(const u64* a, u64* b) {
  u64 c[5]; for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
  for (int x = 0; x < 5; x++) { u64 d = c[(x + 4) % 5] ^ rol(c[(x + 1) % 5], 1); for (int y = 0; y < 5; y++) b[PIx(x, y)] = rol(a[x + 5 * y] ^ d, RHO[x + 5 * y]); }
}
inline void keccak_linear_inverse(const u64* b, u64* a) {
  u64 p[5], c[5], d[5];
  for (int x = 0; x < 5; x++) for (int y = 0; y < 5; y++) a[x + 5 * y] = rol(b[PIx(x, y)], (64 - RHO[x + 5 * y]) & 63);
  for (int x = 0; x < 5; x++) p[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
  for (int x = 0; x < 5; x++) c[x] = p[x] ^ p[(x + 2) % 5] ^ p[(x + 3) % 5];
  for (int i = 0; i < 6; i++) { for (int x = 0; x < 5; x++) d[x] = c[x] ^ c[(x + 80 - (1 << i)) % 5] ^ rol(c[(x + (1 << i)) % 5], 1 << i); memcpy(c, d, 40); }
  for (int l = 0; l < 25; l++) a[l] ^= p[l % 5] ^ c[l % 5];
}
inline void keccak_chi(const u64* b, u64* a) { for (int i = 0; i < 25; i++) a[i] = b[i] ^ (~b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]); }
AI V turn(V a, int r) { return r & 63 ? permb(ROT[r & 63], a) : a; }
// The part of the transposed inverse of theta that acts on the five column sums s
AI void parity_transposed(const V* s, V* o) {
  V c[5], d[5]; UN for (int x = 0; x < 5; x++) c[x] = vx3(s[x], s[(x + 2) % 5], s[(x + 3) % 5]);
  UN for (int i = 0; i < 6; i++) { UN for (int x = 0; x < 5; x++) d[x] = vx3(c[x], c[(x + (1 << i)) % 5], turn(c[(x + 80 - (1 << i)) % 5], 64 - (1 << i))); UN for (int x = 0; x < 5; x++) c[x] = d[x]; }
  UN for (int x = 0; x < 5; x++) o[x] = vx(c[x], s[x]);
}
// From weights w on the bits of L^-1 b to weights on the bits of b
NI void weights_through_inverse(const KV* w, KV* o) {
  for (int p = 0; p < 16; p++) { V s[5], c[5];
    UN for (int x = 0; x < 5; x++) s[x] = vx3(vx3(w[x].p[p], w[x + 5].p[p], w[x + 10].p[p]), w[x + 15].p[p], w[x + 20].p[p]);
    parity_transposed(s, c);
    UN for (int x = 0; x < 5; x++) UN for (int y = 0; y < 5; y++) o[PIx(x, y)].p[p] = turn(vx(w[x + 5 * y].p[p], c[x]), RHO[x + 5 * y]); }
}
inline void leaf_kernels_init() { base_init(); for (int i = 0; i < 128; i++) kset(UNIT + i / 64, i & 63, beta(i)); }
