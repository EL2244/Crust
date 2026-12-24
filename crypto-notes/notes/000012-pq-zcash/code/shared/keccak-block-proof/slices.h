// slices.h: kernels on bit-sliced Keccak states (AVX-512 with GFNI and VBMI).
// A sliced lane is a register whose byte z holds bit z of that lane for eight slots.
#pragma once
#include "field.h"
#include "portable.h"
namespace block {
using namespace seal;
using V = __m512i;
#define UNROLL _Pragma("GCC unroll 32")
inline V vload(const void* p) { return _mm512_loadu_si512(p); }
inline void vstore(void* p, V a) { _mm512_storeu_si512(p, a); }
inline V xor2(V a, V b) { return _mm512_xor_si512(a, b); }
inline V xor3(V a, V b, V c) { return _mm512_ternarylogic_epi64(a, b, c, 0x96); }
inline V chi(V a, V b, V c) { return _mm512_ternarylogic_epi64(a, b, c, 0xd2); }   // a + (1 + b) c
inline V permute(V index, V a) { return _mm512_permutexvar_epi8(index, a); }
/// One 8 x 8 matrix on every byte.
#ifndef BLOCK_PORTABLE
template <int c> inline V affine(V x, const ByteMap* m) {
  V r; asm("vgf2p8affineqb $0,%c3(%2)%{1to8%},%1,%0" : "=v"(r) : "v"(x), "r"(m), "i"(8 * c), "m"(*(const u64(*)[16])m)); return r;
}
/// In each group of eight bytes, bit k of byte i becomes bit 7 - i of byte k.
inline V transposeBits(V a) { return _mm512_gf2p8affine_epi64_epi8(_mm512_set1_epi64(0x8040201008040201), a, 0); }
#else
template <int c> BLOCK_INLINE V affine(V x, const ByteMap* m) { return mapBytes(x, m[c]); }
BLOCK_INLINE __v8du exchange(__v8du word, unsigned long long mask, int s) { __v8du d = (word >> s ^ word) & mask; return word ^ d ^ d << s; }  // the bits under mask with those s places higher
BLOCK_INLINE V transposeBits(V x) { __v8du a = (__v8du)_mm512_shuffle_epi8(x, _mm512_set4_epi32(0x08090a0b, 0x0c0d0e0f, 0x00010203, 0x04050607));
  return V(exchange(exchange(exchange(a, 0x00aa00aa00aa00aa, 7), 0x0000cccc0000cccc, 14), 0xf0f0f0f0, 28));
}
#endif
template <class Fn> V byteIndex(Fn f) { alignas(64) u8 b[64]; for (int i = 0; i < 64; i++) b[i] = f(i); return vload(b); }
struct Indices {
  V slice = byteIndex([](int i) { return 8 * (7 - i % 8) + i / 8; }), order = byteIndex([](int i) { return 4 * (i % 16) + i / 16; });
  V low = byteIndex([](int i) { return 16 * (7 - i % 8) + i / 8; }), high = byteIndex([](int i) { return 16 * (7 - i % 8) + 8 + i / 8; });
  V rot[64], rc[12];
  Indices() {
    for (int r = 0; r < 64; r++) rot[r] = byteIndex([&](int i) { return (i - r) & 63; });
    for (int r = 0; r < 12; r++) rc[r] = byteIndex([&](int i) { return (RC[r] >> i) & 1 ? 255 : 0; });
  }
};
inline const Indices IX;
/// From the lanes of eight slots to a sliced lane.
inline V slice(V a) { return transposeBits(permute(IX.slice, a)); }
/// The 16 matrices that take a byte to the sum of w_s over its set bits s: matrix c gives byte c.
#ifndef BLOCK_PORTABLE
inline void matrices(const F* w, ByteMap* m) {
  V a = vload(w), b = vload(w + 4), sel = _mm512_set1_epi64(0x0102040810204080);
  vstore(m, _mm512_gf2p8affine_epi64_epi8(sel, _mm512_permutex2var_epi8(a, IX.low, b), 0));
  vstore(m + 8, _mm512_gf2p8affine_epi64_epi8(sel, _mm512_permutex2var_epi8(a, IX.high, b), 0));
}
/// Byte z goes to byte z + r.
BLOCK_INLINE V rotate(V a, int r) { return permute(IX.rot[r], a); }
#else
/// Transposes 16 x 16 bytes in each half of the registers; register k goes to out[step k].
BLOCK_INLINE void transposeBytes(__m256i* a, __m256i* out, int step) {
  __m256i b[16];
  UNROLL for (int i = 0; i < 8; i++) b[i] = _mm256_unpacklo_epi8(a[2 * i], a[2 * i + 1]), b[8 + i] = _mm256_unpackhi_epi8(a[2 * i], a[2 * i + 1]);
  UNROLL for (int i = 0; i < 8; i++) { int h = i / 4 * 8, j = i % 4; a[h + j] = _mm256_unpacklo_epi16(b[2 * i], b[2 * i + 1]), a[h + 4 + j] = _mm256_unpackhi_epi16(b[2 * i], b[2 * i + 1]); }
  UNROLL for (int i = 0; i < 8; i++) { int h = i / 2 * 4, j = i % 2; b[h + j] = _mm256_unpacklo_epi32(a[2 * i], a[2 * i + 1]), b[h + 2 + j] = _mm256_unpackhi_epi32(a[2 * i], a[2 * i + 1]); }
  UNROLL for (int i = 0; i < 8; i++) out[step * 2 * i] = _mm256_unpacklo_epi64(b[2 * i], b[2 * i + 1]), out[step * (2 * i + 1)] = _mm256_unpackhi_epi64(b[2 * i], b[2 * i + 1]);
}
inline void matrices(const F* w, ByteMap* m) {
  __m256i a[16] = {};
  UNROLL for (int k = 0; k < 4; k++) UNROLL for (int i = 0; i < 1 << k; i++) a[(1 << k) + i] = a[i] ^ _mm256_set_m128i(w[4 + k].v, w[k].v);
  transposeBytes(a, (__m256i*)m, 1);
}
BLOCK_INLINE V rotate(V a, int r) {
  int s = (64 - r) % 64, q = s / 16; __m256i lo = w2LO(a), hi = w2HI(a), p[4] = {lo, _mm256_permute2x128_si256(lo, hi, 0x21), hi, _mm256_permute2x128_si256(hi, lo, 0x21)};
  return w2CT(_mm256_alignr_epi8(p[(q + 1) % 4], p[q], s % 16), _mm256_alignr_epi8(p[(q + 3) % 4], p[(q + 2) % 4], s % 16));
}
#endif
/// acc_c += the images of x0 and x1 under matrices m0_c and m1_c
template <int c = 0> __attribute__((always_inline)) inline void weigh(V* acc, V x0, const ByteMap* m0, V x1, const ByteMap* m1) {
  acc[c] = xor3(acc[c], affine<c>(x0, m0), affine<c>(x1, m1)); if constexpr (c < 15) weigh<c + 1>(acc, x0, m0, x1, m1);
}
#ifdef BLOCK_PORTABLE
/// acc_c += the images of x_0, .., x_(n-1) under the maps m[16 i + c]. The halves of the bytes are split once, and each sum stays in registers.
template <int n, bool add = true, class Fn> BLOCK_INLINE void weighAll(V* acc, Fn x, const ByteMap* m) {
  __m256i half[n][4]; const __m256i f = _mm256_set1_epi8(15);
  UNROLL for (int i = 0; i < n; i++) { V v = x(i); half[i][0] = w2LO(v) & f; half[i][1] = _mm256_srli_epi16(w2LO(v), 4) & f; half[i][2] = w2HI(v) & f; half[i][3] = _mm256_srli_epi16(w2HI(v), 4) & f; }
  __asm__ volatile("" :: "r"(half) : "memory");
  for (int c = 0; c < 16; c++) {
    __m256i *o = (__m256i*)(acc + c), z = {}, s[4] = {add ? o[0] : z, z, add ? o[1] : z, z};
    UNROLL for (int i = 0; i < n; i++) {
      __m256i lo = _mm256_broadcastsi128_si256(*(const __m128i*)m[16 * i + c].low), hi = _mm256_broadcastsi128_si256(*(const __m128i*)m[16 * i + c].high);
      s[0] ^= _mm256_shuffle_epi8(lo, half[i][0]); s[1] ^= _mm256_shuffle_epi8(hi, half[i][1]); s[2] ^= _mm256_shuffle_epi8(lo, half[i][2]); s[3] ^= _mm256_shuffle_epi8(hi, half[i][3]);
      __asm__("" : "+x"(s[0]), "+x"(s[1]), "+x"(s[2]), "+x"(s[3]));   // keeps the order of the sums
    }
    o[0] = s[0] ^ s[1]; o[1] = s[2] ^ s[3];
  }
}
#endif
/// Register c holds byte c of 64 elements. Afterward register k holds elements k, 16 + k, 32 + k and 48 + k.
/// unsliceThree stops a step earlier: registers 2 k and 2 k + 1 of b hold the low and the high words of elements 2 k, 2 k + 1, 16 + 2 k, ..
__attribute__((always_inline)) inline void unsliceThree(V* a, V* b) {
  UNROLL for (int i = 0; i < 8; i++) b[i] = _mm512_unpacklo_epi8(a[2 * i], a[2 * i + 1]), b[8 + i] = _mm512_unpackhi_epi8(a[2 * i], a[2 * i + 1]);
  UNROLL for (int i = 0; i < 8; i++) { int h = i / 4 * 8, j = i % 4; a[h + j] = _mm512_unpacklo_epi16(b[2 * i], b[2 * i + 1]), a[h + 4 + j] = _mm512_unpackhi_epi16(b[2 * i], b[2 * i + 1]); }
  UNROLL for (int i = 0; i < 8; i++) { int h = i / 2 * 4, j = i % 2; b[h + j] = _mm512_unpacklo_epi32(a[2 * i], a[2 * i + 1]), b[h + 2 + j] = _mm512_unpackhi_epi32(a[2 * i], a[2 * i + 1]); }
}
inline void unsliceRaw(V* a) {
#ifdef BLOCK_PORTABLE
  for (int h = 0; h < 2; h++) { __m256i t[16], *p = (__m256i*)a + h; UNROLL for (int c = 0; c < 16; c++) t[c] = p[2 * c]; transposeBytes(t, p, 2); }
  return;
#endif
  V b[16]; unsliceThree(a, b);
  UNROLL for (int i = 0; i < 8; i++) a[2 * i] = _mm512_unpacklo_epi64(b[2 * i], b[2 * i + 1]), a[2 * i + 1] = _mm512_unpackhi_epi64(b[2 * i], b[2 * i + 1]);
}
/// The 64 elements in order.
inline void unslice(const V* acc, F* out) {
#ifndef BLOCK_PORTABLE
  V a[16]; UNROLL for (int c = 0; c < 16; c++) a[c] = permute(IX.order, acc[c]);
  unsliceRaw(a); UNROLL for (int k = 0; k < 16; k++) vstore(out + 4 * k, a[k]);
#else
  V a[16]; UNROLL for (int c = 0; c < 16; c++) a[c] = acc[c];
  unsliceRaw(a); UNROLL for (int k = 0; k < 64; k++) out[k] = ((const F*)a)[4 * (k % 16) + k / 16];
#endif
}
/// Transposes 8 x 8 words of 64 bits.
inline void transposeWords(V* a) {
  V b[8], c[8];
  UNROLL for (int i = 0; i < 8; i += 2) b[i] = _mm512_unpacklo_epi64(a[i], a[i + 1]), b[i + 1] = _mm512_unpackhi_epi64(a[i], a[i + 1]);
  UNROLL for (int i = 0; i < 4; i++) { int j = i / 2 * 4 + i % 2; c[j] = _mm512_shuffle_i64x2(b[j], b[j + 2], 0x88), c[j + 2] = _mm512_shuffle_i64x2(b[j], b[j + 2], 0xdd); }
  UNROLL for (int i = 0; i < 4; i++) a[i] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0x88), a[i + 4] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0xdd);
}
constexpr int RHO[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
constexpr int source(int j) { return (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5); }   // lane j of L S comes from this lane of S
/// L on the lanes of eight slots.
inline void linear8(const V* a, V* b) {
  V c[5], d[5];
  UNROLL for (int x = 0; x < 5; x++) c[x] = xor3(xor3(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20]);
  UNROLL for (int x = 0; x < 5; x++) d[x] = _mm512_rol_epi64(c[(x + 1) % 5], 1);
  UNROLL for (int j = 0; j < 25; j++) { int i = source(j); b[j] = _mm512_rolv_epi64(xor3(a[i], c[(i + 4) % 5], d[i % 5]), _mm512_set1_epi64(RHO[i])); }
}
inline void chi25(const V* b, V* a) { UNROLL for (int j = 0; j < 25; j++) a[j] = chi(b[j], b[j / 5 * 5 + (j + 1) % 5], b[j / 5 * 5 + (j + 2) % 5]); }
/// Keccak-p[1600, 12] on eight slots. theta gets L S of the last round.
inline void keccak8(V* a, V* theta) {
  for (int r = 0; r < 12; r++) { linear8(a, theta); chi25(theta, a); a[0] = xor2(a[0], _mm512_set1_epi64(RC[r])); }
}
/// From the sliced state L S of round r to that of round r - 1. Row y is at p + y * stride.
inline void undoRound(V* p, size_t stride, int r) {
  V a[25], c[5], c0[5], d[5];
  UNROLL for (int j = 0; j < 25; j++) { int i = source(j); V t = p[j / 5 * stride + j % 5]; a[i] = RHO[i] ? rotate(t, 64 - RHO[i]) : t; }
  UNROLL for (int x = 0; x < 5; x++) c0[x] = c[x] = xor3(xor3(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20]);
  // On the parities theta is 1 + x + x^4 z, of order 192, and its inverse is the product of its powers 1, 2, 4, .., 32 and 128.
  UNROLL for (int i = 0; i < 7; i++) {
    int s = i < 6 ? (1 << i) % 5 : 3;
    UNROLL for (int x = 0; x < 5; x++) d[x] = xor3(c[x], c[(x + 5 - s) % 5], i < 6 ? rotate(c[(x + s) % 5], 1 << i) : c[(x + s) % 5]);
    UNROLL for (int x = 0; x < 5; x++) c[x] = d[x];
  }
  UNROLL for (int i = 0; i < 25; i++) a[i] = xor3(a[i], c[i % 5], c0[i % 5]);
  a[0] = xor2(a[0], IX.rc[r - 1]);
  UNROLL for (int y = 0; y < 5; y++) {
    V *e = a + 5 * y, *o = p + y * stride, t = chi(e[0], e[1], e[2]), o3 = chi(e[3], e[4], t), o1 = chi(e[1], e[2], o3), o4 = chi(e[4], e[0], o1), o2 = chi(e[2], e[3], o4);
    o[0] = chi(e[0], e[1], o2); o[1] = o1; o[2] = o2; o[3] = o3; o[4] = o4;
  }
}
/// Memory for large tables.
template <class T> struct Big {
  T* p = nullptr; size_t n = 0;
  Big() {} explicit Big(size_t n) { reset(n); }
  Big(Big&& o) : p(o.p), n(o.n) { o.p = nullptr; o.n = 0; }
  Big& operator=(Big&& o) { std::swap(p, o.p); std::swap(n, o.n); return *this; }
  ~Big() { reset(0); }
  void reset(size_t m);   // zero filled
  T& operator[](size_t i) const { return p[i]; }
};
}
#include <sys/mman.h>
#include <new>
template <class T> void block::Big<T>::reset(size_t m) {
  if (p) munmap(p, n * sizeof(T) + 4096);
  p = nullptr; n = m; if (!m) return;
  void* q = mmap(0, n * sizeof(T) + 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (q == MAP_FAILED) throw std::bad_alloc();
  madvise(q, n * sizeof(T), MADV_HUGEPAGE); p = (T*)q;
}
