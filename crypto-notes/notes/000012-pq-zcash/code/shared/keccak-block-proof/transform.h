// transform.h: the additive transform over B = GF(2^32), on many rows at once.
// A coefficient or a column is a list of groups. A group holds W elements of B as four planes of W bytes, plane t being byte t in the basis TF[0..31].
// That basis is a tower over GF(256), so a product with om(y) takes 4 byte maps for y < 2^8, 8 for y < 2^16, and 16 otherwise.
#pragma once
#include <cstdlib>
#include <sys/mman.h>
#include "calls.h"
#include "portable.h"
namespace block {
using namespace seal;

/// Zeroed memory, on large pages if it is large.
struct Buffer {
  u8* p = nullptr; size_t n = 0;
  Buffer() {}
  explicit Buffer(size_t bytes) : n((bytes + 63) & ~size_t(63)) {
    if (!n) return;
    if (n < LARGE) { p = (u8*)aligned_alloc(64, n); if (!p) throw std::bad_alloc(); memset(p, 0, n); return; }
    p = (u8*)mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) throw std::bad_alloc();
    madvise(p, n, MADV_HUGEPAGE);
  }
  Buffer(Buffer&& o) : p(o.p), n(o.n) { o.p = nullptr; o.n = 0; }
  Buffer& operator=(Buffer&& o) { std::swap(p, o.p); std::swap(n, o.n); return *this; }
  ~Buffer() { if (n >= LARGE) munmap(p, n); else free(p); }
  static constexpr size_t LARGE = 1 << 20;
};

/// The product with an element of B: entry 4 o + i maps plane i to plane o.
struct alignas(64) Mat { ByteMap m[16]; };
inline Mat matOf(F c) {
  Mat r;
  for (int i = 0; i < 4; i++) {
    u8 im[4][8];
    for (int k = 0; k < 8; k++) { u64 w = tfInv(c * TF[8 * i + k]).lo(); for (int o = 0; o < 4; o++) im[o][k] = w >> (8 * o); }
    for (int o = 0; o < 4; o++) r.m[4 * o + i] = byteMap(im[o]);
  }
  return r;
}
struct Twiddles {
  Mat t[4][256];
  Twiddles() { for (int p = 0; p < 4; p++) for (u32 i = 0; i < 256; i++) t[p][i] = matOf(om(i << (8 * p))); }
  void operator()(u32 y, Mat& o) const {
    for (size_t h = 0; h < 16; h += 64 / sizeof(ByteMap)) {
      __m512i a = _mm512_ternarylogic_epi64(_mm512_load_si512(t[0][y & 255].m + h), _mm512_load_si512(t[1][y >> 8 & 255].m + h), _mm512_load_si512(t[2][y >> 16 & 255].m + h), 0x96);
      _mm512_store_si512(o.m + h, _mm512_xor_si512(a, _mm512_load_si512(t[3][y >> 24].m + h)));
    }
  }
};
inline const Twiddles twiddle;
inline int kindOf(u32 y) { return y < 256 ? 0 : y < 65536 ? 1 : 2; }

template <int W> struct Plane;
template <> struct Plane<64> {
  using V = __m512i;
  static BLOCK_INLINE V map(V x, const ByteMap& m) { return mapBytes(x, m); }
  static BLOCK_INLINE V add3(V a, V b, V c) { return _mm512_ternarylogic_epi64(a, b, c, 0x96); }
};
template <> struct Plane<32> {
  using V = __m256i;
  static BLOCK_INLINE V map(V x, const ByteMap& m) { return mapBytes(x, m); }
  static BLOCK_INLINE V add3(V a, V b, V c) { return _mm256_ternarylogic_epi64(a, b, c, 0x96); }
};

/// Copies count entries of size bytes, stride apart, to a row, 256 bytes at a step. The transform takes these steps while it computes, which hides the wait for memory.
struct Gather {
  const u8* from = nullptr; u8* to = nullptr; size_t size = 0, stride = 0, count = 0, at = 0;
  BLOCK_INLINE void step() {
    if (!count) return;
    const u8* ahead = count > 4 ? from + 4 * stride : from;
    for (int i = 0; i < 256; i += 64) { __builtin_prefetch(ahead + at + i); _mm512_store_si512(to + i, _mm512_load_si512(from + at + i)); }
    to += 256; at += 256;
    if (at == size) at = 0, from += stride, count--;
  }
  void finish() { while (count) step(); }
};
inline thread_local Gather gather;

template <int W> struct Transform {
  using P = Plane<W>; using V = typename P::V;
  static constexpr size_t G = 4 * W;   // bytes of a group
  /// lo += c hi
  template <int K> static BLOCK_INLINE void mulAdd(V* lo, const V* hi, const ByteMap* m) {
    if (K == 0) for (int t = 0; t < 4; t++) lo[t] ^= P::map(hi[t], m[0]);
    if (K == 1) for (int t = 0; t < 4; t++) lo[t] = P::add3(lo[t], P::map(hi[t & 2], m[4 * (t & 1)]), P::map(hi[t | 1], m[4 * (t & 1) + 1]));
    if (K == 2) for (int t = 0; t < 4; t++)
      lo[t] = P::add3(P::add3(lo[t], P::map(hi[0], m[4 * t]), P::map(hi[1], m[4 * t + 1])), P::map(hi[2], m[4 * t + 2]), P::map(hi[3], m[4 * t + 3]));
  }
  template <int K> static BLOCK_INLINE void butterfly(V* lo, V* hi, const ByteMap* m) { mulAdd<K>(lo, hi, m); for (int t = 0; t < 4; t++) hi[t] ^= lo[t]; }
  static BLOCK_INLINE void get(V* x, const u8* p) { for (int t = 0; t < 4; t++) x[t] = ((const V*)p)[t]; }
  static BLOCK_INLINE void put(u8* p, const V* x) { for (int t = 0; t < 4; t++) ((V*)p)[t] = x[t]; }

  /// o = lo + c hi, on n bytes
  template <int K> static void axpyK(u8* o, const u8* lo, const u8* hi, const Mat& c, size_t n) {
    for (size_t i = 0; i < n; i += G) { V a[4], b[4]; get(a, lo + i); get(b, hi + i); mulAdd<K>(a, b, c.m); put(o + i, a); }
  }
  static void axpy(u8* o, const u8* lo, const u8* hi, u32 y, size_t n) {
    Mat c; twiddle(y, c);
    switch (kindOf(y)) { case 0: axpyK<0>(o, lo, hi, c, n); break; case 1: axpyK<1>(o, lo, hi, c, n); break; default: axpyK<2>(o, lo, hi, c, n); }
  }
  template <int K> static void oneLayer(u8* a, size_t half, u32 y) {
    Mat c; twiddle(y, c);
    for (size_t i = 0; i < half; i += G) { V x[4], z[4]; get(x, a + i); get(z, a + half + i); butterfly<K>(x, z, c.m); put(a + i, x); put(a + half + i, z); }
  }
  template <int K1, int K2> static BLOCK_INLINE void twoLayers(u8* a, size_t q, u32 y1, u32 y2) {
    Mat c1, c2, c3; twiddle(y1, c1); twiddle(y2, c2); twiddle(y2 + 2, c3); Gather g = gather;
    for (size_t i = 0; i < q; i += G) {
      g.step();
      V e0[4], e1[4], e2[4], e3[4]; get(e0, a + i); get(e2, a + 2 * q + i); butterfly<K1>(e0, e2, c1.m);
      get(e1, a + q + i); get(e3, a + 3 * q + i); butterfly<K1>(e1, e3, c1.m);
      butterfly<K2>(e0, e1, c2.m); put(a + i, e0); put(a + q + i, e1);
      butterfly<K2>(e2, e3, c3.m); put(a + 2 * q + i, e2); put(a + 3 * q + i, e3);
    }
    gather = g;
  }
  static void twoLayersAny(u8* a, size_t q, u32 y1, u32 y2) {
    switch (kindOf(y1) + kindOf(y2 + 2)) {
      case 0: twoLayers<0, 0>(a, q, y1, y2); break;
      case 1: twoLayers<0, 1>(a, q, y1, y2); break;
      case 2: twoLayers<1, 1>(a, q, y1, y2); break;
      case 3: twoLayers<1, 2>(a, q, y1, y2); break;
      default: twoLayers<2, 2>(a, q, y1, y2);
    }
  }
  /// a holds 2^b entries of size bytes. It turns coefficients into values at om(X), .., om(X + 2^b - 1), for X a multiple of 2^b. Values from end on may be left out.
  static void run(u8* a, size_t size, int b, u64 X, u64 end = ~0ULL) {
    if (b == 0 || X >= end) return;
    if (b & 1) {
      size_t half = size << (b - 1); u32 y = X >> (b - 1);
      switch (kindOf(y)) { case 0: oneLayer<0>(a, half, y); break; case 1: oneLayer<1>(a, half, y); break; default: oneLayer<2>(a, half, y); }
      run(a, size, b - 1, X, end); run(a + half, size, b - 1, X + (1ULL << (b - 1)), end);
      return;
    }
    size_t q = size << (b - 2);
    twoLayersAny(a, q, X >> (b - 1), X >> (b - 2));
    if (b == 4 && X >= 1 << 17) { for (int i = 0; i < 4; i++) twoLayers<2, 2>(a + i * q, size, (X + 4 * i) >> 1, X + 4 * i); return; }
    if (b > 2) for (int i = 0; i < 4; i++) run(a + i * q, size, b - 2, X + (u64(i) << (b - 2)), end);
  }
};
}
