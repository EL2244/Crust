// Eight elements of the wallet proof's field F at once: AVX-512 with VPCLMULQDQ where the compiler offers it, one by one otherwise.
#pragma once
#include <immintrin.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>
#include <vector>
#include "../../../shared/wallet-proof/field.h"

typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;
typedef unsigned __int128 u128;
#define INLINE inline __attribute__((always_inline))

using wallet::F;
using wallet::square;
using wallet::inv;
inline F power(F a, u128 e) {
  F r = 1;
  for (; e; e >>= 1, a = square(a))
    if (e & 1) r *= a;
  return r;
}
// eq(r, i) for i < 2^n, lowest bit first, times s
template <class E> std::vector<E> eq_table(const E* r, int n, E s) {
  std::vector<E> t(size_t(1) << n);
  t[0] = s;
  for (int b = 0; b < n; b++)
    for (size_t i = 0, h = size_t(1) << b; i < h; i++) t[h + i] = t[i] * r[b], t[i] = t[i] + t[h + i];
  return t;
}

#if defined(__AVX512F__) && defined(__VPCLMULQDQ__) && defined(__AVX512VBMI2__) && !defined(PORTABLE)
// Low halves and high halves of eight elements
struct alignas(64) F8 {
  __m512i l, h;
  static INLINE F8 all(F a) { return {_mm512_set1_epi64(a.lo), _mm512_set1_epi64(a.hi)}; }
  static INLINE F8 zero() { return {_mm512_setzero_si512(), _mm512_setzero_si512()}; }
  F get(int i) const { return F(((const u64*)&l)[i], ((const u64*)&h)[i]); }
  void set(int i, F a) { ((u64*)&l)[i] = a.lo, ((u64*)&h)[i] = a.hi; }
};
#define XOR3(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0x96)
#define CLM _mm512_clmulepi64_epi128
INLINE F8 operator+(F8 a, F8 b) { return {_mm512_xor_si512(a.l, b.l), _mm512_xor_si512(a.h, b.h)}; }
INLINE F8 operator*(F8 a, F8 b) {
  __m512i x = _mm512_xor_si512(a.l, a.h), y = _mm512_xor_si512(b.l, b.h);
  __m512i l0 = CLM(a.l, b.l, 0), l1 = CLM(a.l, b.l, 0x11), h0 = CLM(a.h, b.h, 0), h1 = CLM(a.h, b.h, 0x11);
  __m512i m0 = XOR3(CLM(x, y, 0), l0, h0), m1 = XOR3(CLM(x, y, 0x11), l1, h1);
  __m512i w3 = _mm512_unpackhi_epi64(h0, h1);
  __m512i w2 = XOR3(XOR3(_mm512_unpacklo_epi64(h0, h1), _mm512_unpackhi_epi64(m0, m1), _mm512_srli_epi64(w3, 63)),
                    _mm512_srli_epi64(w3, 62), _mm512_srli_epi64(w3, 57));
  __m512i lo = XOR3(XOR3(_mm512_unpacklo_epi64(l0, l1), w2, _mm512_slli_epi64(w2, 1)), _mm512_slli_epi64(w2, 2), _mm512_slli_epi64(w2, 7));
  __m512i hi = XOR3(XOR3(_mm512_unpackhi_epi64(l0, l1), _mm512_unpacklo_epi64(m0, m1), w3),
                    _mm512_xor_si512(_mm512_shldi_epi64(w3, w2, 1), _mm512_shldi_epi64(w3, w2, 2)), _mm512_shldi_epi64(w3, w2, 7));
  return {lo, hi};
}
// lanes of b where the mask is set, of a elsewhere
INLINE F8 select(u8 m, F8 a, F8 b) { return {_mm512_mask_mov_epi64(a.l, m, b.l), _mm512_mask_mov_epi64(a.h, m, b.h)}; }
// a + b where the mask is set
INLINE F8 add_if(u8 m, F8 a, F8 b) { return {_mm512_mask_xor_epi64(a.l, m, a.l, b.l), _mm512_mask_xor_epi64(a.h, m, a.h, b.h)}; }
// a sum of products over all lanes, reduced at the end
struct Sum8 {
  __m512i l = _mm512_setzero_si512(), m = l, h = l;
  INLINE void add(F8 a, F8 b) {
    __m512i x = _mm512_xor_si512(a.l, a.h), y = _mm512_xor_si512(b.l, b.h);
    l = XOR3(l, CLM(a.l, b.l, 0), CLM(a.l, b.l, 0x11));
    h = XOR3(h, CLM(a.h, b.h, 0), CLM(a.h, b.h, 0x11));
    m = XOR3(m, CLM(x, y, 0), CLM(x, y, 0x11));
  }
  static INLINE F element(__m128i a) { return F(a[0], a[1]); }
  static INLINE __m128i fold(__m512i a) {
    __m256i t = _mm256_xor_si256(_mm512_castsi512_si256(a), _mm512_extracti64x4_epi64(a, 1));
    return _mm_xor_si128(_mm256_castsi256_si128(t), _mm256_extracti128_si256(t, 1));
  }
  INLINE F value() const {
    __m128i a = fold(l), c = fold(h);
    return wallet::reduce(element(a), element(fold(m) ^ a ^ c), element(c));
  }
};
#else
struct alignas(64) F8 {
  F e[8];
  static INLINE F8 all(F a) { F8 r; for (auto& x : r.e) x = a; return r; }
  static INLINE F8 zero() { return F8(); }
  F get(int i) const { return e[i]; }
  void set(int i, F a) { e[i] = a; }
};
INLINE F8 operator+(const F8& a, const F8& b) { F8 r; for (int i = 0; i < 8; i++) r.e[i] = a.e[i] + b.e[i]; return r; }
INLINE F8 operator*(const F8& a, const F8& b) { F8 r; for (int i = 0; i < 8; i++) r.e[i] = a.e[i] * b.e[i]; return r; }
INLINE F8 add_if(u8 m, const F8& a, const F8& b) {
  F8 r;
  for (int i = 0; i < 8; i++) { u64 k = -u64(m >> i & 1); r.e[i] = a.e[i] + F(b.e[i].lo & k, b.e[i].hi & k); }
  return r;
}
INLINE F8 select(u8 m, const F8& a, const F8& b) { return add_if(m, a, a + b); }
struct Sum8 {
  F l, m, h;
  INLINE void add(const F8& a, const F8& b) {
    for (int i = 0; i < 8; i++) {
      const F &x = a.e[i], &y = b.e[i];
      l += wallet::clmul(x.lo, y.lo), h += wallet::clmul(x.hi, y.hi), m += wallet::clmul(x.lo ^ x.hi, y.lo ^ y.hi);
    }
  }
  INLINE F value() const { return wallet::reduce(l, m + l + h, h); }
};
#endif
INLINE F8& operator+=(F8& a, const F8& b) { return a = a + b; }

// Large tables lie in huge pages where the system grants them
template <class T> struct Huge {
  using value_type = T;
  Huge() = default;
  template <class U> Huge(const Huge<U>&) {}
  T* allocate(size_t n) {
    size_t align = n * sizeof(T) >> 20 ? 2 << 20 : 64, bytes = (n * sizeof(T) + align - 1) / align * align;
    void* p = aligned_alloc(align, bytes);
    if (align > 64) madvise(p, bytes, MADV_HUGEPAGE);
    return (T*)p;
  }
  void deallocate(T* p, size_t) { free(p); }
  friend bool operator==(const Huge&, const Huge&) { return true; }
};
template <class T> using Table = std::vector<T, Huge<T>>;
