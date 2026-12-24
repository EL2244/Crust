// simd.h: the 64-byte vector on which the prover's loops are written. All intrinsics of the prover are here and in field.h.
// There are three back ends, which give the same bytes: AVX-512 with VBMI, GFNI and VPCLMULQDQ; byte shuffles with PCLMUL on 128 or
// 256 bits (simd_shuffle.h); and plain code, which WALLET_PLAIN also selects.
#pragma once
#include "keccak.h"
#define WALLET_INLINE inline __attribute__((always_inline))
#define WALLET_LAMBDA __attribute__((always_inline))
#define UNROLL _Pragma("GCC unroll 32")

namespace wallet {
#if defined(__AVX512VBMI2__) && defined(__GFNI__) && defined(__VPCLMULQDQ__) && !defined(WALLET_PLAIN)
#define WALLET_AVX512 1
using Simd = __m512i;
WALLET_INLINE Simd zero() { return _mm512_setzero_si512(); }
WALLET_INLINE Simd load(const void* p) { return _mm512_loadu_si512(p); }
WALLET_INLINE void store(void* p, Simd a) { _mm512_storeu_si512(p, a); }
WALLET_INLINE Simd xor3(Simd a, Simd b, Simd c) { return _mm512_ternarylogic_epi64(a, b, c, 0x96); }
WALLET_INLINE Simd and_xor(Simd a, Simd b, Simd c) { return _mm512_ternarylogic_epi64(a, b, c, 0x6a); }  // (a & b) ^ c
WALLET_INLINE Simd majority(Simd a, Simd b, Simd c) { return _mm512_ternarylogic_epi64(a, b, c, 0xe8); }
WALLET_INLINE Simd splat(u64 a) { return _mm512_set1_epi64(a); }
WALLET_INLINE Simd splat(const F& a) { return _mm512_broadcast_i32x4(_mm_load_si128((const __m128i*)&a)); }
WALLET_INLINE bool is_zero(Simd a) { return !_mm512_test_epi64_mask(a, a); }
// In each word, every byte of x is multiplied by the 8 x 8 bit matrix in m: bit i of the result is the parity of (byte & byte 7 - i of m).
WALLET_INLINE Simd affine(Simd x, Simd m) {
#ifdef __clang__
  asm("" : "+v"(m));  // clang 18 miscompiles this instruction when the matrix is a broadcast from memory
#endif
  return _mm512_gf2p8affine_epi64_epi8(x, m, 0);
}
// Byte j of word i changes places with byte i of word j.
WALLET_INLINE Simd transpose_bytes(Simd x) {
  const Simd index = _mm512_set_epi64(0x3f372f271f170f07, 0x3e362e261e160e06, 0x3d352d251d150d05, 0x3c342c241c140c04, 0x3b332b231b130b03,
                                     0x3a322a221a120a02, 0x3931292119110901, 0x3830282018100800);
  return _mm512_permutexvar_epi8(index, x);
}
// In each 16-byte lane, the product of word (s & 1) of a and word (s >> 4) of b.
template <int s>
WALLET_INLINE Simd clmul(Simd a, Simd b) { return _mm512_clmulepi64_epi128(a, b, s); }
WALLET_INLINE Simd unpack_low(Simd a, Simd b) { return _mm512_unpacklo_epi64(a, b); }    // in each lane: low word of a, low word of b
WALLET_INLINE Simd unpack_high(Simd a, Simd b) { return _mm512_unpackhi_epi64(a, b); }
template <int n> WALLET_INLINE Simd shift_left(Simd a) { return _mm512_slli_epi64(a, n); }
template <int n> WALLET_INLINE Simd shift_right(Simd a) { return _mm512_srli_epi64(a, n); }
template <int n> WALLET_INLINE Simd shift_in(Simd a, Simd b) { return _mm512_shldi_epi64(a, b, n); }  // a << n | b >> (64 - n)
WALLET_INLINE Simd low_to_high(Simd a) { return _mm512_bslli_epi128(a, 8); }
WALLET_INLINE Simd high_to_low(Simd a) { return _mm512_bsrli_epi128(a, 8); }
WALLET_INLINE Simd even_lanes(Simd a, Simd b) { return _mm512_shuffle_i64x2(a, b, 0x88); }  // lanes 0, 2 of a, then 0, 2 of b
WALLET_INLINE Simd odd_lanes(Simd a, Simd b) { return _mm512_shuffle_i64x2(a, b, 0xdd); }
// Words 0..3 (half 0) or 4..7 (half 1) of a and b, interleaved.
template <int half>
WALLET_INLINE Simd interleave(Simd a, Simd b) {
  return _mm512_permutex2var_epi64(a, _mm512_setr_epi64(4 * half, 4 * half + 8, 4 * half + 1, 4 * half + 9, 4 * half + 2, 4 * half + 10, 4 * half + 3, 4 * half + 11), b);
}
template <int odd>  // the even or odd words of a, then those of b
WALLET_INLINE Simd deinterleave(Simd a, Simd b) {
  return _mm512_permutex2var_epi64(a, _mm512_setr_epi64(odd, odd + 2, odd + 4, odd + 6, odd + 8, odd + 10, odd + 12, odd + 14), b);
}
extern "C" void keccak8(Simd* state);                                                                        // keccak8.c
extern "C" void keccak8_digest(const Simd* a, const Simd* b, const Simd* c, const Simd* d, const Simd* e, const Simd* tag, Simd* out);
extern "C" int keccak8_ground(const Simd* state, const Simd* tag, u64 mask, Simd* out);
#elif defined(__SSE4_1__) && defined(__PCLMUL__) && !defined(WALLET_PLAIN)
#define WALLET_SHUFFLE 1
#include "simd_shuffle.h"
#else
struct alignas(64) Simd {
  u64 q[8];
};
#define EACH_WORD for (int i = 0; i < 8; i++)
#define EACH_LANE for (int i = 0; i < 8; i += 2)
WALLET_INLINE Simd zero() { return Simd{}; }
WALLET_INLINE Simd load(const void* p) { Simd r; memcpy(&r, p, 64); return r; }
WALLET_INLINE void store(void* p, const Simd& a) { memcpy(p, &a, 64); }
WALLET_INLINE Simd operator^(Simd a, const Simd& b) { EACH_WORD a.q[i] ^= b.q[i]; return a; }
WALLET_INLINE Simd operator&(Simd a, const Simd& b) { EACH_WORD a.q[i] &= b.q[i]; return a; }
WALLET_INLINE Simd operator|(Simd a, const Simd& b) { EACH_WORD a.q[i] |= b.q[i]; return a; }
WALLET_INLINE Simd& operator^=(Simd& a, const Simd& b) { return a = a ^ b; }
WALLET_INLINE Simd& operator|=(Simd& a, const Simd& b) { return a = a | b; }
WALLET_INLINE Simd xor3(const Simd& a, const Simd& b, const Simd& c) { return a ^ b ^ c; }
WALLET_INLINE Simd and_xor(const Simd& a, const Simd& b, const Simd& c) { return (a & b) ^ c; }
WALLET_INLINE Simd majority(const Simd& a, const Simd& b, const Simd& c) { return (a & b) | (c & (a | b)); }
WALLET_INLINE Simd splat(u64 a) { Simd r; EACH_WORD r.q[i] = a; return r; }
WALLET_INLINE Simd splat(const F& a) { Simd r; EACH_LANE r.q[i] = a.lo, r.q[i + 1] = a.hi; return r; }
WALLET_INLINE bool is_zero(const Simd& a) { u64 z = 0; EACH_WORD z |= a.q[i]; return !z; }
WALLET_INLINE Simd affine(const Simd& x, const Simd& m) {
  const u64 ones = 0x0101010101010101;
  Simd r{};
  for (int b = 0; b < 8; b++) EACH_WORD {
      u64 t = x.q[i] & (m.q[i] >> 8 * (7 - b) & 255) * ones;
      t ^= t >> 4, t ^= t >> 2, t ^= t >> 1;
      r.q[i] |= (t & ones) << b;
    }
  return r;
}
WALLET_INLINE Simd transpose_bytes(const Simd& x) {
  Simd r;
  for (int i = 0; i < 64; i++) ((u8*)&r)[i] = ((const u8*)&x)[i % 8 * 8 + i / 8];
  return r;
}
template <int s>
WALLET_INLINE Simd clmul(const Simd& a, const Simd& b) {
  Simd r;
  EACH_LANE { F z = clmul(a.q[i + (s & 1)], b.q[i + (s >> 4)]); r.q[i] = z.lo, r.q[i + 1] = z.hi; }
  return r;
}
WALLET_INLINE Simd unpack_low(const Simd& a, const Simd& b) { Simd r; EACH_LANE r.q[i] = a.q[i], r.q[i + 1] = b.q[i]; return r; }
WALLET_INLINE Simd unpack_high(const Simd& a, const Simd& b) { Simd r; EACH_LANE r.q[i] = a.q[i + 1], r.q[i + 1] = b.q[i + 1]; return r; }
template <int n> WALLET_INLINE Simd shift_left(Simd a) { EACH_WORD a.q[i] <<= n; return a; }
template <int n> WALLET_INLINE Simd shift_right(Simd a) { EACH_WORD a.q[i] >>= n; return a; }
template <int n> WALLET_INLINE Simd shift_in(Simd a, const Simd& b) { EACH_WORD a.q[i] = a.q[i] << n | b.q[i] >> (64 - n); return a; }
WALLET_INLINE Simd low_to_high(const Simd& a) { Simd r; EACH_LANE r.q[i] = 0, r.q[i + 1] = a.q[i]; return r; }
WALLET_INLINE Simd high_to_low(const Simd& a) { Simd r; EACH_LANE r.q[i] = a.q[i + 1], r.q[i + 1] = 0; return r; }
WALLET_INLINE Simd even_lanes(const Simd& a, const Simd& b) { return Simd{{a.q[0], a.q[1], a.q[4], a.q[5], b.q[0], b.q[1], b.q[4], b.q[5]}}; }
WALLET_INLINE Simd odd_lanes(const Simd& a, const Simd& b) { return Simd{{a.q[2], a.q[3], a.q[6], a.q[7], b.q[2], b.q[3], b.q[6], b.q[7]}}; }
template <int half>
WALLET_INLINE Simd interleave(const Simd& a, const Simd& b) { Simd r; EACH_LANE r.q[i] = a.q[4 * half + i / 2], r.q[i + 1] = b.q[4 * half + i / 2]; return r; }
template <int odd>
WALLET_INLINE Simd deinterleave(const Simd& a, const Simd& b) { Simd r; for (int i = 0; i < 4; i++) r.q[i] = a.q[2 * i + odd], r.q[4 + i] = b.q[2 * i + odd]; return r; }
template <int n> WALLET_INLINE Simd rotate(const Simd& a) { return n ? shift_in<n ? n : 1>(a, a) : a; }
template <int... i>
WALLET_INLINE void keccak_rho_pi(Simd* b, const Simd* a, const Simd* d, std::integer_sequence<int, i...>) {
  ((b[i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)] = rotate<ROTATION[i]>(a[i] ^ d[i % 5])), ...);
}
inline void keccak8(Simd* a) {
  for (u64 constant : ROUND_CONSTANT) {
    Simd c[5], d[5], b[25];
    for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    for (int x = 0; x < 5; x++) d[x] = c[(x + 4) % 5] ^ rotate<1>(c[(x + 1) % 5]);
    keccak_rho_pi(b, a, d, std::make_integer_sequence<int, 25>());
    for (int i = 0; i < 25; i++) a[i] = and_xor(b[i / 5 * 5 + (i + 1) % 5] ^ splat(~0ull), b[i / 5 * 5 + (i + 2) % 5], b[i]);
    a[0] ^= splat(constant);
  }
}
inline void keccak8_digest(const Simd* a, const Simd* b, const Simd* c, const Simd* d, const Simd* e, const Simd* tag, Simd* out) {
  Simd s[25] = {};
  const Simd* part[5] = {a, b, c, d, e};
  for (int i = 0; i < 20; i++) s[i] = part[i / 4][i % 4];
  s[TAG_LANE] = *tag;
  keccak8(s);
  memcpy(out, s, 256);
}
inline int keccak8_ground(const Simd* state, const Simd* tag, u64 mask, Simd* out) {
  memcpy(out, state, 25 * 64);
  out[TAG_LANE] = *tag;
  keccak8(out);
  int found = 0;
  EACH_WORD found |= !(out[TAG_LANE].q[i] & mask) << i;
  return found;
}
#endif

WALLET_INLINE u64* words(Simd* v) { return reinterpret_cast<u64*>(v); }
WALLET_INLINE const u64* words(const Simd* v) { return reinterpret_cast<const u64*>(v); }
template <class Fn>
WALLET_INLINE Simd vec_of(Fn f) {  // word i is f(i)
  alignas(64) u64 q[8];
  for (int i = 0; i < 8; i++) q[i] = f(i);
  return load(q);
}
// Word j of a[i] changes places with word i of a[j].
WALLET_INLINE void transpose_words(Simd* a) {
  Simd b[8];
  UNROLL for (int i = 0; i < 4; i++) b[2 * i] = unpack_low(a[2 * i], a[2 * i + 1]), b[2 * i + 1] = unpack_high(a[2 * i], a[2 * i + 1]);
  UNROLL for (int j = 0; j < 2; j++) {
    Simd p = even_lanes(b[j], b[2 + j]), q = odd_lanes(b[j], b[2 + j]), r = even_lanes(b[4 + j], b[6 + j]), s = odd_lanes(b[4 + j], b[6 + j]);
    a[j] = even_lanes(p, r), a[2 + j] = even_lanes(q, s), a[4 + j] = odd_lanes(p, r), a[6 + j] = odd_lanes(q, s);
  }
}
#ifndef WALLET_SHUFFLE
// In each word, bit i of byte b of the result is bit b of byte 7 - i of x.
WALLET_INLINE Simd transpose_bits(const Simd& x) { return affine(splat(u64(0x8040201008040201)), x); }
// Eight bit matrices, one for each word of a vector, and a single one. Byte 7 - k of a word of columns is the image of bit k.
using Matrix = Simd;
using Uniform = u64;
WALLET_INLINE Matrix from_columns(const Simd& columns) { return affine(splat(u64(0x0102040810204080)), columns); }
WALLET_INLINE Uniform uniform(const Matrix& m, int word) { return words(&m)[word]; }
WALLET_INLINE Matrix spread(const Uniform& u) { return splat(u); }
WALLET_INLINE Simd affine(const Simd& x, const Uniform& u) { return affine(x, splat(u)); }
// Two neighboring cells of eight columns may be stored mixed: the shuffle back end keeps the even columns of both cells in one vector
// and the odd columns in the other. Here they are not mixed, and side 0 and side 1 are the two cells.
using Part = Simd;
enum { PARTS = 1 };
WALLET_INLINE Part& part_of(Simd* v, int) { return *v; }
template <int side> WALLET_INLINE Simd affine_side(const Simd& x, const Matrix& m, int) { return affine(x, m); }
template <int side> WALLET_INLINE Simd splat_side(const u64* first, const u64* second) { return splat(side ? *second : *first); }
WALLET_INLINE void unmix(Simd&, Simd&) {}
#endif

// Zeroed, aligned storage.
template <class T>
struct Buffer {
  T* p = nullptr;
  size_t n = 0;
  void* raw = nullptr;
  Buffer() = default;
  explicit Buffer(size_t count) { resize(count); }
  Buffer(const Buffer&) = delete;
  Buffer(Buffer&& o) { *this = std::move(o); }
  Buffer& operator=(Buffer&& o) { std::swap(p, o.p), std::swap(n, o.n), std::swap(raw, o.raw); return *this; }
  ~Buffer() { free(raw); }
  void resize(size_t count) {
    free(raw);
    n = count, raw = calloc(count * sizeof(T) + 256, 1);  // with room for reads of a whole vector past the end
    if (!raw) abort();
    p = reinterpret_cast<T*>((reinterpret_cast<uintptr_t>(raw) + 63) / 64 * 64);
  }
  void clear() { memset((void*)p, 0, n * sizeof(T)); }
  operator T*() const { return p; }
};

// All parallel loops go through here: f(index, thread).
#ifdef _OPENMP
extern "C" int omp_get_max_threads(), omp_get_thread_num();
inline int threads() { return omp_get_max_threads(); }
template <class Fn>
void parallel_for(int n, Fn f) {
#pragma omp parallel for schedule(dynamic)
  for (int i = 0; i < n; i++) f(i, omp_get_thread_num());
}
#else
inline int threads() { return 1; }
template <class Fn>
void parallel_for(int n, Fn f) {
  for (int i = 0; i < n; i++) f(i, 0);
}
#endif
}  // namespace wallet
