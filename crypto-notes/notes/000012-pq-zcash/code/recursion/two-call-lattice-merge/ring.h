// Exact arithmetic in R = Z[X]/(X^256 + 1), and Ajtai's commitment modulo q.
//
// Products are taken modulo the 47-bit prime PRIME by a number-theoretic transform (NTT), eight
// ring elements at a time. A result is exact if its coefficients are below PRIME / 2, and each
// caller says why they are.
#pragma once
#include <immintrin.h>
#include <sys/mman.h>

#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <map>
#include <utility>
#include <vector>

typedef uint8_t u8;
typedef int32_t i32;
typedef uint32_t u32;
typedef int64_t i64;
typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef __m512i V;

constexpr int D = 256;                        // degree of the ring
constexpr u64 Q = (1ULL << 40) - 687;         // modulus of the commitment
constexpr u64 GAP = 5631;                     // PRIME = 2^47 - GAP is 1 modulo 512
constexpr u64 PRIME = (1ULL << 47) - GAP;
constexpr u64 MASK52 = (1ULL << 52) - 1;

#define INLINE static inline __attribute__((always_inline))
#define UNROLL _Pragma("GCC unroll 16")

// ---- Memory: aligned buffers that are reused, so that timings do not measure page faults.

template <class T>
class Buffer {
  static std::map<size_t, std::vector<void*>>& pool() {
    static auto* free_lists = new std::map<size_t, std::vector<void*>>;
    return *free_lists;
  }
  size_t bytes = 0;

 public:
  T* p = nullptr;
  Buffer() {}
  explicit Buffer(size_t count) : bytes((count * sizeof(T) + 127) / 64 * 64) {
    auto& list = pool()[bytes];
    if (!list.empty()) {
      p = (T*)list.back();
      list.pop_back();
      return;
    }
    bool huge = bytes >= 1 << 19;
    size_t align = huge ? 1 << 21 : 64;
    p = (T*)aligned_alloc(align, (bytes + align - 1) / align * align);
    if (huge) madvise(p, bytes, MADV_HUGEPAGE);
  }
  Buffer(const Buffer& o) : Buffer() { *this = o; }
  Buffer(Buffer&& o) noexcept { swap(o); }
  Buffer& operator=(Buffer&& o) noexcept { return swap(o), *this; }
  Buffer& operator=(const Buffer& o) {
    Buffer copy(o.bytes ? (o.bytes - 64) / sizeof(T) : 0);
    memcpy(copy.p, o.p, o.bytes ? o.bytes - 64 : 0);
    return swap(copy), *this;
  }
  ~Buffer() {
    if (p) pool()[bytes].push_back(p);
  }
  void swap(Buffer& o) { std::swap(p, o.p), std::swap(bytes, o.bytes); }
};

// ---- Lists of ring elements.

// Coefficients of n elements, in groups of eight: the same coefficient of eight elements is
// contiguous. The last group is padded with zeros.
template <class T>
struct Elems {
  int n = 0;
  Buffer<T> c;
  Elems() {}
  explicit Elems(int n) : n(n), c(size()) {}
  int groups() const { return (n + 7) / 8; }
  size_t size() const { return (size_t)groups() * 8 * D; }
  T& at(int e, int k) const { return c.p[(size_t)(e / 8) * 8 * D + 8 * k + e % 8]; }
  Elems& zero() { return memset(c.p, 0, size() * sizeof(T)), *this; }
  bool operator==(const Elems& o) const { return n == o.n && !memcmp(c.p, o.c.p, size() * sizeof(T)); }
};
typedef Elems<i32> Matrix;  // a witness, row by row
typedef Elems<i64> Vec;     // claims, challenges and commitments

// The transforms of n elements. Row k holds their values at the k-th root, each below 2^52.
struct Hat {
  int n = 0, stride = 0;  // the spare group in the stride keeps rows apart in the cache
  Buffer<u64> h;
  Hat() {}
  explicit Hat(int n) : n(n), stride(((n + 7) / 8 + 1) * 8), h((size_t)stride * D) {}
  int groups() const { return (n + 7) / 8; }
  V* row(int k) const { return (V*)(h.p + (size_t)k * stride); }
};

INLINE V load8(const i32* p) { return _mm512_cvtepi32_epi64(_mm256_load_si256((const __m256i*)p)); }
INLINE V load8(const i64* p) { return _mm512_load_si512(p); }
INLINE void store8(i32* p, V x) { _mm256_store_si256((__m256i*)p, _mm512_cvtepi64_epi32(x)); }
INLINE void store8(i64* p, V x) { _mm512_store_si512(p, x); }

template <class T>
u64 max_abs(const Elems<T>& x) {
  V m = _mm512_setzero_si512();
  for (size_t i = 0; i < x.size(); i += 8) m = _mm512_max_epu64(m, _mm512_abs_epi64(load8(x.c.p + i)));
  return _mm512_reduce_max_epu64(m);
}

// Squared norm, for coefficients below 2^52 and at most 2^23 of them.
template <class T>
u128 norm2(const Elems<T>& x) {
  u128 total = 0;
  for (size_t start = 0; start < x.size(); start += 8 * D) {
    V lo = _mm512_setzero_si512(), hi = lo;
    for (int i = 0; i < 8 * D; i += 8) {
      V a = _mm512_abs_epi64(load8(x.c.p + start + i));
      lo = _mm512_madd52lo_epu64(lo, a, a);
      hi = _mm512_madd52hi_epu64(hi, a, a);
    }
    total += (u64)_mm512_reduce_add_epi64(lo) + ((u128)(u64)_mm512_reduce_add_epi64(hi) << 52);
  }
  return total;
}

// x += scale * y
INLINE void add_scaled(Vec& x, const Vec& y, i64 scale) {
  for (size_t i = 0; i < x.size(); i++) x.c.p[i] += scale * y.c.p[i];
}

// Writes x = low + base * high with low in (-base/2, base/2], and returns high.
template <class T>
Elems<T> high_part(const Elems<T>& x, i64 base) {
  Elems<T> high(x.n);
  __m512d inverse = _mm512_set1_pd(1.0 / base), offset = _mm512_set1_pd((base - 1) / 2 + 0.5);
  for (size_t i = 0; i < x.size(); i += 8) {
    // floor((x + (base - 1) / 2 + 1/2) / base): the half keeps the quotient away from integers
    __m512d y = _mm512_mul_pd(_mm512_add_pd(_mm512_cvtepi64_pd(load8(x.c.p + i)), offset), inverse);
    store8(high.c.p + i, _mm512_cvt_roundpd_epi64(y, _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC));
  }
  return high;
}

// ---- Arithmetic modulo PRIME.

INLINE V splat(u64 x) { return _mm512_set1_epi64(x); }
INLINE V add(V a, V b) { return _mm512_add_epi64(a, b); }
INLINE V sub(V a, V b) { return _mm512_sub_epi64(a, b); }
INLINE V mul_lo(V acc, V a, V b) { return _mm512_madd52lo_epu64(acc, a, b); }
INLINE V mul_hi(V acc, V a, V b) { return _mm512_madd52hi_epu64(acc, a, b); }
#define ZERO _mm512_setzero_si512()

static u64 mul_mod(u64 a, u64 b, u64 m) { return (u128)a * b % m; }
static u64 pow_mod(u64 a, u64 e, u64 m) {
  u64 r = 1;
  for (; e; e >>= 1, a = mul_mod(a, a, m))
    if (e & 1) r = mul_mod(r, a, m);
  return r;
}

struct Factor {  // a constant with its quotient for Shoup's multiplication
  u64 w, quotient;
  Factor(u64 w = 0) : w(w), quotient(((u128)w << 52) / PRIME) {}
};

// x * f, in [0, 2 PRIME), for x below 2^52
INLINE V mul_const(V x, const Factor& f) {
  V q = mul_hi(ZERO, x, splat(f.quotient));
  V r = mul_lo(mul_lo(ZERO, x, splat(f.w)), q, splat((1ULL << 52) - PRIME));
  return _mm512_and_si512(r, splat(MASK52));
}

// any 64-bit x, brought below 2^47 + 2^32 by 2^47 = GAP
INLINE V shrink(V x) {
  return mul_lo(_mm512_and_si512(x, splat((1ULL << 47) - 1)), _mm512_srli_epi64(x, 47), splat(GAP));
}

INLINE V canonical(V x) {  // from [0, 2 PRIME) to [0, PRIME)
  return _mm512_min_epu64(x, sub(x, splat(PRIME)));
}

struct Sum {  // a sum of up to 4,096 products, as lo + 2^52 hi
  V lo = _mm512_setzero_si512(), hi = _mm512_setzero_si512();
  __attribute__((always_inline)) void add_product(V a, V b) { lo = mul_lo(lo, a, b), hi = mul_hi(hi, a, b); }
  __attribute__((always_inline)) V value() const {  // below 2 PRIME, by 2^52 = 32 GAP
    V c = splat(32 * GAP), top = shrink(add(hi, _mm512_srli_epi64(lo, 52)));
    V low = mul_lo(_mm512_and_si512(lo, splat(MASK52)), top, c);
    return shrink(mul_lo(low, mul_hi(ZERO, top, c), c));
  }
};

// Lane t of the result is the sum of the lanes of x[t].
INLINE V lane_sums(const V* x) {
  V a[4], b[2];
  UNROLL for (int i = 0; i < 4; i++)
    a[i] = add(_mm512_unpacklo_epi64(x[2 * i], x[2 * i + 1]), _mm512_unpackhi_epi64(x[2 * i], x[2 * i + 1]));
  UNROLL for (int i = 0; i < 2; i++)
    b[i] = add(_mm512_shuffle_i64x2(a[2 * i], a[2 * i + 1], 0x88),
               _mm512_shuffle_i64x2(a[2 * i], a[2 * i + 1], 0xdd));
  return add(_mm512_shuffle_i64x2(b[0], b[1], 0x88), _mm512_shuffle_i64x2(b[0], b[1], 0xdd));
}

// ---- The transform: two passes of four layers on sixteen registers.

struct Roots {
  Factor forward[D], inverse[D], scale;
  Roots() : scale(pow_mod(D, PRIME - 2, PRIME)) {
    u64 root = 0;
    for (u64 g = 2; !root; g++)
      if (u64 r = pow_mod(g, (PRIME - 1) / (2 * D), PRIME); pow_mod(r, D, PRIME) == PRIME - 1) root = r;
    for (int i = 0; i < D; i++) {
      int reversed = 0;
      for (int b = 0; b < 8; b++) reversed |= (i >> b & 1) << (7 - b);
      u64 w = pow_mod(root, reversed, PRIME);
      forward[i] = w, inverse[i] = pow_mod(w, PRIME - 2, PRIME);
    }
  }
};
static const Roots ROOTS;

// Each layer adds at most 2 PRIME to the bound, so eight layers stay below 18 PRIME < 2^52.
INLINE void forward_layers(V* x, int block) {
  UNROLL for (int s = 0; s < 4; s++) {
    int half = 8 >> s;
    UNROLL for (int i = 0; i < 8; i++) {
      int b = i / half, t = 2 * half * b + i % half;
      V y = mul_const(x[t + half], ROOTS.forward[(block << s) + b]);
      x[t + half] = sub(add(x[t], splat(2 * PRIME)), y);
      x[t] = add(x[t], y);
    }
  }
}

// Each layer at most doubles the bound, from 2 PRIME to 32 PRIME < 2^52.
INLINE void inverse_layers(V* x, int block) {
  UNROLL for (int s = 3; s >= 0; s--) {
    int half = 8 >> s;
    UNROLL for (int i = 0; i < 8; i++) {
      int b = i / half, t = 2 * half * b + i % half;
      V difference = sub(add(x[t], splat(2 * half * PRIME)), x[t + half]);
      x[t] = add(x[t], x[t + half]);
      x[t + half] = mul_const(difference, ROOTS.inverse[(block << s) + b]);
    }
  }
}

// For coefficients of absolute value below PRIME.
template <class T>
Hat ntt(const Elems<T>& x) {
  Hat out(x.n);
  V work[D], r[16];
  for (int g = 0; g < x.groups(); g++) {
    const T* in = x.c.p + (size_t)g * 8 * D;
    for (int j = 0; j < 16; j++) {
      UNROLL for (int t = 0; t < 16; t++) r[t] = add(load8(in + 8 * (j + 16 * t)), splat(PRIME));
      forward_layers(r, 1);
      UNROLL for (int t = 0; t < 16; t++) work[j + 16 * t] = r[t];
      UNROLL for (int t = 0; t < 16; t++) __builtin_prefetch(out.row(16 * j + t) + g, 1);
    }
    for (int j = 0; j < 16; j++) {
      UNROLL for (int t = 0; t < 16; t++) r[t] = work[16 * j + t];
      forward_layers(r, 16 + j);
      UNROLL for (int t = 0; t < 16; t++) out.row(16 * j + t)[g] = r[t];
    }
  }
  return out;
}

// For values below 2 PRIME. The coefficients come out centered.
template <class T>
Elems<T> inverse_ntt(const Hat& x) {
  Elems<T> out(x.n);
  V work[D], r[16];
  for (int g = 0; g < x.groups(); g++) {
    T* c = out.c.p + (size_t)g * 8 * D;
    for (int j = 0; j < 16; j++) {
      UNROLL for (int t = 0; t < 16; t++) r[t] = x.row(16 * j + t)[g];
      UNROLL for (int t = 0; t < 16; t++) __builtin_prefetch(x.row(16 * j + t) + g + 1);
      inverse_layers(r, 16 + j);
      UNROLL for (int t = 0; t < 16; t++) work[16 * j + t] = shrink(r[t]);
    }
    for (int j = 0; j < 16; j++) {
      UNROLL for (int t = 0; t < 16; t++) r[t] = work[j + 16 * t];
      inverse_layers(r, 1);
      UNROLL for (int t = 0; t < 16; t++) {
        V y = canonical(mul_const(r[t], ROOTS.scale));
        y = _mm512_mask_sub_epi64(y, _mm512_cmpgt_epu64_mask(y, splat(PRIME / 2)), y, splat(PRIME));
        if constexpr (sizeof(T) == 4) {  // saturate, so that an overflow shows in the norm
          _mm256_store_si256((__m256i*)(c + 8 * (j + 16 * t)), _mm512_cvtsepi64_epi32(y));
        } else {
          store8(c + 8 * (j + 16 * t), y);
        }
      }
    }
  }
  return out;
}

// Brings the values of a transform below 2 PRIME. One factor of each product must be.
static Hat reduced(Hat x) {
  for (int k = 0; k < D; k++)
    for (int g = 0; g < x.groups(); g++) x.row(k)[g] = shrink(x.row(k)[g]);
  return x;
}
template <class T>
Hat reduced_ntt(const Elems<T>& x) {
  return reduced(ntt(x));
}

// ---- Products in the transformed domain. Vectors psi and c are reduced transforms.

// M psi, for M with psi.n columns. Both dimensions are multiples of 8.
static Hat times_column(const Hat& m, const Hat& psi) {
  int width = psi.groups();
  Hat out(m.n / psi.n);
  for (int k = 0; k < D; k++) {
    const V *in = m.row(k), *y = psi.row(k);
    for (int g = 0; g < out.groups(); g++) {
      V lo[8], hi[8];
      UNROLL for (int t = 0; t < 8; t++) lo[t] = hi[t] = ZERO;
      for (int b = 0; b < width; b++) UNROLL for (int t = 0; t < 8; t++) {
        V x = in[(8 * g + t) * width + b];
        lo[t] = mul_lo(lo[t], x, y[b]), hi[t] = mul_hi(hi[t], x, y[b]);
      }
      out.row(k)[g] = Sum{lane_sums(lo), lane_sums(hi)}.value();
    }
  }
  return out;
}

// psi^T M, for M with psi.n rows
static Hat row_times(const Hat& psi, const Hat& m) {
  Hat out(m.n / psi.n);
  int width = out.groups();
  for (int k = 0; k < D; k++) {
    const V* in = m.row(k);
    const u64* y = (const u64*)psi.row(k);
    for (int g = 0; g < width; g++) {
      Sum s[4];
      for (int a = 0; a < psi.n; a += 4) UNROLL for (int t = 0; t < 4; t++)
        s[t].add_product(in[(a + t) * width + g], splat(y[a + t]));
      Sum total{add(add(s[0].lo, s[1].lo), add(s[2].lo, s[3].lo)),
                add(add(s[0].hi, s[1].hi), add(s[2].hi, s[3].hi))};
      out.row(k)[g] = total.value();
    }
  }
  return out;
}

// psi^T x for two vectors of the same length, as a list of one element
static Hat inner(const Hat& psi, const Hat& x) {
  Hat out(1);
  for (int k = 0; k < D; k++) {
    Sum s;
    for (int g = 0; g < x.groups(); g++) s.add_product(x.row(k)[g], psi.row(k)[g]);
    out.row(k)[0] = shrink(_mm512_maskz_set1_epi64(1, _mm512_reduce_add_epi64(s.value())));
  }
  return out;
}

// The sum of c_j x_j over the lists x_j
static Hat combine(const Hat& c, const std::vector<const Hat*>& x) {
  Hat out(x[0]->n);
  int count = x.size(), groups = out.groups();
  for (int k = 0; k < D; k++) {
    const u64* y = (const u64*)c.row(k);
    for (int g = 0; g < groups; g++) {
      Sum s;
      for (int j = 0; j < count; j++) s.add_product(x[j]->row(k)[g], splat(y[j]));
      out.row(k)[g] = s.value();
    }
  }
  return out;
}

// psi^T x over the integers, for psi of norm below 2^14 and at most 2^16 coefficients below 2^40.
// The product is exact if x has norm below 2^31, and longer x is split into two such parts.
static bool short_enough(const Vec& x) { return norm2(x) < 1ULL << 62; }
static Vec exact_inner(const Hat& psi, const Vec& x) {
  if (short_enough(x)) return inverse_ntt<i64>(inner(psi, ntt(x)));
  Vec high = high_part(x, 1 << 20), low = x;
  add_scaled(low, high, -(1 << 20));
  Vec out = inverse_ntt<i64>(inner(psi, ntt(low)));
  add_scaled(out, inverse_ntt<i64>(inner(psi, ntt(high))), 1 << 20);
  return out;
}

// Whether psi^T x = phi^T y over the integers. For short x and y the difference is below PRIME,
// so the transforms can be compared. The caller may pass the transform of x.
static bool equal_inner(const Hat& psi, const Vec& x, const Hat& phi, const Vec& y,
                        const Hat* x_hat = nullptr) {
  if (!short_enough(x) || !short_enough(y)) return exact_inner(psi, x) == exact_inner(phi, y);
  Hat own = x_hat ? Hat() : ntt(x), y_hat = ntt(y);
  if (!x_hat) x_hat = &own;
  V differ = ZERO;
  for (int k = 0; k < D; k += 8) {
    V difference[8];
    UNROLL for (int t = 0; t < 8; t++) {
      Sum left, right;
      for (int g = 0; g < psi.groups(); g++) left.add_product(x_hat->row(k + t)[g], psi.row(k + t)[g]);
      for (int g = 0; g < phi.groups(); g++) right.add_product(y_hat.row(k + t)[g], phi.row(k + t)[g]);
      difference[t] = sub(add(left.value(), splat(2 * PRIME)), right.value());
    }
    differ = _mm512_or_si512(differ, canonical(shrink(lane_sums(difference))));
  }
  return !_mm512_test_epi64_mask(differ, differ);
}

// sum += c_j m, for c_j with at most 32 coefficients +-1. A group is laid out as (m, -m, m), so that
// each signed rotation is a contiguous part. Groups with small coefficients add in 16 bits.
// Returns the squared norm of m.
static u128 add_ternary_multiple(Matrix& sum, const Vec& c, int j, const Matrix& m) {
  int start[32], count = 0;
  for (int k = 0; k < D; k++)
    if (c.at(j, k)) start[count++] = 8 * ((c.at(j, k) > 0 ? 2 * D : D) - k);
  alignas(64) short narrow[3 * 8 * D];
  u128 squared_norm = 0;
  for (int g = 0; g < m.groups(); g++) {
    const i32* in = m.c.p + (size_t)g * 8 * D;
    i32* out = sum.c.p + (size_t)g * 8 * D;
    V largest = ZERO;
    for (int i = 0; i < 8 * D; i += 16) {
      V x = _mm512_load_si512(in + i);
      largest = _mm512_max_epu32(largest, _mm512_abs_epi32(x));
      __m256i y = _mm512_cvtepi32_epi16(x);
      _mm256_store_si256((__m256i*)(narrow + i), y);
      _mm256_store_si256((__m256i*)(narrow + 8 * D + i), _mm256_sub_epi16(_mm256_setzero_si256(), y));
      _mm256_store_si256((__m256i*)(narrow + 16 * D + i), y);
    }
    if (_mm512_reduce_max_epu32(largest) >= 1024) {
      for (int i = 0; i < 8 * D; i++) squared_norm += (i64)in[i] * in[i];
      for (int t = 0; t < count; t++)
        for (int i = 0; i < 8 * D; i++) {
          int from = start[t] + i;
          out[i] += from / (8 * D) == 1 ? -in[from % (8 * D)] : in[from % (8 * D)];
        }
      continue;
    }
    V squares = ZERO;  // 128 squares below 2^20 in each lane
    for (int i = 0; i < 8 * D; i += 32) {
      V x = _mm512_load_si512(narrow + i);
      squares = _mm512_add_epi32(squares, _mm512_madd_epi16(x, x));
    }
    squared_norm += (u32)_mm512_reduce_add_epi32(squares);
    for (int i = 0; i < 8 * D; i += 8 * 32) {
      V s[8] = {ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO};
      for (int t = 0; t < count; t++) UNROLL for (int r = 0; r < 8; r++)
        s[r] = _mm512_add_epi16(s[r], _mm512_loadu_si512(narrow + start[t] + i + 32 * r));
      UNROLL for (int r = 0; r < 8; r++) {
        V* to = (V*)(out + i + 32 * r);
        to[0] = _mm512_add_epi32(to[0], _mm512_cvtepi16_epi32(_mm512_castsi512_si256(s[r])));
        to[1] = _mm512_add_epi32(to[1], _mm512_cvtepi16_epi32(_mm512_extracti64x4_epi64(s[r], 1)));
      }
    }
  }
  return squared_norm;
}

// ---- The commitment.

// low + 2^shift high modulo q, in [0, q), for entries below 2^47 and shift at most 20
static Vec join_mod_q(const Vec& low, const Vec& high, int shift) {
  Vec out(low.n);
  for (size_t i = 0; i < out.size(); i++) {  // 2^40 = 687 modulo q
    i64 top = high.c.p[i] >> (40 - shift), rest = high.c.p[i] & ((1LL << (40 - shift)) - 1);
    i64 x = low.c.p[i] + (rest << shift) + top * 687;
    x = (x & ((1LL << 40) - 1)) + (x >> 40) * 687;  // now in (-q, 2 q)
    out.c.p[i] = x < 0 ? x + Q : x >= (i64)Q ? x - Q : x;
  }
  return out;
}

// The map A, with each coefficient written as low + 2^20 high for |low|, |high| <= 2^19.
// For each root and half, the transforms are stored group by group, all rows together, in six
// bytes per value. Reading them from memory is most of the cost of a commitment.
struct Key {
  int rank = 0, groups = 0;
  Buffer<u8> a;
  u8* block(int k, int half) const { return a.p + (size_t)(2 * k + half) * groups * rank * 48; }

  Key() {}
  // next_row() returns a row of A, with coefficients in [0, q)
  template <class Rows>
  Key(int rank, int n, Rows next_row) : rank(rank), groups(n / 8), a((size_t)2 * D * groups * rank * 48) {
    for (int r = 0; r < rank; r++) {
      Vec low = next_row();
      for (size_t i = 0; i < low.size(); i++)
        if (low.c.p[i] > (i64)Q / 2) low.c.p[i] -= Q;
      Vec high = high_part(low, 1 << 20);
      add_scaled(low, high, -(1 << 20));
      Hat halves[2] = {reduced_ntt(low), reduced_ntt(high)};
      for (int half = 0; half < 2; half++)
        for (int k = 0; k < D; k++)
          for (int e = 0; e < n; e++)
            memcpy(block(k, half) + 48 * (e / 8 * rank + r) + 6 * (e % 8), (u64*)halves[half].row(k) + e, 6);
    }
  }

  template <int RANK, int COUNT>
  void products(int k, int half, const Hat* const* m, Hat* out) const {
    V lo[COUNT][8], hi[COUNT][8];
    UNROLL for (int w = 0; w < COUNT; w++) UNROLL for (int r = 0; r < 8; r++) lo[w][r] = hi[w][r] = ZERO;
    const V spread = add(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7) * 0x060606060606, splat(0x050403020100));
    const u8* key = block(k, half);
    for (int g = 0; g < groups; g++, key += 48 * RANK) {
      UNROLL for (int r = 0; r < RANK; r++) _mm_prefetch((const char*)key + 48 * (8 * RANK + r), _MM_HINT_T0);
      V x[COUNT];
      UNROLL for (int w = 0; w < COUNT; w++) x[w] = m[w]->row(k)[g];
      UNROLL for (int r = 0; r < RANK; r++) {
        V y = _mm512_maskz_permutexvar_epi8(0x3f3f3f3f3f3f3f3f, spread, _mm512_loadu_si512(key + 48 * r));
        UNROLL for (int w = 0; w < COUNT; w++)
          lo[w][r] = mul_lo(lo[w][r], x[w], y), hi[w][r] = mul_hi(hi[w][r], x[w], y);
      }
    }
    UNROLL for (int w = 0; w < COUNT; w++)
      out[2 * w + half].row(k)[0] = Sum{lane_sums(lo[w]), lane_sums(hi[w])}.value();
  }

  template <int RANK>
  void all_products(const std::vector<const Hat*>& m, Hat* out) const {
    for (int k = 0; k < D; k++)
      for (int half = 0; half < 2; half++) {
        size_t w = 0;
        if (RANK <= 5)
          for (; w + 2 <= m.size(); w += 2) products<RANK, 2>(k, half, &m[w], out + 2 * w);
        for (; w < m.size(); w++) products<RANK, 1>(k, half, &m[w], out + 2 * w);
      }
  }

  // A(M) for several M in one pass over the key. Each half is a sum of N products, at most
  // 2^19 sqrt(N) |M| by Cauchy-Schwarz, so the result is exact if fits(|M|^2).
  std::vector<Vec> commit(const std::vector<const Hat*>& m) const {
    std::vector<Hat> sums;
    for (size_t i = 0; i < 2 * m.size(); i++) sums.emplace_back(rank);
    switch (rank) {
      case 4: all_products<4>(m, sums.data()); break;
      case 5: all_products<5>(m, sums.data()); break;
      case 6: all_products<6>(m, sums.data()); break;
      case 7: all_products<7>(m, sums.data()); break;
      default: abort();
    }
    std::vector<Vec> out;
    for (size_t i = 0; i < m.size(); i++)
      out.push_back(join_mod_q(inverse_ntt<i64>(sums[2 * i]), inverse_ntt<i64>(sums[2 * i + 1]), 20));
    return out;
  }
  bool fits(u128 squared_norm) const {
    return squared_norm * (groups * 8 * D) < (u128)(PRIME >> 20) * (PRIME >> 20);
  }

  // A(M) for one M with coefficients of any size
  Vec commit(const Matrix& m) const {
    if (fits(norm2(m))) {
      Hat h = ntt(m);
      return std::move(commit({&h})[0]);
    }
    Matrix high = high_part(m, 1 << 7), low = m;  // |low| <= 2^6 sqrt(N) fits for N <= 2^20
    for (size_t i = 0; i < m.size(); i++) low.c.p[i] -= high.c.p[i] * (1 << 7);
    return join_mod_q(commit(low), commit(high), 7);
  }
};
