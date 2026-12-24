// Encodings: a Rice code for small coefficients and 40 bits for each coefficient modulo q.
#pragma once
#include <algorithm>

#include "oracle.h"

struct Reader {
  const u8 *p, *end;
  bool ok = true;
  explicit Reader(const Bytes& b) : p(b.data()), end(b.data() + b.size()) {}
  size_t left() const { return end - p; }
  const u8* take(size_t bytes) {  // null, and not ok, if the input is too short
    if (!ok || left() < bytes) return ok = false, nullptr;
    return (p += bytes) - bytes;
  }
  template <class T>
  T get() {
    T x{};
    if (const u8* at = take(sizeof x)) memcpy(&x, at, sizeof x);
    return x;
  }
  bool done() const { return ok && p == end; }
};

static void put(Bytes& out, const void* data, size_t bytes) {
  out.insert(out.end(), (const u8*)data, (const u8*)data + bytes);
}
template <class T>
void put(Bytes& out, const T& x) {
  put(out, &x, sizeof x);
}

// ---- The Rice code. A signed x becomes z = 2x or -2x - 1. The code is one byte k, then the low
// k bits of every z, then every quotient z >> k as that many zeros and a one. The encoder takes
// the best k near log2 of the mean, so values of 'bits' bits take at most bits + 2 each.

static size_t rice_cap(size_t count, int bits) { return count * (bits + 2) / 8 + 2; }

INLINE V zigzag(V x) { return _mm512_xor_si512(_mm512_slli_epi64(x, 1), _mm512_srai_epi64(x, 63)); }

struct BitWriter {  // writes eight bytes at a time, so the buffer needs that much room to spare
  u8* p;
  u64 held = 0;
  int count = 0;
  void append(u64 bits, int length) {  // length <= 56
    held |= bits << count, count += length;
    memcpy(p, &held, 8);
    p += count / 8, held >>= count & ~7, count &= 7;
  }
};

// 'count' is a multiple of 8, and the values have at most 48 bits
template <class T>
void rice_encode(Bytes& out, const T* x, size_t count) {
  V total = ZERO;
  for (size_t i = 0; i < count; i += 8) total = add(total, zigzag(load8(x + i)));
  int least = std::max(0, 62 - __builtin_clzll((u64)_mm512_reduce_add_epi64(total) / count | 1));
  V quotients[3] = {ZERO, ZERO, ZERO};
  for (size_t i = 0; i < count; i += 8) {
    V z = _mm512_srli_epi64(zigzag(load8(x + i)), least);
    UNROLL for (int t = 0; t < 3; t++) quotients[t] = add(quotients[t], _mm512_srli_epi64(z, t));
  }
  int k = 0;
  size_t bits = -1;
  for (int t = 0; t < 3; t++)
    if (size_t b = count * (least + t + 1) + _mm512_reduce_add_epi64(quotients[t]); b < bits)
      bits = b, k = least + t;

  size_t start = out.size(), length = 1 + (bits + 7) / 8;
  out.resize(start + length + 16);
  out[start] = k;
  u8* low = &out[start + 1];
  BitWriter wide{low}, unary{low + count / 8 * k};
  u64 mask = (1ULL << k) - 1, bytes = mask * 0x0101010101010101, words = mask * 0x0001000100010001;
  for (size_t i = 0; i < count; i += 8, low += k) {  // may write past its part, so it goes first
    V z = zigzag(load8(x + i));
    if (k <= 8) {
      u64 packed = _pext_u64(_mm_cvtsi128_si64(_mm512_cvtepi64_epi8(z)), bytes);
      memcpy(low, &packed, 8);
    } else if (k <= 16) {
      __m128i w = _mm512_cvtepi64_epi16(z);
      u128 packed = _pext_u64(w[0], words) | (u128)_pext_u64(w[1], words) << (4 * k);
      memcpy(low, &packed, 16);
    } else {
      for (int t = 0; t < 8; t++) wide.append(z[t] & mask, k);
    }
  }
  for (size_t i = 0; i < count; i += 8) {
    V ends = add(_mm512_srli_epi64(zigzag(load8(x + i)), k), splat(1)), lengths = ends;
    ends = add(ends, _mm512_alignr_epi64(ends, ZERO, 7));  // running sums over the lanes
    ends = add(ends, _mm512_alignr_epi64(ends, ZERO, 6));
    ends = add(ends, _mm512_alignr_epi64(ends, ZERO, 4));
    if (ends[7] <= 56) {
      unary.append(_mm512_reduce_or_epi64(_mm512_sllv_epi64(splat(1), sub(ends, splat(1)))), ends[7]);
      continue;
    }
    for (int t = 0; t < 8; t++) {
      u64 zeros = lengths[t] - 1;
      for (; zeros > 55; zeros -= 55) unary.append(0, 55);
      unary.append(1ULL << zeros, zeros + 1);
    }
  }
  out.resize(start + length);
}

// Fails unless the input holds 'count' values of at most 'bits' bits within the length cap.
template <class T>
bool rice_decode(Reader& in, T* x, size_t count, int bits) {
  size_t room = std::min(in.left(), rice_cap(count, bits));
  int k = in.get<u8>();
  if (!in.ok || k > bits || 1 + count / 8 * k > room) return in.ok = false;
  const u8* low = in.take(count / 8 * k);
  room -= 1 + count / 8 * k;

  // the positions of the ones, each plus 1, after a leading 0
  Buffer<u32> ends(count + 80);
  ends.p[0] = 0;
  alignas(64) static const auto iota = [] {
    std::array<u8, 64> a;
    for (int i = 0; i < 64; i++) a[i] = i + 1;
    return a;
  }();
  size_t found = 0;
  for (size_t at = 0; found < count; at += 8) {
    if (at >= room) return in.ok = false;
    u64 word = 0;
    memcpy(&word, in.p + at, std::min<size_t>(8, room - at));
    V places = _mm512_maskz_compress_epi8(word, _mm512_load_si512(iota.data())),
      base = _mm512_set1_epi32(8 * at);
    u32* to = ends.p + 1 + found;
    auto widen = [&](__m128i b, int i) {
      _mm512_storeu_si512(to + 16 * i, _mm512_add_epi32(_mm512_cvtepu8_epi32(b), base));
    };
    widen(_mm512_castsi512_si128(places), 0), widen(_mm512_extracti32x4_epi32(places, 1), 1);
    widen(_mm512_extracti32x4_epi32(places, 2), 2), widen(_mm512_extracti32x4_epi32(places, 3), 3);
    found += __builtin_popcountll(word);
  }
  size_t last = ends.p[count];
  const u8* unary = in.take((last + 7) / 8);
  if (last % 8 && unary[last / 8] >> last % 8) return in.ok = false;  // padding bits are zero

  alignas(64) u8 gather[64];
  alignas(64) u64 shift[8];
  for (int t = 0; t < 8; t++) {
    for (int b = 0; b < 8; b++) gather[8 * t + b] = std::min(t * k / 8 + b, 63);
    shift[t] = t * k % 8;
  }
  V order = _mm512_load_si512(gather), shifts = _mm512_load_si512(shift), seen = ZERO;
  for (size_t i = 0; i < count; i += 8, low += k) {
    V bytes = _mm512_maskz_loadu_epi8((1ULL << k) - 1, low);
    V rest = _mm512_srlv_epi64(_mm512_permutexvar_epi8(order, bytes), shifts);
    __m256i gaps = _mm256_sub_epi32(_mm256_loadu_si256((__m256i*)(ends.p + i + 1)),
                                    _mm256_loadu_si256((__m256i*)(ends.p + i)));
    V quotient = sub(_mm512_cvtepu32_epi64(gaps), splat(1));
    seen = _mm512_or_si512(seen, quotient);
    V z = _mm512_or_si512(_mm512_slli_epi64(quotient, k), _mm512_and_si512(rest, splat((1ULL << k) - 1)));
    store8(x + i, _mm512_xor_si512(_mm512_srli_epi64(z, 1), sub(ZERO, _mm512_and_si512(z, splat(1)))));
  }
  if ((u64)_mm512_reduce_or_epi64(seen) >> (bits - k)) return in.ok = false;
  return true;
}

// Lists of a multiple of eight elements go in their order in memory. A single element goes alone.
template <class T>
void put_small(Bytes& out, const Elems<T>& x) {
  if (x.n % 8 == 0) return rice_encode(out, x.c.p, x.size());
  alignas(64) T one[D];
  for (int k = 0; k < D; k++) one[k] = x.at(0, k);
  rice_encode(out, one, D);
}
template <class T>
Elems<T> get_small(Reader& in, int n, int bits) {
  Elems<T> x(n);
  if (n % 8 == 0) {
    if (!rice_decode(in, x.c.p, x.size(), bits)) x.zero();
    return x;
  }
  alignas(64) T one[D];
  x.zero();
  if (rice_decode(in, one, D, bits))
    for (int k = 0; k < D; k++) x.at(0, k) = one[k];
  return x;
}

// ---- Commitments, of rank at most 8: five bytes per coefficient, which must be below q.

static void put_commitment(Bytes& out, const Vec& u) {
  size_t at = out.size();
  out.resize(at + 5 * D * u.n + 3);
  for (int k = 0; k < D; k++)
    for (int r = 0; r < u.n; r++, at += 5) memcpy(&out[at], &u.at(r, k), 8);
  out.resize(at);
}
static Vec get_commitment(Reader& in, int rank) {
  Vec u(rank);
  const u8* p = in.take(5 * D * rank);
  if (!p) return u.zero();
  alignas(64) u8 spread[64];
  for (int i = 0; i < 64; i++) spread[i] = 5 * (i / 8) + i % 8;
  for (int k = 0; k < D; k++, p += 5 * rank) {
    V bytes = _mm512_maskz_loadu_epi8((1ULL << 5 * rank) - 1, p);
    V x = _mm512_maskz_permutexvar_epi8(0x1f1f1f1f1f1f1f1f, _mm512_load_si512(spread), bytes);
    if (_mm512_cmpge_epu64_mask(x, splat(Q))) in.ok = false;
    store8(&u.at(0, k), x);
  }
  return u;
}
