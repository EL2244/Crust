// keccak.h: Keccak-f[1600], round by round in both directions, and its linear maps on vectors over any ring of
// characteristic 2. A state is 25 lanes, lane x + 5 y, of 64 entries.
#pragma once
#include <algorithm>
#include "gf128.h"

namespace wrap {
static const u64 RC[24] = {0x1,
                           0x8082,
                           0x800000000000808a,
                           0x8000000080008000,
                           0x808b,
                           0x80000001,
                           0x8000000080008081,
                           0x8000000000008009,
                           0x8a,
                           0x88,
                           0x80008009,
                           0x8000000a,
                           0x8000808b,
                           0x800000000000008b,
                           0x8000000000008089,
                           0x8000000000008003,
                           0x8000000000008002,
                           0x8000000000000080,
                           0x800a,
                           0x800000008000000a,
                           0x8000000080008081,
                           0x8000000000008080,
                           0x80000001,
                           0x8000000080008008};
static constexpr int RHO[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
static constexpr int pi_of(int l) { return l / 5 + 5 * ((2 * (l % 5) + 3 * (l / 5)) % 5); }
static inline u64 rol(u64 a, int r) { return a << (r & 63) | a >> (-r & 63); }

// The linear layer L = pi rho theta on words, and its inverse. On the parities p, theta acts as
// M = 1 + s + t/s, for shifts s of order 5 and t of order 64, and M^-1 = M^63 (1 + s^2 + s^3).
static inline void linear(const u64 *a, u64 *b) {
  u64 c[5];
  for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
#pragma GCC unroll 25
  for (int l = 0; l < 25; l++) b[pi_of(l)] = rol(a[l] ^ c[(l + 4) % 5] ^ rol(c[(l + 1) % 5], 1), RHO[l]);
}
static inline void linear_inv(const u64 *b, u64 *a) {
  u64 c[5] = {}, d[5];
  for (int l = 0; l < 25; l++) c[l % 5] ^= a[l] = rol(b[pi_of(l)], -RHO[l]);
  for (int k = 1; k < 64; k *= 2) {
    for (int x = 0; x < 5; x++) d[x] = c[x] ^ c[(x + 4 * k) % 5] ^ rol(c[(x + k) % 5], k);
    memcpy(c, d, 40);
  }
  for (int x = 0; x < 5; x++) d[x] = c[x] ^ c[(x + 2) % 5] ^ c[(x + 3) % 5];
  for (int l = 0; l < 25; l++) a[l] ^= d[(l + 4) % 5] ^ rol(d[(l + 1) % 5], 1);
}
static inline void chi(const u64 *b, u64 *a) {
#pragma GCC unroll 25
  for (int l = 0; l < 25; l++) a[l] = b[l] ^ (~b[l / 5 * 5 + (l + 1) % 5] & b[l / 5 * 5 + (l + 2) % 5]);
}
static inline void round_forward(u64 *a, int r) {
  u64 b[25];
  linear(a, b), chi(b, a), a[0] ^= RC[r];
}
static inline void keccak(u64 *a) {
  for (int r = 0; r < 24; r++) round_forward(a, r);
}

// The same maps on vectors of 1,600 entries of T, where only ^ is used; share(x) marks a value that is read again.
// With transpose set they are the transposed maps, which pull weights back.
template <class T> void add_lane(T *o, const T *a, int r = 0) { // o[z] += a[z - r]
  for (int z = 0; z < 64; z++) o[z] = o[z] ^ a[(z - r) & 63];
}
static inline void add_lane(K *o, const K *a, int r = 0) {
  r &= 63;
  int z = 0;
  for (; z + 4 <= r; z += 4) store4(o + z, load4(o + z) ^ load4(a + z + 64 - r));
  if (r & 3) { // the four entries that straddle the end of a
    K4 x = _mm512_maskz_loadu_epi64((1 << 2 * (r & 3)) - 1, a + z + 64 - r), y = _mm512_maskz_loadu_epi64(255 << 2 * (r & 3), a + z - r);
    store4(o + z, xor3(load4(o + z), x, y)), z += 4;
  }
  for (; z < 64; z += 4) store4(o + z, load4(o + z) ^ load4(a + z - r));
}
template <class T, class S> void theta_generic(T *a, bool inverse, bool transpose, S share) {
  T c[320] = {}, d[320];
  int g = transpose ? -1 : 1;
  auto at = [](T *v, int x) { return v + (x % 5 + 5) % 5 * 64; };
  auto done = [&](T *v, int n) {
    for (int i = 0; i < n; i++) share(v[i]);
  };
  done(a, 1600);
  for (int l = 0; l < 25; l++) add_lane(at(c, l), a + 64 * l);
  done(c, 320);
  for (int k = 1; inverse && k <= 64; k *= 2) {
    std::copy(c, c + 320, d);
    for (int x = 0; x < 5; x++)
      if (k < 64)
        add_lane(at(c, x), at(d, x - g * k)), add_lane(at(c, x), at(d, x + g * k), g * k);
      else
        add_lane(at(c, x), at(d, x + 2)), add_lane(at(c, x), at(d, x + 3));
    done(c, 320);
  }
  std::fill(d, d + 320, T());
  for (int x = 0; x < 5; x++) add_lane(at(d, x), at(c, x - g)), add_lane(at(d, x), at(c, x + g), g);
  done(d, 320);
  for (int l = 0; l < 25; l++) add_lane(a + 64 * l, at(d, l));
  done(a, 1600);
}
// b = pi rho a, or a = (pi rho)^-1 b; a permutation's transpose is its inverse
template <class T> void permute_generic(const T *in, T *out, bool back) {
  for (int l = 0; l < 25; l++) {
    const T *a = in + 64 * (back ? pi_of(l) : l);
    std::rotate_copy(a, a + (back ? RHO[l] : -RHO[l] & 63), a + 64, out + 64 * (back ? l : pi_of(l)));
  }
}
// out = L in, L^-1 in, or their transposes
template <class T, class S> void linear_generic(const T *in, T *out, bool inverse, bool transpose, S share) {
  if (inverse == transpose) {
    vector<T> t(in, in + 1600);
    theta_generic(t.data(), inverse, transpose, share);
    permute_generic(t.data(), out, false);
  } else
    permute_generic(in, out, true), theta_generic(out, inverse, transpose, share);
}

// Eight states at once.
namespace wide {
typedef __m512i V;
WRAP_INLINE V vx(V a, V b) { return a ^ b; }
WRAP_INLINE V vx3(V a, V b, V c) { return xor3(a, b, c); }
#include "keccak8.h"
#undef kp8
} // namespace wide
WRAP_INLINE void keccak8(__m512i *s) { wide::kq8(s); }      // all 25 lanes
WRAP_INLINE void keccak8_digest(__m512i *s) { wide::kd8(s); } // lanes 0 to 3 only
} // namespace wrap
