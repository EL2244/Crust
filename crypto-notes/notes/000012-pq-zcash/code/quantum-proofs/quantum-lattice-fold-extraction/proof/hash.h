// Keccak sponges, SHA-512 and an AES generator. The two hashes run on one lane or on eight.
#pragma once
#include <cstring>
#include <string>
#include "field.h"

namespace fold {

using Bytes = std::vector<uint8_t>;
using W8 = u64 __attribute__((vector_size(64)));

inline void append(Bytes &b, const void *p, size_t n) { b.insert(b.end(), (const uint8_t *)p, (const uint8_t *)p + n); }
inline void append(Bytes &b, const Bytes &c) { append(b, c.data(), c.size()); }

template <class W>
inline W rotl(W x, int n) { return x << n | x >> (64 - n); }

template <class W>
inline void keccak_f(W *s) {
  static const u64 rc[24] = {
      0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b,
      0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088,
      0x0000000080008009, 0x000000008000000a, 0x000000008000808b, 0x800000000000008b, 0x8000000000008089,
      0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008};
  constexpr int rho[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
  for (int r = 0; r < 24; r++) {
    W c[5], b[25];
#pragma GCC unroll 5
    for (int x = 0; x < 5; x++) c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
#pragma GCC unroll 25
    for (int i = 0; i < 25; i++) {
      int x = i % 5, y = i / 5;
      W t = s[i] ^ c[(x + 4) % 5] ^ rotl(c[(x + 1) % 5], 1);
      b[y + 5 * ((2 * x + 3 * y) % 5)] = rho[i] ? rotl(t, rho[i]) : t;
    }
#pragma GCC unroll 25
    for (int i = 0; i < 25; i++) s[i] = b[i] ^ (~b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]);
    s[0] ^= rc[r];
  }
}

// A sponge with SHAKE's padding. Rate 136 is SHAKE256 and rate 168 is SHAKE128.
struct Sponge {
  u64 s[25] = {0};
  int rate, at = 0;
  explicit Sponge(int rate) : rate(rate) {}
  void absorb(const void *p, size_t n) {
    for (size_t i = 0; i < n; i++) {
      ((uint8_t *)s)[at] ^= ((const uint8_t *)p)[i];
      if (++at == rate) keccak_f(s), at = 0;
    }
  }
  void absorb(const Bytes &b) { absorb(b.data(), b.size()); }
  void pad() { ((uint8_t *)s)[at] ^= 0x1f, ((uint8_t *)s)[rate - 1] ^= 0x80, at = rate; }
  void squeeze(void *p, size_t n) {
    for (size_t i = 0; i < n; i++) {
      if (at == rate) keccak_f(s), at = 0;
      ((uint8_t *)p)[i] = ((uint8_t *)s)[at++];
    }
  }
};

template <class W>
inline void sha512_compress(W *h, const W *block) {
  static const u64 k[80] = {
      0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538,
      0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118, 0xd807aa98a3030242, 0x12835b0145706fbe,
      0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2, 0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235,
      0xc19bf174cf692694, 0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
      0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5, 0x983e5152ee66dfab,
      0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4, 0xc6e00bf33da88fc2, 0xd5a79147930aa725,
      0x06ca6351e003826f, 0x142929670a0e6e70, 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed,
      0x53380d139d95b3df, 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
      0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218,
      0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8, 0x19a4c116b8d2d0c8, 0x1e376c085141ab53,
      0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373,
      0x682e6ff3d6b2b8a3, 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
      0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b, 0xca273eceea26619c,
      0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6,
      0x113f9804bef90dae, 0x1b710b35131c471b, 0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc,
      0x431d67c49c100d4c, 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817};
  W w[16], v[8];
  for (int i = 0; i < 16; i++) w[i] = block[i];
  for (int i = 0; i < 8; i++) v[i] = h[i];
  for (int r = 0; r < 80; r += 16) {
#pragma GCC unroll 16
    for (int i = 0; i < 16; i++) {
      if (r) {
        W x = w[(i + 1) & 15], y = w[(i + 14) & 15];
        w[i] += (rotl(x, 63) ^ rotl(x, 56) ^ x >> 7) + (rotl(y, 45) ^ rotl(y, 3) ^ y >> 6) + w[(i + 9) & 15];
      }
      W a = v[(0 - i) & 7], b = v[(1 - i) & 7], c = v[(2 - i) & 7];
      W e = v[(4 - i) & 7], f = v[(5 - i) & 7], g = v[(6 - i) & 7];
      W t = v[(7 - i) & 7] + (rotl(e, 50) ^ rotl(e, 46) ^ rotl(e, 23)) + ((e & f) ^ (~e & g)) + k[r + i] + w[i];
      v[(3 - i) & 7] += t;
      v[(7 - i) & 7] = t + (rotl(a, 36) ^ rotl(a, 30) ^ rotl(a, 25)) + ((a & b) ^ (a & c) ^ (b & c));
    }
  }
  for (int i = 0; i < 8; i++) h[i] += v[i];
}

struct Sha512 {
  u64 h[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
              0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
  uint8_t buf[128];
  u64 len = 0;
  void block(const uint8_t *p) {
    u64 w[16];
    for (int i = 0; i < 16; i++) memcpy(w + i, p + 8 * i, 8), w[i] = __builtin_bswap64(w[i]);
    sha512_compress(h, w);
  }
  void update(const void *p, size_t n) {
    for (size_t i = 0; i < n; i++) {
      buf[len++ % 128] = ((const uint8_t *)p)[i];
      if (len % 128 == 0) block(buf);
    }
  }
  void update(const Bytes &b) { update(b.data(), b.size()); }
  // The padding that follows a message of n bytes.
  static Bytes padding(u64 n) {
    Bytes b((239 - n % 128) % 128 + 17, 0);
    u64 bits = __builtin_bswap64(8 * n);
    b[0] = 0x80;
    memcpy(&b[b.size() - 8], &bits, 8);
    return b;
  }
  void finish(uint8_t out[64]) {
    update(padding(len));
    for (int i = 0; i < 8; i++) {
      u64 x = __builtin_bswap64(h[i]);
      memcpy(out + 8 * i, &x, 8);
    }
  }
};

// AES-256 in counter mode, as the prover's source of random bits and as the expander of keys.
class Stream {
  __m512i key[15], counter;
  alignas(64) u64 buf[32];
  int at = 32;
  template <int I>
  static void expand(__m128i *k) {
    auto mix = [](__m128i a, __m128i t) {
      a = _mm_xor_si128(a, _mm_slli_si128(a, 4));
      a = _mm_xor_si128(a, _mm_slli_si128(a, 8));
      return _mm_xor_si128(a, t);
    };
    k[2 * I] = mix(k[2 * I - 2], _mm_shuffle_epi32(_mm_aeskeygenassist_si128(k[2 * I - 1], 1 << (I - 1)), 0xff));
    if constexpr (I < 7) {
      k[2 * I + 1] = mix(k[2 * I - 1], _mm_shuffle_epi32(_mm_aeskeygenassist_si128(k[2 * I], 0), 0xaa));
      expand<I + 1>(k);
    }
  }

 public:
  explicit Stream(const uint8_t seed[32]) {
    __m128i k[15];
    memcpy(k, seed, 32);
    expand<1>(k);
    for (int i = 0; i < 15; i++) key[i] = _mm512_broadcast_i32x4(k[i]);
    counter = _mm512_set_epi64(0, 3, 0, 2, 0, 1, 0, 0);
  }
  V vector() {
    V x = _mm512_xor_si512(counter, key[0]);
    counter = vadd(counter, _mm512_set_epi64(0, 4, 0, 4, 0, 4, 0, 4));
    for (int r = 1; r < 14; r++) x = _mm512_aesenc_epi128(x, key[r]);
    return _mm512_aesenclast_epi128(x, key[14]);
  }
  u64 word() {
    if (at == 32) {
      for (int i = 0; i < 4; i++) _mm512_store_si512(buf + 8 * i, vector());
      at = 0;
    }
    return buf[at++];
  }
  u64 residue() {
    for (;;)
      if (u64 x = word() >> 28; x < P) return x;
  }
  void fill(void *p, size_t n) {
    for (size_t i = 0; i < n; i += 8) {
      u64 x = word();
      memcpy((uint8_t *)p + i, &x, std::min<size_t>(8, n - i));
    }
  }
};

// The stream of a key: its seed is SHAKE256 of the parameter set's identifier and the key's role.
inline Stream key_stream(const Bytes &id, const std::string &role) {
  Sponge h(136);
  uint8_t seed[32], n = role.size();
  h.absorb(&n, 1), h.absorb(role.data(), n), h.absorb(id), h.pad(), h.squeeze(seed, 32);
  return Stream(seed);
}

}  // namespace fold
