// Keccak-p[1600], one state or eight at once; SHAKE256, TurboSHAKE256 and a counter-mode stream.
#pragma once
#include <immintrin.h>
#include <cstdint>
#include <cstring>
#include <vector>
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t i64;
typedef unsigned __int128 u128;
typedef __int128 i128;
typedef std::vector<u8> Bytes;
typedef u64 U8x __attribute__((vector_size(64)));  // eight 64-bit lanes

template <class T> static inline T rol(T x, int n) { return n ? (x << n) | (x >> (64 - n)) : x; }

static inline u64 xor3(u64 a, u64 b, u64 c) { return a ^ b ^ c; }
static inline u64 chi(u64 a, u64 b, u64 c) { return a ^ (~b & c); }
static inline U8x xor3(U8x a, U8x b, U8x c) { return (U8x)_mm512_ternarylogic_epi64((__m512i)a, (__m512i)b, (__m512i)c, 0x96); }
static inline U8x chi(U8x a, U8x b, U8x c) { return (U8x)_mm512_ternarylogic_epi64((__m512i)a, (__m512i)b, (__m512i)c, 0xd2); }

template <class T> static inline void keccak(T* s, int rounds) {
  static const u64 RC[24] = {0x1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001,
    0x8000000080008081, 0x8000000000008009, 0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b,
    0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008};
  constexpr int RO[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
  T a[25], b[25], c[5], d[5];
  for (int i = 0; i < 25; i++) a[i] = s[i];
  for (int r = 24 - rounds; r < 24; r++) {
#pragma GCC unroll 5
    for (int x = 0; x < 5; x++) c[x] = xor3(xor3(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20]);
#pragma GCC unroll 5
    for (int x = 0; x < 5; x++) d[x] = rol(c[x], 1);
#pragma GCC unroll 25
    for (int i = 0; i < 25; i++) b[i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)] = rol(xor3(a[i], c[(i + 4) % 5], d[(i + 1) % 5]), RO[i]);
#pragma GCC unroll 25
    for (int i = 0; i < 25; i++) a[i] = chi(b[i], b[i - i % 5 + (i + 1) % 5], b[i - i % 5 + (i + 2) % 5]);
    a[0] ^= RC[r];
  }
  for (int i = 0; i < 25; i++) s[i] = a[i];
}

// A sponge of rate 136 bytes: SHAKE256 with 24 rounds and suffix 0x1f, TurboSHAKE256 with 12.
struct Sponge {
  u64 s[25] = {0};
  int rounds, pos = 0;
  explicit Sponge(int r) : rounds(r) {}
  Sponge& absorb(const void* p, size_t n) {
    const u8* m = (const u8*)p;
    for (; n; n--, m++) {
      if (pos == 0 && n >= 136) {
        for (int i = 0; i < 17; i++) { u64 w; memcpy(&w, m + 8 * i, 8); s[i] ^= w; }
        keccak(s, rounds); m += 135; n -= 135; continue;
      }
      ((u8*)s)[pos++] ^= *m;
      if (pos == 136) keccak(s, rounds), pos = 0;
    }
    return *this;
  }
  Sponge& absorb(const Bytes& b) { return absorb(b.data(), b.size()); }
  Sponge& finish(u8 suffix) { ((u8*)s)[pos] ^= suffix; ((u8*)s)[135] ^= 0x80; keccak(s, rounds); pos = 0; return *this; }
  void squeeze(void* p, size_t n) {
    for (u8* o = (u8*)p; n;) {
      if (pos == 136) keccak(s, rounds), pos = 0;
      size_t t = n < size_t(136 - pos) ? n : 136 - pos;
      memcpy(o, (u8*)s + pos, t); o += t; pos += t; n -= t;
    }
  }
  u64 next() { u64 x; squeeze(&x, 8); return x; }
  u32 next32() { u32 x; squeeze(&x, 4); return x; }
};

// Pseudorandom words: block i is TurboSHAKE256(key, label, i), eight blocks at a time.
struct Stream {
  u64 key[4], label, ctr = 0;
  alignas(64) u64 buf[25 * 8];
  int at = 136;
  u64 bits = 0; int nbits = 0;
  Stream(const u8* k, u64 l) : label(l) { memcpy(key, k, 32); }
  void refill() {
    U8x* s = (U8x*)buf;
    for (int i = 0; i < 25; i++) s[i] = U8x{};
    for (int i = 0; i < 4; i++) s[i] += key[i];
    s[4] += label; s[5] = U8x{0, 1, 2, 3, 4, 5, 6, 7} + ctr; s[6] += 0x0b; s[16] += 1ULL << 63;
    keccak(s, 12); ctr += 8; at = 0;
  }
  u64 next() { if (at == 136) refill(); return buf[at++]; }
  u64 take(int n) {  // n <= 32 bits
    if (nbits < n) bits = next(), nbits = 64;
    u64 x = bits & ((1ULL << n) - 1); bits >>= n; nbits -= n; return x;
  }
  u64 below(u64 m) { int sh = __builtin_clzll(m); for (;;) { u64 x = next() >> sh; if (x < m) return x; } }
  int ternary() { for (;;) { int x = take(2); if (x < 3) return x - 1; } }  // uniform in {-1, 0, 1}
};
