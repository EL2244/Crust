// keccak.h: Keccak-f on one state, and the hash calls of the wallet proof.
// Every call is SHAKE128 of 167 bytes: 20 lanes of data, a 7-byte tag, the padding byte 0x9f, and four zero lanes.
#pragma once
#include "field.h"

namespace wallet {
inline constexpr u64 ROUND_CONSTANT[24] = {
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
    0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
    0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008};
inline constexpr int ROTATION[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};

inline u64 hash_calls = 0;  // calls of keccak_f and of the kernels that run it, for counting

inline void keccak_f(u64* a) {
  auto rotate = [](u64 x, int r) { return x << r | x >> (-r & 63); };
  hash_calls++;
  for (u64 constant : ROUND_CONSTANT) {
    u64 c[5], b[25];
    for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
#pragma GCC unroll 5
    for (int x = 0; x < 5; x++) {
      u64 d = c[(x + 4) % 5] ^ rotate(c[(x + 1) % 5], 1);
#pragma GCC unroll 5
      for (int y = 0; y < 5; y++) b[y + 5 * ((2 * x + 3 * y) % 5)] = rotate(a[x + 5 * y] ^ d, ROTATION[x + 5 * y]);
    }
#pragma GCC unroll 25
    for (int i = 0; i < 25; i++) a[i] = b[i] ^ (~b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]);
    a[0] ^= constant;
  }
}

enum { MESSAGE_LANES = 16, TAG_LANE = 20 };
// Kinds 1 to 4 are the verifier's calls; the others name the format or serve the prover alone.
enum Kind : u64 { LENGTHS = 0, STEP = 1, COLUMN = 2, NODE = 3, SEED = 4, MASK = 5, INPUT = 6, SHAPE = 7, CIRCUIT = 8, WITNESS = 9, EXPANDED = 10, SALT = 11 };
inline constexpr u64 tag(u64 kind, u64 number, u64 index = 0) { return index | kind << 32 | number << 40 | 0x9full << 56; }

using Digest = std::array<u64, 4>;
// Absorbs n words, 16 a call, into the state s.
inline void chain(Digest& s, u64 kind, const u64* w, size_t n) {
  for (size_t o = 0, j = 0; o < n; o += MESSAGE_LANES, j++) {
    u64 x[25] = {s[0], s[1], s[2], s[3]};
    for (size_t i = 0; i < MESSAGE_LANES && o + i < n; i++) x[4 + i] = w[o + i];
    x[TAG_LANE] = tag(kind, 0, j);
    keccak_f(x);
    memcpy(s.data(), x, 32);
  }
}
}  // namespace wallet
