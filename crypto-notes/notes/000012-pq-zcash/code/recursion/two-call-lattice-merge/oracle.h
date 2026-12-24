// The hash h, the oracle G and the two kinds of challenge.
#pragma once
#include <array>

#include "blake3.h"
#include "gaussian_table.h"
#include "ring.h"

typedef std::vector<u8> Bytes;
typedef std::array<u8, 64> Digest;

// ---- h: eight BLAKE2b-512 digests in parallel, and one more of those digests.

INLINE void mix(V& a, V& b, V& c, V& d, V x, V y) {
  a = add(add(a, b), x), d = _mm512_ror_epi64(_mm512_xor_si512(d, a), 32);
  c = add(c, d), b = _mm512_ror_epi64(_mm512_xor_si512(b, c), 24);
  a = add(add(a, b), y), d = _mm512_ror_epi64(_mm512_xor_si512(d, a), 16);
  c = add(c, d), b = _mm512_ror_epi64(_mm512_xor_si512(b, c), 63);
}

// BLAKE2b-512 in each lane, of the first 'bytes' bytes of that lane of 'words'
static void blake2b_lanes(const V* words, size_t bytes, V state[8]) {
  static const u64 IV[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                            0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
  static constexpr u8 ORDER[10][16] = {{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15},
                                       {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
                                       {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4},
                                       {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
                                       {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13},
                                       {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
                                       {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11},
                                       {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
                                       {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5},
                                       {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}};
  for (int i = 0; i < 8; i++) state[i] = splat(IV[i] ^ (i ? 0 : 0x01010040));
  for (size_t done = 0; done < bytes; done += 128, words += 16) {
    bool last = done + 128 >= bytes;
    V v[16];
    UNROLL for (int i = 0; i < 8; i++) v[i] = state[i], v[8 + i] = splat(IV[i]);
    v[12] = splat(IV[4] ^ (last ? bytes : done + 128));
    v[14] = splat(last ? ~IV[6] : IV[6]);
    UNROLL for (int r = 0; r < 12; r++) {
      const u8* s = ORDER[r % 10];
      UNROLL for (int i = 0; i < 4; i++)
        mix(v[i], v[4 + i], v[8 + i], v[12 + i], words[s[2 * i]], words[s[2 * i + 1]]);
      UNROLL for (int i = 0; i < 4; i++)
        mix(v[i], v[4 + (i + 1) % 4], v[8 + (i + 2) % 4], v[12 + (i + 3) % 4], words[s[8 + 2 * i]],
            words[s[9 + 2 * i]]);
    }
    UNROLL for (int i = 0; i < 8; i++) state[i] = _mm512_ternarylogic_epi64(state[i], v[i], v[8 + i], 0x96);
  }
}

// Pad the message with zeros to a positive multiple of 1,024 bytes and deal its 64-bit words to
// eight lanes in turn. The digest is BLAKE2b-512 of the eight lane digests and the length.
static Digest hash(const Bytes& message) {
  size_t padded = (message.size() / 1024 + 1) * 1024;
  Buffer<u8> copy((padded + 16383) / 16384 * 16384);
  memcpy(copy.p, message.data(), message.size());
  memset(copy.p + message.size(), 0, padded - message.size());
  V lanes[8], root[80] = {}, state[8];
  blake2b_lanes((const V*)copy.p, padded / 8, lanes);
  for (int lane = 0; lane < 8; lane++)
    for (int i = 0; i < 8; i++) root[8 * lane + i][0] = lanes[i][lane];
  root[64][0] = message.size();
  blake2b_lanes(root, 520, state);
  Digest out;
  for (int i = 0; i < 8; i++) memcpy(&out[8 * i], &state[i], 8);
  return out;
}

// ---- G: the output stream of BLAKE3 on the name of an entry.

struct Entry {
  blake3_hasher state;
  Entry(const Digest& id, u8 round, const Digest& first, const Digest* second = nullptr) {
    u8 name[193];
    memcpy(name, id.data(), 64), memcpy(name + 65, first.data(), 64);
    name[64] = round;
    if (second) memcpy(name + 129, second->data(), 64);
    blake3_hasher_init(&state);
    blake3_hasher_update(&state, name, second ? 193 : 129);
  }
  void read(u64 offset, void* out, size_t bytes) const {
    blake3_hasher_finalize_seek(&state, offset, (u8*)out, bytes);
  }
};

// n elements of the discrete Gaussian chi, one coefficient from each 32-bit word. Layer 1 is a
// second, independent vector from the same entry.
static Vec test_challenge(const Entry& entry, int n, int layer = 0) {
  Vec psi(n);
  Buffer<u32> words(psi.size());
  entry.read((u64)layer << 40, words.p, 4 * psi.size());
  const V low = _mm512_set1_epi32((1 << 25) - 1);
  for (size_t i = 0; i < psi.size(); i += 16) {
    V word = _mm512_load_si512(words.p + i), bucket = _mm512_srli_epi32(word, 25);
    V row = _mm512_i32gather_epi32(bucket, GAUSS_TABLE, 4);
    __mmask16 own = _mm512_cmplt_epu32_mask(_mm512_and_si512(word, low), _mm512_and_si512(row, low));
    V x = _mm512_mask_blend_epi32(own, _mm512_srli_epi32(row, 25), bucket);
    x = _mm512_sub_epi32(x, _mm512_set1_epi32(64));
    store8(psi.c.p + i, _mm512_cvtepi32_epi64(_mm512_castsi512_si256(x)));
    store8(psi.c.p + i + 8, _mm512_cvtepi32_epi64(_mm512_extracti64x4_epi64(x, 1)));
  }
  return psi;
}

constexpr int WEIGHT = 27;  // w

// 'count' uniform elements with 27 coefficients +-1, each from its own part of the stream:
// four bytes give the signs, and the first 27 distinct bytes after them the positions
static Vec fold_challenge(const Entry& entry, int count) {
  Vec c(count);
  c.zero();
  for (int j = 0; j < count; j++) {
    u8 block[64];
    u64 offset = (u64)j << 24;
    entry.read(offset, block, 64);
    u32 signs;
    memcpy(&signs, block, 4);
    for (int placed = 0, next = 4; placed < WEIGHT;) {
      if (next == 64) entry.read(offset += 64, block, 64), next = 0;
      i64& x = c.at(j, block[next++]);
      if (!x) x = (signs >> placed++ & 1) ? -1 : 1;
    }
  }
  return c;
}

// Row r of the commitment's map A: uniform coefficients modulo q, by rejection from 40 bits
static Vec key_row(const Digest& seed, int r, int n) {
  Digest index{};
  index[0] = r;
  Entry entry(seed, 255, index);
  Vec row(n);
  Bytes stream(5 * row.size() + 8);
  entry.read(0, stream.data(), stream.size());
  u64 spare = 1ULL << 40;
  for (size_t i = 0; i < row.size(); i++) {
    u64 x = 0;
    memcpy(&x, &stream[5 * i], 5);
    for (; x >= Q; spare += 5) entry.read(spare, &x, 5);
    row.c.p[i] = x;
  }
  return row;
}
