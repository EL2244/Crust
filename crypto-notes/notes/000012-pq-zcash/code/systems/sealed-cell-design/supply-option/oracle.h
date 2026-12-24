// oracle.h: the uses of G outside the row proof, as counter-mode BLAKE2b-512 with a tag in the personalization.
#pragma once
#include <cstdint>
#include <cstring>
#include <vector>

static const uint64_t BLAKE2B_IV[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                                       0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
inline void blake2b_block(uint64_t* h, const uint8_t* block, uint64_t count, bool last) {
  static const uint8_t sigma[10][16] = {
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
      {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4}, {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
      {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13}, {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
      {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11}, {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
      {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5}, {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}};
  uint64_t v[16], m[16];
  memcpy(m, block, 128); memcpy(v, h, 64); memcpy(v + 8, BLAKE2B_IV, 64);
  v[12] ^= count; if (last) v[14] = ~v[14];
  auto rot = [](uint64_t x, int n) { return x >> n | x << (64 - n); };
  auto g = [&](int a, int b, int c, int d, uint64_t x, uint64_t y) {
    v[a] += v[b] + x; v[d] = rot(v[d] ^ v[a], 32); v[c] += v[d]; v[b] = rot(v[b] ^ v[c], 24);
    v[a] += v[b] + y; v[d] = rot(v[d] ^ v[a], 16); v[c] += v[d]; v[b] = rot(v[b] ^ v[c], 63);
  };
  for (int r = 0; r < 12; r++) {
    const uint8_t* s = sigma[r % 10];
    for (int i = 0; i < 4; i++) g(i, 4 + i, 8 + i, 12 + i, m[s[2 * i]], m[s[2 * i + 1]]);
    for (int i = 0; i < 4; i++) g(i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, m[s[8 + 2 * i]], m[s[9 + 2 * i]]);
  }
  for (int i = 0; i < 8; i++) h[i] ^= v[i] ^ v[8 + i];
}

// n bytes of G(tag; x): output i has the salt (i, n) and the personalization (G, tag, network byte)
inline void oracle_g(const char* tag, const void* x, size_t len, void* out, size_t n) {
  for (uint64_t i = 0; 64 * i < n; i++) {
    uint64_t h[8] = {}, parameters[8] = {0x01010040, 0, 0, 0, i, n};
    uint8_t block[128] = {}, *personal = (uint8_t*)(parameters + 6);
    personal[0] = 'G'; memcpy(personal + 1, tag, strlen(tag)); personal[15] = 0x74;
    for (int k = 0; k < 8; k++) h[k] = BLAKE2B_IV[k] ^ parameters[k];
    size_t at = 0;
    for (; len - at > 128; at += 128) blake2b_block(h, (const uint8_t*)x + at, at + 128, false);
    memcpy(block, (const uint8_t*)x + at, len - at);
    blake2b_block(h, block, len, true);
    memcpy((uint8_t*)out + 64 * i, h, n - 64 * i < 64 ? n - 64 * i : 64);
  }
}
