// BLAKE3 (plain, unkeyed) on byte strings; portable C.
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
static const uint32_t IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                               0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
static const uint8_t SG[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
#define RR(x, k) (((x) >> (k)) | ((x) << (32 - (k))))
#define G(a, b, c, d, x, y)                                                                                            \
  v[a] += v[b] + (x);                                                                                                  \
  v[d] = RR(v[d] ^ v[a], 16);                                                                                          \
  v[c] += v[d];                                                                                                        \
  v[b] = RR(v[b] ^ v[c], 12);                                                                                          \
  v[a] += v[b] + (y);                                                                                                  \
  v[d] = RR(v[d] ^ v[a], 8);                                                                                           \
  v[c] += v[d];                                                                                                        \
  v[b] = RR(v[b] ^ v[c], 7);
static inline void cmp(uint32_t cv[8], const uint8_t *blk, uint64_t t, uint32_t len, uint32_t fl) {
  uint32_t m[16], v[16];
  memcpy(m, blk, 64);
  for (int i = 0; i < 8; i++) v[i] = cv[i];
  v[8] = IV[0];
  v[9] = IV[1];
  v[10] = IV[2];
  v[11] = IV[3];
  v[12] = (uint32_t)t;
  v[13] = (uint32_t)(t >> 32);
  v[14] = len;
  v[15] = fl;
  _Pragma("GCC unroll 7") for (int r = 0; r < 7; r++) {
    const uint8_t *s = SG[r];
    G(0, 4, 8, 12, m[s[0]], m[s[1]])
    G(1, 5, 9, 13, m[s[2]], m[s[3]]) G(2, 6, 10, 14, m[s[4]], m[s[5]]) G(3, 7, 11, 15, m[s[6]], m[s[7]])
        G(0, 5, 10, 15, m[s[8]], m[s[9]]) G(1, 6, 11, 12, m[s[10]], m[s[11]]) G(2, 7, 8, 13, m[s[12]], m[s[13]])
            G(3, 4, 9, 14, m[s[14]], m[s[15]])
  }
  for (int i = 0; i < 8; i++) cv[i] = v[i] ^ v[i + 8];
}
static void chunk(const uint8_t *p, size_t n, uint64_t t, int root, uint32_t o[8]) {
  memcpy(o, IV, 32);
  uint32_t f = 1;
  while (n > 64) {
    cmp(o, p, t, 64, f);
    f = 0;
    p += 64;
    n -= 64;
  }
  uint8_t b[64] = {0};
  memcpy(b, p, n);
  cmp(o, b, t, (uint32_t)n, f | 2 | (root ? 8 : 0));
}
static void tree(const uint8_t *p, size_t n, uint64_t t, int root, uint32_t o[8]) {
  if (n <= 1024) {
    chunk(p, n, t, root, o);
    return;
  }
  size_t l = 1024;
  while (2 * l < n) l *= 2;
  uint32_t b[16];
  tree(p, l, t, 0, b);
  tree(p + l, n - l, t + l / 1024, 0, b + 8);
  memcpy(o, IV, 32);
  cmp(o, (uint8_t *)b, 0, 64, 4 | (root ? 8 : 0));
}
