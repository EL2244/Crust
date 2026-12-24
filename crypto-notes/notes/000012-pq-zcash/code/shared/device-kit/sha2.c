// The constants of sha2.h and, with -DPLAIN_C, the block functions in C.
#include "sha2.h"
const u32 SHA256_IV[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
const u32 SHA512_IV[16] = {0x6a09e667, 0xf3bcc908, 0xbb67ae85, 0x84caa73b, 0x3c6ef372, 0xfe94f82b, 0xa54ff53a, 0x5f1d36f1,
                           0x510e527f, 0xade682d1, 0x9b05688c, 0x2b3e6c1f, 0x1f83d9ab, 0xfb41bd6b, 0x5be0cd19, 0x137e2179};
#ifdef PLAIN_C
#include "sha2_k.h"
static inline u64 r64(u64 x, int n) { return x >> n | x << (64 - n); }
void sha512_block(u32 *out, const u32 *in, const u32 *m) {
  u64 w[16], s[8];
  for (int i = 0; i < 8; i++) s[i] = (u64)in[2 * i] << 32 | in[2 * i + 1];
  for (int t = 0; t < 80; t++) {
    u64 x, a = s[0], e = s[4];
    if (t < 16) x = (u64)m[2 * t] << 32 | m[2 * t + 1];
    else { u64 p = w[(t + 1) & 15], q = w[(t + 14) & 15]; x = w[t & 15] + (r64(p, 1) ^ r64(p, 8) ^ p >> 7) + w[(t + 9) & 15] + (r64(q, 19) ^ r64(q, 61) ^ q >> 6); }
    w[t & 15] = x;
    u64 u = s[7] + (r64(e, 14) ^ r64(e, 18) ^ r64(e, 41)) + ((e & s[5]) ^ (~e & s[6])) + K512[t] + x;
    u64 v = (r64(a, 28) ^ r64(a, 34) ^ r64(a, 39)) + ((a & s[1]) ^ (a & s[2]) ^ (s[1] & s[2]));
    for (int i = 7; i; i--) s[i] = s[i - 1];
    s[4] += u; s[0] = u + v;
  }
  for (int i = 0; i < 8; i++) { u64 x = s[i] + ((u64)in[2 * i] << 32 | in[2 * i + 1]); out[2 * i] = x >> 32; out[2 * i + 1] = x; }
}
#endif
#ifdef PLAIN_C
static inline u32 r32(u32 x, int n) { return x >> n | x << (32 - n); }
#define ROUND(a, b, c, d, e, f, g, h, t) { u32 u = h + (r32(e, 6) ^ r32(e, 11) ^ r32(e, 25)) + (g ^ (e & (f ^ g))) + (u32)(K512[t] >> 32) + w[t]; \
  d += u; h = u + (r32(a, 2) ^ r32(a, 13) ^ r32(a, 22)) + ((a & b) | (c & (a | b))); }
void sha256_block(u32 *out, const u32 *in, const u32 *m) {
  u32 w[64], a = in[0], b = in[1], c = in[2], d = in[3], e = in[4], f = in[5], g = in[6], h = in[7];
  for (int t = 0; t < 16; t++) w[t] = m[t];
  for (int t = 16; t < 64; t++) { u32 p = w[t - 15], q = w[t - 2]; w[t] = w[t - 16] + (r32(p, 7) ^ r32(p, 18) ^ p >> 3) + w[t - 7] + (r32(q, 17) ^ r32(q, 19) ^ q >> 10); }
  for (int t = 0; t < 64; t += 8) {
    ROUND(a, b, c, d, e, f, g, h, t) ROUND(h, a, b, c, d, e, f, g, t + 1) ROUND(g, h, a, b, c, d, e, f, t + 2) ROUND(f, g, h, a, b, c, d, e, t + 3)
    ROUND(e, f, g, h, a, b, c, d, t + 4) ROUND(d, e, f, g, h, a, b, c, t + 5) ROUND(c, d, e, f, g, h, a, b, t + 6) ROUND(b, c, d, e, f, g, h, a, t + 7)
  }
  out[0] = in[0] + a; out[1] = in[1] + b; out[2] = in[2] + c; out[3] = in[3] + d; out[4] = in[4] + e; out[5] = in[5] + f; out[6] = in[6] + g; out[7] = in[7] + h;
}
#endif
