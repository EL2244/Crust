// The device's operations in constant time, for the Cortex-M4 emulator. Each kernel runs once between two marks.
typedef unsigned char u8; typedef unsigned u32; typedef unsigned long long u64;
#include "hash.h"
#define N __attribute__((noinline))
void clmul(u32 *p, int n);   // m4_clmul.s
#define U _Pragma("unroll")
#define IN static inline __attribute__((always_inline))
// Karatsuba down to words: split writes the 3, 9 or 27 operands, join collects the products
IN void split2(u32 *p, const u32 *a) { p[0] = a[0]; p[2] = a[1]; p[4] = a[0] ^ a[1]; }
IN void join2(u32 *o, const u32 *p) { u32 t = p[1] ^ p[2]; o[0] = p[0]; o[1] = t ^ p[0] ^ p[4]; o[2] = t ^ p[3] ^ p[5]; o[3] = p[3]; }
#define LEVEL(n, h, w) IN void split##n(u32 *p, const u32 *a) { u32 x[h]; U for (int i = 0; i < h; i++) x[i] = a[i] ^ a[h + i]; split##h(p, a); split##h(p + w, a + h); split##h(p + 2 * w, x); } \
  IN void join##n(u32 *o, const u32 *p) { u32 m[n]; join##h(o, p); join##h(o + n, p + w); join##h(m, p + 2 * w); \
    U for (int i = 0; i < h; i++) { u32 t = o[h + i] ^ o[n + i]; o[h + i] = t ^ o[i] ^ m[i]; o[n + i] = t ^ o[n + h + i] ^ m[h + i]; } }
LEVEL(4, 2, 6)
LEVEL(8, 4, 18)
static inline void reduce(u32 *o, u32 *t) {
#pragma unroll
  for (int i = 15; i >= 8; i--) { u32 h = t[i]; t[i - 8] ^= h ^ h << 2 ^ h << 5 ^ h << 10; u32 c = h >> 30 ^ h >> 27 ^ h >> 22;
    if (i < 15) t[i - 7] ^= c; else t[0] ^= c ^ c << 2 ^ c << 5 ^ c << 10; }
#pragma unroll
  for (int i = 0; i < 8; i++) o[i] = t[i];
}
N void product(u32 *o, const u32 *a, const u32 *b) { u32 p[54], t[16]; split8(p, a); split8(p + 1, b); clmul(p, 27); join8(t, p); reduce(o, t); }
static inline u32 spread(u32 x) { x = (x | x << 8) & 0x00ff00ff; x = (x | x << 4) & 0x0f0f0f0f; x = (x | x << 2) & 0x33333333; return (x | x << 1) & 0x55555555; }
N void sq(u32 *o, const u32 *a) { u32 t[16];
#pragma unroll
  for (int i = 0; i < 8; i++) t[2 * i] = spread(a[i] & 0xffff), t[2 * i + 1] = spread(a[i] >> 16);
  reduce(o, t); }
N void mulx(u32 *o, const u32 *a) { u32 c = -(a[7] >> 31) & 0x425;
#pragma unroll
  for (int i = 0; i < 8; i++) { u32 x = a[i]; o[i] = x << 1 ^ c; c = x >> 31; } }
N void add(u32 *o, const u32 *a, const u32 *b) {
#pragma unroll
  for (int i = 0; i < 8; i++) o[i] = a[i] ^ b[i]; }
N void hankel(u32 *y, const u32 *T, const u32 *s) {   // T s for a cap: 36 products in GF(2^64)
  for (int i = 0; i < 4; i++) { u32 a[4], p[54];
    for (int l = 0; l < 9; l++) split2(p + 6 * l, T + 2 * (i + l)), split2(p + 6 * l + 1, s + 2 * l);
    clmul(p, 27); U for (int k = 6; k < 54; k++) p[k % 6] ^= p[k];
    join2(a, p);
    u32 c = a[2] ^ a[3] >> 31 ^ a[3] >> 29 ^ a[3] >> 28;
    y[2 * i] = a[0] ^ c ^ c << 1 ^ c << 3 ^ c << 4; y[2 * i + 1] = a[1] ^ a[3] ^ a[3] << 1 ^ a[3] << 3 ^ a[3] << 4 ^ a[2] >> 31 ^ a[2] >> 29 ^ a[2] >> 28; } }
N void transpose(u32 (*o)[8], u32 (*a)[8]) {   // 256 x 256 bits, in 64 squares of 32
  for (int r = 0; r < 8; r++) for (int c = 0; c < 8; c++) { u32 x[32];
    for (int i = 0; i < 32; i++) x[i] = a[32 * r + i][c];
    for (u32 h = 16; h > 0; h /= 2) { const u32 clear = ~0u / ((1u << h) + 1); for (u32 p = 0; p < 16; p++) { const u32 lo = p + (p & -h), d = (x[lo] >> h ^ x[lo + h]) & clear; x[lo] ^= d << h; x[lo + h] ^= d; } }
    for (int i = 0; i < 32; i++) o[32 * c + i][r] = x[i]; } }
void hc(u32 *o, const u32 *cv, const u32 *m, u32 t, u32 len_flags);   // the compression of shared/aes-signer, in assembly
void _start(void) {
  volatile u32 *mark = (u32 *)0x40000000; u32 *in = (u32 *)0x50030000, *o = (u32 *)0x50000000; u64 *h = (u64 *)(o + 48);
  for (int i = 0; i < 8; i++) h[i] = IV2[i];
  h[0] ^= 0x01010040;
  *mark = 0; product(o, in, in + 8); *mark = 1; sq(o + 8, in); *mark = 2; mulx(o + 16, in); *mark = 3; add(o + 24, in, in + 8); *mark = 4; hankel(o + 32, in, in + 24);
  *mark = 5; hc(o + 40, IV, in, 0, 64 | 11 << 8); *mark = 6; b2_block(h, (u64 *)in, 128, 1); *mark = 7; transpose((void *)(o + 64), (void *)in); *mark = 99;
}
