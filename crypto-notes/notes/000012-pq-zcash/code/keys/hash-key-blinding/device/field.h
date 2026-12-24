// GF(2^128) in the basis of the format, and the products on bit planes. kernels.s replaces the functions marked KERNEL on the device.
typedef struct { u32 w[4]; } F;
#include "tables.h"
#define FOR(i, n) for (u32 i = 0; i < (u32)(n); i++)
#define NI __attribute__((noinline))
static const F ONE = {{1}}, ZERO;
static inline void add(F *r, const F *a) { FOR(i, 4) r->w[i] ^= a->w[i]; }
static inline F sum(const F *a, const F *b) { F r = *a; add(&r, b); return r; }
static inline u32 nonzero(const F *a) { return a->w[0] | a->w[1] | a->w[2] | a->w[3]; }
void mul(F *r, const F *a, const F *b);                      // KERNEL  r = a b
void mad(F *r, const F *a, const F *b);                      // KERNEL  r += a b
void sqr(F *r, u32 n);                                       // KERNEL  r = r^(2^n)
void scatter(F *r, u32 bits, const F *e);                    // KERNEL  r[l] += bit l times e, l < 32
void gather(F *r, const F *t, const u32 *bits, u32 words);   // KERNEL  r = sum of t[l] over the set bits l
void planes(u32 *a, u32 *b, u32 n, const u32 *m, u32 how);   // KERNEL  n groups of 16 planes: a += m b; how & 1: then b += a; how & 2: m lies in GF(2^8)
void polys(u32 *c);                                          // KERNEL  two columns, from planes to pairs of words
void blocks(void *d, const void *s, u32 n);                  // KERNEL  copies n times 32 bytes
static inline void mulx(F *a) {   // times x
#if SHAKE
  u32 c = -(a->w[3] >> 31) & 0x87; a->w[3] = a->w[3] << 1 | a->w[2] >> 31; a->w[2] = a->w[2] << 1 | a->w[1] >> 31; a->w[1] = a->w[1] << 1 | a->w[0] >> 31; a->w[0] = a->w[0] << 1 ^ c;
#else
  for (u32 i = 0; i < 4; i += 2) { u32 c = -(a->w[i + 1] >> 31) & 0x1b; a->w[i + 1] = a->w[i + 1] << 1 | a->w[i] >> 31; a->w[i] = a->w[i] << 1 ^ c; }
#endif
}
// symbol k of a group of four: byte k of each plane
static NI void get(F *r, const u32 *g, u32 k) { FOR(p, 16) ((u8 *)r)[p] = ((const u8 *)g)[4 * p + k]; }
static NI void put(u32 *g, u32 k, const F *r) { FOR(p, 16) ((u8 *)g)[4 * p + k] = ((const u8 *)r)[p]; }
static void val(F *r) { F t = *r; gather(r, VAL, t.w, 4); }
static void unval(F *r) { F t = *r; gather(r, UNVAL, t.w, 4); }
#ifndef KERNELS
static u64 cl32(u32 x, u32 y) {   // integer products of every fourth bit leave room for the carries (T. Pornin's method)
  u64 z[4] = {0}, m = 0x1111111111111111;
  FOR(i, 4) FOR(j, 4) z[(i + j) & 3] ^= (u64)(x & 0x11111111u << i) * (y & 0x11111111u << j);
  return (z[0] & m) | (z[1] & m << 1) | (z[2] & m << 2) | (z[3] & m << 3); }
static void cl64(u64 *o, const u32 *a, const u32 *b) { u64 l = cl32(a[0], b[0]), h = cl32(a[1], b[1]), m = cl32(a[0] ^ a[1], b[0] ^ b[1]) ^ l ^ h; o[0] = l ^ m << 32; o[1] = h ^ m >> 32; }
static u64 red(u64 l, u64 h) { h ^= h >> 60 ^ h >> 61 ^ h >> 63; return l ^ h ^ h << 1 ^ h << 3 ^ h << 4; }   // x^64 = x^4 + x^3 + x + 1
void mul(F *r, const F *a, const F *b) {
  u64 l[2], h[2], m[2], x, y; u32 s[2] = {a->w[0] ^ a->w[2], a->w[1] ^ a->w[3]}, t[2] = {b->w[0] ^ b->w[2], b->w[1] ^ b->w[3]};
  cl64(l, a->w, b->w); cl64(h, a->w + 2, b->w + 2); cl64(m, s, t);
#if SHAKE   // x^128 = x^7 + x^2 + x + 1
  u64 p = h[0] ^ m[1] ^ l[1] ^ h[1] ^ h[1] >> 63 ^ h[1] >> 62 ^ h[1] >> 57;
  x = l[0] ^ p ^ p << 1 ^ p << 2 ^ p << 7; y = l[1] ^ m[0] ^ l[0] ^ h[0] ^ h[1] ^ h[1] << 1 ^ h[1] << 2 ^ h[1] << 7 ^ p >> 63 ^ p >> 62 ^ p >> 57;
#else       // z^2 = z + x^61
  u64 q = red(h[0], h[1]); x = red(l[0] ^ q << 61, l[1] ^ q >> 3); y = red(m[0] ^ l[0], m[1] ^ l[1]);
#endif
  r->w[0] = x; r->w[1] = x >> 32; r->w[2] = y; r->w[3] = y >> 32; }
void mad(F *r, const F *a, const F *b) { F t; mul(&t, a, b); add(r, &t); }
void sqr(F *r, u32 n) { while (n--) mul(r, r, r); }
void scatter(F *r, u32 bits, const F *e) { FOR(l, 32) FOR(i, 4) r[l].w[i] ^= e->w[i] & -(bits >> l & 1); }
void gather(F *r, const F *t, const u32 *bits, u32 words) { F s = ZERO; FOR(l, 32 * words) FOR(i, 4) s.w[i] ^= t[l].w[i] & -(bits[l / 32] >> l % 32 & 1); *r = s; }
void planes(u32 *a, u32 *b, u32 n, const u32 *m, u32 how) {
  for (; n--; a += 16, b += 16) { u32 t[4][16];
    FOR(j, 4) { t[j][0] = 0; FOR(i, 4) FOR(k, 1 << i) t[j][(1 << i) + k] = t[j][k] ^ b[4 * j + i]; }
    FOR(p, 16) { FOR(j, 4) a[p] ^= t[j][(m[p] >> 8 * j & 63) / 4]; if (how & 1) b[p] ^= a[p]; } } }
void blocks(void *d, const void *s, u32 n) { copy(d, s, 32 * n); }
void polys(u32 *c) { F t[16]; FOR(i, 16) get(t + i, c + i / 4 * 16, i % 4), val(t + i); FOR(i, 64) c[i] = t[i / 4].w[i % 4]; }
#endif
