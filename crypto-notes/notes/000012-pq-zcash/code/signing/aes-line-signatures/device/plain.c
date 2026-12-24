// The kernels of kernels.s in plain C. Carry-less products are integer products of words with holes (T. Pornin's method).
#include "device.h"
#define ROR(x, n) ((x) >> (n) | (x) << (32 - (n)))
#define G(a, b, c, d, x, y) a += b + m[x], d = ROR(d ^ a, 16), c += d, b = ROR(b ^ c, 12), a += b + m[y], d = ROR(d ^ a, 8), c += d, b = ROR(b ^ c, 7)
#define ROUND(a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q) G(v0, v4, v8, vc, a, b), G(v1, v5, v9, vd, c, d), G(v2, v6, va, ve, e, f), G(v3, v7, vb, vf, g, h), \
  G(v0, v5, va, vf, i, j), G(v1, v6, vb, vc, k, l), G(v2, v7, v8, vd, n, o), G(v3, v4, v9, ve, p, q);
void hc(u64 *out, const u64 *in, u32 lo, u32 hi) { const u32 *w = (const u32 *)in, *m = w + 8; u32 *o = (u32 *)out;
  u32 v0 = w[0], v1 = w[1], v2 = w[2], v3 = w[3], v4 = w[4], v5 = w[5], v6 = w[6], v7 = w[7], v8 = 0x6A09E667, v9 = 0xBB67AE85, va = 0x3C6EF372, vb = 0xA54FF53A, vc = lo, vd = hi << 1 >> 1, ve = 64, vf = 27;
  ROUND(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15) ROUND(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8) ROUND(3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1) ROUND(10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6)
  ROUND(12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4) ROUND(9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7) ROUND(11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13)
  o[0] = v0 ^ v8, o[1] = v1 ^ v9, o[2] = v2 ^ va, o[3] = v3 ^ vb, o[4] = v4 ^ vc, o[5] = v5 ^ vd; if (hi >> 31) o[6] = v6 ^ ve, o[7] = v7 ^ vf; }
u32 search(const u64 *in, u32 hi) { u64 w[12], o[3]; copy(w, in, 96); for (;; w[11]++) { hc(o, w, 0, hi); if (!(o[1] >> 56 | (o[2] & 15))) return w[11]; } }
#define P(q, z) (u64)(a & 0x11111111u << q) * (b & 0x11111111u << ((z - q) & 3))
#define Z(z) ((P(0, z) ^ P(1, z) ^ P(2, z) ^ P(3, z)) & 0x1111111111111111 << z)
static __attribute__((noinline)) u64 cl(u32 a, u32 b) { return Z(0) | Z(1) | Z(2) | Z(3); }
void kma(u64 *o, const u64 *a, const u64 *b) { u64 l = cl(*a, *b), h = cl(*a >> 32, *b >> 32), c = cl(*a ^ *a >> 32, *b ^ *b >> 32) ^ l ^ h;
  l ^= c << 32; h ^= c >> 32; h ^= h >> 60 ^ h >> 61 ^ h >> 63; *o ^= l ^ h ^ h << 1 ^ h << 3 ^ h << 4; }
void g64(u64 *w, const u64 *t, u32 n) { u64 x = *w, r = 0; for (n *= 4; n--; x >>= 1) r ^= *t++ & -(x & 1); *w = r; }
static void add(u64 *l, const u64 *d, int lw) { for (int n = 55, k = 12; n > 0; n -= k, k = 12 - lw, l += lw) for (const u64 *e = d + (n < k ? n : k); d < e;) *l++ ^= *d++; }
void addleaf3(u64 *l, const u64 *d) { add(l, d, 3); } void addleaf4(u64 *l, const u64 *d) { add(l, d, 4); }
