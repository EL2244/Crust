// device.c: the device (SHOW, Check with cells and txid; single party, 12 actions, 5 payees). Keccak, BLAKE3 and ML-KEM (FIPS 203) are written out below. Built by device.py and run.sh.
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned u32; typedef unsigned long long u64; typedef short i16; typedef int i32;
#include "tables.h"
#include "tags.h"
#define NI __attribute__((noinline))
#define FOR(i, n) for (int i = 0; i < (int)(n); i++)
#ifdef ARM
#define MARK(x) (*(volatile u32 *)0x40000000 = (x))
static u32 lw, ln; static volatile u8 *op;
static u8 rb(void) { if (!ln) lw = *(volatile u32 *)0x50000000, ln = 4; u8 b = lw; lw >>= 8; ln--; return b; }
static void wb(u8 b) { *op++ = b; }
static void done(int ok) { *(volatile u32 *)0x60000400 = ok | (u32)(op - (u8 *)0x60000408) << 8; MARK(99); for (;;); }
void *memcpy(void *d, const void *s, unsigned n) { FOR(i, n) ((u8 *)d)[i] = ((const u8 *)s)[i]; return d; }
void *memset(void *d, int c, unsigned n) { FOR(i, n) ((u8 *)d)[i] = c; return d; }
void __aeabi_memcpy(void *d, const void *s, unsigned n) { memcpy(d, s, n); } void __aeabi_memcpy4(void *d, const void *s, unsigned n) { memcpy(d, s, n); } void __aeabi_memcpy8(void *d, const void *s, unsigned n) { memcpy(d, s, n); }
void __aeabi_memclr(void *d, unsigned n) { memset(d, 0, n); } void __aeabi_memclr4(void *d, unsigned n) { memset(d, 0, n); } void __aeabi_memclr8(void *d, unsigned n) { memset(d, 0, n); }
#else
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MARK(x)
static u8 rb(void) { int c = getchar(); return c < 0 ? 0 : c; }
static void wb(u8 b) { putchar(b); }
static void done(int ok) { exit(ok ? 0 : 1); }
#endif
static void rd(u8 *p, int n) { FOR(i, n) p[i] = rb(); }
static void wr(const u8 *p, int n) { FOR(i, n) wb(p[i]); }
static void xr(u8 *d, const u8 *s, int n) { FOR(i, n) d[i] ^= s[i]; }
static int eq(const u8 *a, const u8 *b, int n) { u8 x = 0; FOR(i, n) x |= a[i] ^ b[i]; return !x; }
static void need(int c) { if (!c) done(0); }
// ---- Keccak
#define RL(x, n) ((x) << (n) | (x) >> (64 - (n)))
#define ROW(o, a, b, c, d, e, ra, rb_, rc, rd_, re) { u64 b0 = s[a] ^ D[a % 5], b1 = s[b] ^ D[b % 5], b2 = s[c] ^ D[c % 5], b3 = s[d] ^ D[d % 5], b4 = s[e] ^ D[e % 5]; \
  if (ra) b0 = RL(b0, ra ? ra : 1); b1 = RL(b1, rb_); b2 = RL(b2, rc); b3 = RL(b3, rd_); b4 = RL(b4, re); \
  t[o] = b0 ^ (~b1 & b2); t[o + 1] = b1 ^ (~b2 & b3); t[o + 2] = b2 ^ (~b3 & b4); t[o + 3] = b3 ^ (~b4 & b0); t[o + 4] = b4 ^ (~b0 & b1); }
static NI void kround(const u64 *s, u64 *t, u64 rc) { u64 C[5], D[5];
#pragma unroll
  FOR(i, 5) C[i] = s[i] ^ s[i + 5] ^ s[i + 10] ^ s[i + 15] ^ s[i + 20];
#pragma unroll
  FOR(i, 5) D[i] = C[(i + 4) % 5] ^ RL(C[(i + 1) % 5], 1);
  ROW(0, 0, 6, 12, 18, 24, 0, 44, 43, 21, 14) t[0] ^= rc;
  ROW(5, 3, 9, 10, 16, 22, 28, 20, 3, 45, 61) ROW(10, 1, 7, 13, 19, 20, 1, 6, 25, 8, 18)
  ROW(15, 4, 5, 11, 17, 23, 27, 36, 10, 15, 56) ROW(20, 2, 8, 14, 15, 21, 62, 55, 39, 41, 2) }
static NI void kf(u64 *s) { u64 t[25]; for (int r = 0; r < 24; r += 2) kround(s, t, RC[r]), kround(t, s, RC[r + 1]); }
typedef struct { u64 s[25]; u32 p, r; } sp;
static void kinit(sp *h, int r) { FOR(i, 25) h->s[i] = 0; h->p = 0; h->r = r; }
static NI void ab(sp *h, const u8 *x, int n) { u8 *s = (u8 *)h->s; u32 p = h->p, r = h->r; FOR(i, n) { s[p++] ^= x[i]; if (p == r) kf(h->s), p = 0; } h->p = p; }
static void fin(sp *h, u8 pad) { u8 *s = (u8 *)h->s; s[h->p] ^= pad; s[h->r - 1] ^= 128; h->p = h->r; }
static NI void sq(sp *h, u8 *o, int n) { u8 *s = (u8 *)h->s; u32 p = h->p, r = h->r; FOR(i, n) { if (p == r) kf(h->s), p = 0; o[i] = s[p++]; } h->p = p; }
static sp G;   // the one sponge
#define A_(x, n) ab(&G, x, n)
// ---- BLAKE3 (streaming, at most 8 chunks)
typedef struct { u32 cv[8], m[16], st[3][8]; u8 n, nb, nc, ns; } b3;
#define RR(x, n) ((x) >> (n) | (x) << (32 - (n)))
#define GB(a, b, c, d, i) v[a] += v[b] + m[q[i]]; v[d] = RR(v[d] ^ v[a], 16); v[c] += v[d]; v[b] = RR(v[b] ^ v[c], 12); v[a] += v[b] + m[q[i + 1]]; v[d] = RR(v[d] ^ v[a], 8); v[c] += v[d]; v[b] = RR(v[b] ^ v[c], 7);
static NI void bc(u32 *cv, const u32 *m, u32 ctr, u32 len, u32 fl) { u32 v[16];
#pragma unroll
  FOR(i, 8) v[i] = cv[i];
#pragma unroll
  FOR(i, 4) v[8 + i] = IV[i];
  v[12] = ctr; v[13] = 0; v[14] = len; v[15] = fl;
  FOR(r, 7) { const u8 *q = SG[r]; GB(0,4,8,12,0) GB(1,5,9,13,2) GB(2,6,10,14,4) GB(3,7,11,15,6) GB(0,5,10,15,8) GB(1,6,11,12,10) GB(2,7,8,13,12) GB(3,4,9,14,14) }
#pragma unroll
  FOR(i, 8) cv[i] = v[i] ^ v[8 + i]; }
static void bpar(b3 *h, u32 fl) { h->ns--; FOR(i, 8) h->m[i] = h->st[h->ns][i], h->m[8 + i] = h->cv[i], h->cv[i] = IV[i]; bc(h->cv, h->m, 0, 64, 4 | fl); }
static NI void bu(b3 *h, const u8 *x, int n) { FOR(i, n) { if (h->n == 64) {
      bc(h->cv, h->m, h->nc, 64, (h->nb == 0) | (h->nb == 15) << 1); h->n = 0;
      if (++h->nb == 16) { need(h->nc < 7); for (u32 t = ++h->nc; !(t & 1); t >>= 1) bpar(h, 0); FOR(j, 8) h->st[h->ns][j] = h->cv[j], h->cv[j] = IV[j]; h->ns++; h->nb = 0; } }
    ((u8 *)h->m)[h->n++] = x[i]; } }
static void b0(b3 *h, int t) { memcpy(h->cv, CV[t], 32); h->n = h->nc = h->ns = 0; h->nb = 1; }      // the tag block is a table
static void bf(b3 *h, u8 *o) { for (int i = h->n; i < 64; i++) ((u8 *)h->m)[i] = 0;
  bc(h->cv, h->m, h->nc, h->n, (h->nb == 0) | 2 | (h->ns ? 0 : 8)); while (h->ns) bpar(h, h->ns == 1 ? 8 : 0); memcpy(o, h->cv, 32); }
// ---- ML-KEM-1024 (FIPS 203): key generation and encapsulation. Only the public seed and ek decide a branch.
#define KQ 3329
#define FR(z) (u32)((((u64)(z) << 32) + KQ - 1) / KQ)   // the fraction z / q in 32 bits, rounded up
static const u32 RT[128] = {   // FR(17^BitRev7(i) mod q)
  FR(1),FR(1729),FR(2580),FR(3289),FR(2642),FR(630),FR(1897),FR(848),FR(1062),FR(1919),FR(193),FR(797),FR(2786),FR(3260),FR(569),FR(1746),FR(296),FR(2447),FR(1339),FR(1476),FR(3046),FR(56),FR(2240),FR(1333),FR(1426),FR(2094),FR(535),FR(2882),FR(2393),FR(2879),FR(1974),FR(821),
  FR(289),FR(331),FR(3253),FR(1756),FR(1197),FR(2304),FR(2277),FR(2055),FR(650),FR(1977),FR(2513),FR(632),FR(2865),FR(33),FR(1320),FR(1915),FR(2319),FR(1435),FR(807),FR(452),FR(1438),FR(2868),FR(1534),FR(2402),FR(2647),FR(2617),FR(1481),FR(648),FR(2474),FR(3110),FR(1227),FR(910),
  FR(17),FR(2761),FR(583),FR(2649),FR(1637),FR(723),FR(2288),FR(1100),FR(1409),FR(2662),FR(3281),FR(233),FR(756),FR(2156),FR(3015),FR(3050),FR(1703),FR(1651),FR(2789),FR(1789),FR(1847),FR(952),FR(1461),FR(2687),FR(939),FR(2308),FR(2437),FR(2388),FR(733),FR(2337),FR(268),FR(641),
  FR(1584),FR(2298),FR(2037),FR(3220),FR(375),FR(2549),FR(2090),FR(1645),FR(1063),FR(319),FR(2773),FR(757),FR(2099),FR(561),FR(2466),FR(2594),FR(2804),FR(1092),FR(403),FR(1026),FR(1143),FR(2150),FR(2775),FR(886),FR(1722),FR(1212),FR(1874),FR(1029),FR(2110),FR(2935),FR(885),FR(2154)};
static u8 buf[1568]; static i16 tmp[256], acc[256], sec[4][256];      // every coefficient is in [0, 2^15)
static inline u32 mq(u32 x, u32 f) { return (u64)(x * f) * KQ >> 32; }      // x z mod q in [0, q) for f = FR(z), x < 2^20: x f mod 2^32 exceeds 2^32 (x z mod q) / q by less than x < 2^32 / q
static inline u32 lazy(u32 x) { return x - (u32)((u64)x * 1290167 >> 32) * KQ; }      // x mod q in [0, 2q) for any x; the constant is floor(2^32 / q)
static NI void fwd(i16 *f) { const u32 *z = RT + 1; for (int l = 128; l > 1; l >>= 1) for (i16 *p = f; p < f + 256; p += l) { u32 w = *z++;      // Alg. 9; a layer adds at most q, so q + 2 grows to 8q + 2
    for (i16 *e = p + l; p < e; p++) { int t = mq(p[l], w), a = *p; p[l] = a + KQ - t; *p = a + t; } } }
static NI void inv(i16 *f) { const u32 *z = RT + 127; for (int l = 2; l < 256; l <<= 1) for (i16 *p = f; p < f + 256; p += l) { u32 w = *z--;      // Alg. 10 without the factor 1/128; in below 2q, out below q
    for (i16 *e = p + l; p < e; p++) { int a = *p, b = p[l]; *p = mq(a + b, FR(1)); p[l] = mq(b + 2 * KQ - a, w); } } }
#define PAIR(i, c) { int a0 = a[i], a1 = a[i + 1], b0 = b[i], b1 = b[i + 1]; h[i] = lazy(h[i] + a0 * b0 + a1 * (i16)(c)); h[i + 1] = lazy(h[i + 1] + a0 * b1 + a1 * b0); }
static NI void madd(const i16 *b) { const i16 *a = tmp; i16 *h = acc;      // acc += tmp b (Alg. 11), out below 2q; tmp < q, so each sum is below 2^15 (2q + 1) < 2^28
  for (const u32 *z = RT + 64; z < RT + 128; z++, a += 4, b += 4, h += 4) { PAIR(0, mq(b1, *z)) PAIR(2, KQ - mq(b1, *z)) } }      // the second pair's root is minus the first's
static NI void seed(int rate, const u8 *s, int n, u32 x) { u8 c[2] = {x, x >> 8}; kinit(&G, rate); A_(s, 32); A_(c, n); fin(&G, rate == 72 ? 6 : 31); kf(G.s); }      // absorbs s and n bytes of x, then permutes
static NI void entry(const u8 *rho, u32 x) { i16 *a = tmp, *e = tmp + 256; seed(168, rho, 2, x);      // Alg. 7 into tmp
  for (;; kf(G.s)) for (const u8 *p = (u8 *)G.s; p < (u8 *)G.s + 168; p += 3) { int u = p[0] | (p[1] & 15) << 8, v = p[1] >> 4 | p[2] << 4;
    *a = u; a += u < KQ; if (a == e) return; *a = v; a += v < KQ; if (a == e) return; } }
static NI void cbd(i16 *f, const u8 *s, int n) { seed(136, s, 1, n);      // Alg. 8 with eta = 2 on PRF(s, n), plus q: out in [q - 2, q + 2]
  FOR(i, 128) { u32 t = ((u8 *)G.s)[i]; t = (t & 0x55) + (t >> 1 & 0x55); t = (t & 0x33) + 0x22 - (t >> 2 & 0x33); *f++ = KQ - 2 + (t & 15); *f++ = KQ - 2 + (t >> 4); } }
static NI void put(u8 *o, int d) { u32 w = 0, n = 0; FOR(i, 256) { w |= (u32)acc[i] << n; for (n += d; n >= 8; n -= 8) *o++ = w, w >>= 8; } }      // Alg. 5; acc below 2^d
static NI void keygen(const u8 *d) { u8 r[64]; seed(72, d, 1, 4); memcpy(r, G.s, 64); FOR(i, 4) cbd(sec[i], r + 32, i), fwd(sec[i]);
  FOR(i, 4) { cbd(acc, r + 32, 4 + i); fwd(acc); FOR(j, 4) entry(r, j | i << 8), madd(sec[j]); FOR(j, 256) acc[j] = mq(acc[j], FR(1)); put(buf + 384 * i, 12); } memcpy(buf + 1536, r, 32); }
static NI void encaps(const u8 *m, u8 *K) { u8 r[64], rho[32]; kinit(&G, 136); A_(buf, 1568); fin(&G, 6); sq(&G, r, 32); kinit(&G, 72); A_(m, 32); A_(r, 32); fin(&G, 6); sq(&G, r, 64); memcpy(rho, buf + 1536, 32);
  FOR(i, 4) cbd(sec[i], r + 32, i), fwd(sec[i]);
  FOR(n, 5) { int i = n ? n - 1 : 4, d = n ? 11 : 5; FOR(j, 256) acc[j] = 0;      // v first, while ek is still in buf
    FOR(j, 4) { if (n) entry(rho, i | j << 8); else { const u8 *p = buf + 384 * j; for (i16 *a = tmp; a < tmp + 256; a += 2, p += 3) a[0] = p[0] | (p[1] & 15) << 8, a[1] = p[1] >> 4 | p[2] << 4, need(a[0] < KQ && a[1] < KQ); } madd(sec[j]); }
    inv(acc); cbd(tmp, r + 32, 4 + i); if (!n) FOR(j, 256) { int b = -(m[j >> 3] >> (j & 7) & 1); __asm__("" : "+r"(b)); tmp[j] += 1665 & b; }      // the empty asm keeps the mask from becoming a condition
    FOR(j, 256) { u32 x = ((mq(acc[j], FR(3303)) + tmp[j]) << d) + KQ / 2; acc[j] = (u32)((u64)x * 2642262849u >> 43) & ((1 << d) - 1); }      // 3303 = 1/128; Compress: x < 2^25, and ceil(2^43 / q) gives floor(x / q) below 2^31
    put(buf + 352 * i, d); } memcpy(K, r, 32); }
#define NA 12
#define NP 5
typedef const u8 *cw; static const u8 ZZ[32]; static const u16 CL[4] = {0, 32, 128, 512}; static u8 au[32], vr[32], ovk[32], ck[32], nb_[2][32];
static NI void H(int t, u8 *o, cw a, cw b, cw c, cw d) { b3 T; b0(&T, t); bu(&T, a, 32); if (b) bu(&T, b, 32); if (c) bu(&T, c, 32); if (d) bu(&T, d, 32); bf(&T, o); }
static void HL(int t, u8 *o, cw a, int n) { b3 T; b0(&T, t); bu(&T, a, n); bf(&T, o); }
static cw Nn(int i, u64 a) { memset(nb_[i], 0, 32); memcpy(nb_[i], &a, 8); return nb_[i]; }
static void Fd(u8 *o, cw k, int r, cw a, cw b) { H(t_fd, o, k, Nn(0, r), a, b); }
static NI void mask(u8 *x, int n, int r, cw a, cw b) { u32 c[8], d[8], m[16]; memcpy(c, CV[t_sx], 32); memcpy(m, a, 32); memcpy(m + 8, b, 32); bc(c, m, 0, 64, 0); memset(m, 0, 64);
  for (; n > 0; n -= 32, x += 32, r += 8) memcpy(d, c, 32), m[0] = r, bc(d, m, 0, 32, 10), xr(x, (u8 *)d, n < 32 ? n : 32); }
static u8 xt(u8 a) { return a << 1 ^ (-(a >> 7) & 27); }
static NI void tag(u8 *o, cw k, cw nu) { u8 w[32], s[16] = {0}, t[16], rc = 1; Fd(w, k, 7, 0, 0); memcpy(s, nu, 8);      // AES-256, one block, keys on the fly (table S-box: not constant-time with a data cache)
  for (int r = 0;; r++) { u8 *q = w + 16 * (r & 1), *p = w + 28 - 16 * (r & 1); xr(s, q, 16); if (r == 14) break;
    FOR(i, 4) q[i] ^= SB[p[r & 1 ? i : (i + 1) & 3]]; if (!(r & 1)) q[0] ^= rc, rc = xt(rc); for (int i = 4; i < 16; i++) q[i] ^= q[i - 4];
    FOR(i, 16) t[i] = SB[s[i * 5 & 15]]; FOR(i, 16) { u8 *c = t + (i & 12); s[i] = r == 13 ? t[i] : t[i] ^ c[0] ^ c[1] ^ c[2] ^ c[3] ^ xt(t[i] ^ c[(i + 1) & 3]); } } memcpy(o, s, 8); }
static u64 rn(int n) { u64 x = 0; rd((u8 *)&x, n); return x; }
static void pkof(u8 *o, cw ak, cw nk) { H(t_nk, o, nk, 0, 0, 0); H(t_pk, o, ak, o, 0, 0); }
static void inner(u8 *o, int r, cw g) { u8 j[32], a[32]; Fd(j, ck, r, g, 0); j[15] = 128 + VER; memset(j + 16, 0, 16); H(t_key, a, vr, Nn(0, 1), j, 0); H(t_ow, a, au, a, 0, 0); H(t_key, j, vr, Nn(0, 2), j, 0); pkof(j, a, j); Fd(a, ck, r + 1, g, 0); H(t_k, o, a, j, 0, 0); }
static void baton(u8 *o, cw K, cw h, cw cm, u32 x) { u8 a[32]; Fd(o, K, 4, cm, Nn(1, x)); pkof(o, h, o); Fd(a, K, 5, cm, nb_[1]); H(t_k, o, a, o, 0, 0); }      // its kappa
static void dgst(u8 *s, u8 *fp, cw js) { u8 j[32] = {0}; memcpy(j, js, 16); HL(t_se, fp, buf, 1568); H(t_fh, s + 32, j, js + 16, fp, 0); H(t_ff, fp, PARF, s, s + 32, 0); }
static u8 al[NA + 4][32], ak[NA + 4][32], ps[NA][32], ka[NA][32], sp_[NA], hd[NP][156], tx0[512], st[8][32]; static u64 vv[NA]; static b3 M, R; static int left, ml, ns, hr;
static void push(int t, u8 *x, int i) { for (; i & 1; i >>= 1) H(t, x, st[--ns], x, 0, 0); memcpy(st[ns++], x, 32); }
static void root(int t, u8 *x, int n) { int l = 0; memcpy(x, st[--ns], 32); while (!(n >> l & 1)) l++; while (ns) { H(t, x, x, ZZ, 0, 0); while (!(n >> ++l & 1)) H(t, x, x, ZZ, 0, 0); l--; while (ns && n >> (l + 1) & 1) { H(t, x, st[--ns], x, 0, 0); l++; } l++; } }
static void mrd(u8 *p, int n) { need(n <= left); FOR(i, n) { int o = ml - left--; if (!(o & 255)) b0(&M, t_mm); p[i] = rb(); bu(&M, p + i, 1); if (!(~o & 255) || !left) { u8 x[32]; bf(&M, x); push(t_tm, x, o >> 8); } } if (hr) bu(&R, p, n); }
static void cmp(cw y, int n) { u8 x[64]; for (; n > 0; n -= 64, y += 64) mrd(x, n < 64 ? n : 64), need(eq(x, y, n < 64 ? n : 64)); }
static void zeros(int n) { for (; n > 0; n -= 32) cmp(ZZ, n < 32 ? n : 32); }
static NI void check(void) { u8 x[192], id[32], rho[32], K0[32], h0[32], kF[32], A[32], r[64], e0[10]; u64 f[4]; int n = rn(2), t0 = 0, tf = -1; u64 vbal = rn(8), net = 0; rd(id, 32); u64 em = rn(4), w = rn(8), cap = rn(8); rd(rho, 32);
  need(n && n <= NA && w <= MAXV && cap <= w); int c = (n + 3) / 4, no = 0; wr((u8 *)&w, 8); wr((u8 *)&cap, 8);
  FOR(i, 4 * c) { rd(x, 32); H(t_ow, ak[i], au, x, 0, 0); memset(al[i], 0, 32); if (i >= n) continue; sp_[i] = rb(); rd(al[i], 32); vv[i] = rn(8); rd(ps[i], 32); need(sp_[i] < 2 && vv[i] <= MAXV);
    if (sp_[i]) rd(x, 64), H(t_k, ka[i], x, x + 32, 0, 0), H(t_cm, x, ka[i], ps[i], Nn(0, vv[i]), 0), H(t_sp, al[i], al[i], x, 0, 0), net += vv[i]; else no++, net -= vv[i]; }
  need((long long)(net - w) <= (long long)vbal); int np = rn(2); u32 X = rn(3); int thin = rb(), pl[NP + 1]; need(np <= NP && thin < 2 && no == np + 1 && (np || !(X | thin)));
  FOR(i, np + 1) pl[i] = rn(2), need(pl[i] < n && !sp_[pl[i]]), sp_[pl[i]] = 2;
  FOR(i, np) { u8 s[64], fp[32], chi[32], K[32], k[32], cm[32], h[32], wd[32] = {0}, *d = hd[i], *t = (u8 *)tmp, cl = rb(); int u = pl[i], fat = i >= thin, tl = CL[cl & 3]; need(cl < 8 && rb() == VER && (cl > 3 || !fat)); rd(s, 32);
    if (cl > 3) rd(d, 48), rd(buf, 1568), dgst(s, fp, d); else rd(s + 32, 32), H(t_ff, fp, PARF, s, s + 32, 0);
    rd(t, tl); wr(fp, 32); wr((u8 *)(vv + u), 8); wr(t, tl); Fd(chi, ovk, 1, fp, 0); Fd(K, chi, 2, fp, 0); Fd(k, K, 3, ps[u], 0); memcpy(wd, vv + u, 7); if (!i) memcpy(wd + 7, &X, 3);
    if (tl) HL(t_stx, h, t, tl); else memcpy(h, STX0, 32);
    H(t_fr, h, k, fp, wd, h); H(t_k, h, h, s, 0, 0); H(t_cm, cm, h, ps[u], Nn(0, vv[u]), 0); H(t_out, al[u], al[u], cm, 0, 0); mask(wd, 10, 0, k, cm); if (tl) mask(t, tl, 1, k, cm);
    H(t_fl, h, ck, fp, 0, 0); H(t_ow, h, au, h, 0, 0); if (!i) { memcpy(K0, K, 32); memcpy(h0, h, 32); if (X) baton(kF, K, h, cm, X); }
    if (!fat) { memcpy(e0, wd, 10); memcpy(tx0, t, tl); t0 = cl & 3; continue; }
    need(tf < 0 || tf == cl - 4); tf = cl - 4; u8 y[512]; memcpy(y, t, tl); memcpy(d + 80, wd, 10); Fd(d + 122, ck, 13, cm, 0); d[154] = i || !X; d[155] = u; b0(&R, t_sco); mask(h, 32, 4, K, cm); bu(&R, h, 32); H(t_sm, k, ovk, fp, cm, 0); MARK(2); encaps(k, d + 48); MARK(3);
    HL(t_sc, x, buf, 1568); H(t_sx, x, cm, d + 48, x, Nn(0, 3)); xr(chi, x, 32); bu(&R, chi, 32); mask(s, 64, 5, ovk, cm); bu(&R, s, 64); bu(&R, y, tl); bu(&R, buf, 1568); bf(&R, d + 90); }
  int u = pl[np]; inner(x, 8, ps[u]); H(t_cm, x, x, ps[u], Nn(0, vv[u]), 0); H(t_out, al[u], al[u], x, 0, 0); if (X) need(w == cap); else inner(kF, 10, ps[u]);
  if (thin) { MARK(4); rd(r, 32); u32 x0 = rn(3); need(em < x0); baton(r + 32, K0, h0, r, x0); rd(x, 192); HL(t_rk, r, x, 160); H(t_ow, x, au, x + 160, 0, 0); int ok = 0; FOR(i, 4) ok |= eq(x, x + 32 + 32 * i, 32); need(ok);
    rd(x, 32); H(t_A, r, r, x, 0, 0); need(sp_[0] == 1 && eq(ka[0], r + 32, 32) && eq(ps[0], r, 32)); MARK(5); }
  FOR(j, c) { memcpy(x, al[4 * j], 128); memset(x + 128, 0, 32); f[0] = w; f[1] = cap; f[2] = f[3] = 0; if (j == c - 1) H(t_f, x + 128, kF, (u8 *)f, 0, 0); HL(t_B, r, x, 160); f[0] = rn(8); f[1] = rb(); f[2] = em; H(t_L, r + 32, r, rho, (u8 *)f, 0);
    rd(x, 32); f[0] = f[2] = 0; f[1] = c; H(t_rng, x, x, (u8 *)f, 0, 0); memcpy(x + 32, ak[4 * j], 128); HL(t_rk, x, x, 160); H(t_A, A, x, r + 32, 0, 0); rd(x, 32); need(eq(x, A, 32)); push(t_ta, x, j); }
  root(t_ta, kF, c); MARK(6); int mark = !eq(id, ZZ, 32), nf = np - thin + mark; if (tf < 0) tf = 0; int el = 1734 + CL[tf], end = 64 + CL[t0] + nf * el; ml = left = 32 * rn(2); need(ml == (end + 31) / 32 * 32);
  memset(r, 0, 32); r[0] = VER; r[1] = t0 + 4 * tf; r[2] = nf; if (thin) r[4] = pl[0], mask(r + 4, 2, 7, K0, A), memcpy(r + 6, e0, 10); else mask(r + 4, 2, 23, ck, A), mask(r + 6, 10, 31, ck, A);
  memcpy(r + 16, &w, 7); memcpy(r + 23, vv + u, 7); r[30] = u; mask(r + 16, 16, 7, ck, A); mask(r + 32, 32, 15, ck, A); cmp(r, 64); cmp(tx0, CL[t0]);
  FOR(i, nf) { u8 *d = hd[thin]; for (int j = thin; j < np; j++) { int z = 154; while (z > 122 && hd[j][z] == d[z]) z--; if (hd[j][z] < d[z]) d = hd[j]; } d[154] = 2;      // the lead payee first, then the rest by a key under ck
    Fd(rho, A, 6, Nn(1, i + 1), 0); if (thin + i == np) { tag(x, ck, rho); cmp(x, 8); zeros(el - 8); break; }
    tag(x, d + 16, rho); memcpy(x + 8, d, 16); mask(x + 8, 16, 2, d + 16, rho); x[24] = x[26] = d[155]; x[25] = x[27] = 0; mask(x + 24, 2, 6, d + 48, rho); mask(x + 26, 2, 2, ovk, rho); memcpy(x + 28, d + 80, 10); cmp(x, 38);
    b0(&R, t_sco); hr = 1; for (int k = el - 38; k > 0; k -= 64) mrd(x, k < 64 ? k : 64); hr = 0; bf(&R, x); need(eq(x, d + 90, 32)); }
  zeros(left); memset(x, 0, 128); x[0] = n; memcpy(x + 8, &vbal, 8); x[16] = 1; x[32] = c; x[40] = ml / 32; x[41] = ml >> 13; memcpy(x + 64, id, 32); root(t_tm, x + 128, (ml + 255) / 256); memcpy(x + 160, kF, 32); HL(t_m, x, x, 192); MARK(7); wr(x, 32); }
static NI void show(void) { u8 ik[32], j[32] = {0}, d[48], s[64], x[32]; rd(j, 16); memcpy(d, j, 16); H(t_sk, ik, vr, PARF, ZZ, ZZ); H(t_sk, x, ik, PARF, Nn(0, 3), j); MARK(2); keygen(x); MARK(3);
  H(t_sk, x, ik, PARF, Nn(0, 7), j); H(t_ow, x, au, x, 0, 0); H(t_sk, s, vr, PARF, Nn(0, 9), ZZ); pkof(s, x, s); j[17] = 16; H(t_sk, x, ik, PARF, Nn(0, 5), j); H(t_sk, d + 16, ik, PARF, Nn(0, 6), Nn(1, x[0] | (x[1] & 15) << 8)); dgst(s, x, d); wr(x, 32); }      // q = 2^12
static void run(const u8 *sd) { H(t_key, vr, sd, Nn(0, 4), ZZ, 0); H(t_hv, au, vr, 0, 0, 0); H(t_au, au, sd, au, 0, 0); H(t_sk, ovk, vr, PARF, Nn(0, 1), ZZ); H(t_sk, ck, vr, PARF, Nn(0, 2), ZZ); if (rb()) check(); else show(); done(1); }
#ifdef ARM
void _start(void) { op = (u8 *)0x60000408; MARK(1); run((u8 *)0x60000000); }
#else
int main(void) { u8 s[32]; rd(s, 32); run(s); }
#endif
