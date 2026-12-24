// ML-KEM-1024 as in mlkem.h. Coefficients are unsigned and lazily reduced. No branch depends on data, and only the sampler of the matrix has addresses that do.
#include "mlkem.h"
#include "shake.h"
#define Q 3329
static const u16 ZETA[128] = {   // 17^bitrev7(i) mod Q
  1, 1729, 2580, 3289, 2642, 630, 1897, 848, 1062, 1919, 193, 797, 2786, 3260, 569, 1746,
  296, 2447, 1339, 1476, 3046, 56, 2240, 1333, 1426, 2094, 535, 2882, 2393, 2879, 1974, 821,
  289, 331, 3253, 1756, 1197, 2304, 2277, 2055, 650, 1977, 2513, 632, 2865, 33, 1320, 1915,
  2319, 1435, 807, 452, 1438, 2868, 1534, 2402, 2647, 2617, 1481, 648, 2474, 3110, 1227, 910,
  17, 2761, 583, 2649, 1637, 723, 2288, 1100, 1409, 2662, 3281, 233, 756, 2156, 3015, 3050,
  1703, 1651, 2789, 1789, 1847, 952, 1461, 2687, 939, 2308, 2437, 2388, 733, 2337, 268, 641,
  1584, 2298, 2037, 3220, 375, 2549, 2090, 1645, 1063, 319, 2773, 757, 2099, 561, 2466, 2594,
  2804, 1092, 403, 1026, 1143, 2150, 2775, 886, 1722, 1212, 1874, 1029, 2110, 2935, 885, 2154};
static inline u32 red(u32 x) { return x - (u32)((u64)x * 1290167 >> 32) * Q; }   // below 2Q
static inline u32 full(u32 x) { x = red(x) - Q; return x + (Q & (i32)x >> 31); }
static void ntt(u16 *f) {   // in below Q, out below 15Q
  for (u32 l = 128, i = 1; l >= 2; l >>= 1) for (u16 *p = f; p < f + 256; p += l) {
    u32 z = ZETA[i++]; for (u16 *e = p + l; p < e; p++) { u32 t = red(z * p[l]), a = *p; p[l] = a + 2 * Q - t; *p = a + t; } } }
static void intt(u16 *f) {  // in and out below 2Q; the factor 1/128 is left to the caller
  for (u32 l = 2, i = 127; l <= 128; l <<= 1) for (u16 *p = f; p < f + 256; p += l) {
    u32 z = ZETA[i--]; for (u16 *e = p + l; p < e; p++) { u32 a = *p, b = p[l]; *p = red(a + b); p[l] = red(z * (b + 2 * Q - a)); } } }
static void mac(u16 *h, const u16 *a, const u16 *b) {   // h += a b; a below 2^12, b and h below 15Q
  for (u32 i = 0; i < 128; i++, h += 2, a += 2, b += 2) { u32 g = ZETA[64 + i / 2]; if (i & 1) g = Q - g;
    h[0] = red(h[0] + a[0] * b[0] + red(a[1] * b[1]) * g); h[1] = red(h[1] + a[0] * b[1] + a[1] * b[0]); } }
static inline u32 keep(u16 *a, u32 n, u32 x) { u32 m = (i32)((x - Q) & (n - 256)) >> 31; a[n & 255] ^= (a[n & 255] ^ x) & m; return n - m; }
static void uniform(u16 *a, const u32 *rho, u32 i, u32 j) { sponge h; u32 b[42], n = 0; sp_seed(&h, SHAKE128, (const u8 *)rho, 32, i | j << 8);
  for (u32 k = 0; k < 4 || n < 256; k++) { sp_block(&h, b, 21);   // fixed work: four blocks nearly always suffice
    for (const u8 *p = (u8 *)b; p < (u8 *)(b + 42); p += 3) n = keep(a, n, p[0] | (p[1] & 15) << 8), n = keep(a, n, p[1] >> 4 | p[2] << 4); } }
static void noise(u16 *f, const u32 *s, u8 n) { sponge h; u32 b[32]; sp_init(&h, SHAKE256); sp_absorb(&h, s, 32); sp_absorb(&h, &n, 1); sp_end(&h, PAD_SHAKE); sp_block(&h, b, 16);
  for (u32 i = 0; i < 32; i++) { u32 t = (b[i] & 0x55555555) + (b[i] >> 1 & 0x55555555);
    for (u32 j = 0; j < 8; j++, t >>= 4) { u32 x = (t & 3) - (t >> 2 & 3); *f++ = x + (Q & (i32)x >> 31); } } }
static void sha3(u32 *out, u32 n, const void *a, u32 na, const void *b, u32 nb) { sponge h; sp_init(&h, 200 - 2 * n); sp_absorb(&h, a, na); sp_absorb(&h, b, nb); sp_end(&h, PAD_SHA3); sp_squeeze(&h, out, n); }
static void unpack(u16 *f, const u8 *p) { for (u32 i = 0; i < 128; i++, p += 3) { *f++ = p[0] | (p[1] & 15) << 8; *f++ = p[1] >> 4 | p[2] << 4; } }
static void pack(u8 *o, const u16 *f, u32 d) { u32 a = 0, n = 0;   // f below Q; compressed if d < 12
  for (u32 i = 0; i < 256; i++) { u32 x = f[i]; if (d < 12) x = (u32)((u64)((x << d) + Q / 2) * 2642262849u >> 43) & ((1 << d) - 1);
    a |= x << n; for (n += d; n >= 8; n -= 8) *o++ = a, a >>= 8; } }
void kem_key(kem_work *w, const u32 *d) { u32 r[16]; u8 k = 4; sha3(r, 64, d, 32, &k, 1);
  for (u32 i = 0; i < 4; i++) noise(w->y[i], r + 8, i), ntt(w->y[i]);
  for (u32 i = 0; i < 4; i++) { noise(w->t, r + 8, 4 + i); ntt(w->t);
    for (u32 j = 0; j < 4; j++) uniform(w->a, r, j, i), mac(w->t, w->a, w->y[j]);
    for (u32 j = 0; j < 256; j++) w->t[j] = full(w->t[j]);
    pack((u8 *)w->io + 384 * i, w->t, 12); }
  copy(w->io + 384, r, 32); }
u32 kem_bad_key(const kem_work *w) { const u8 *p = (const u8 *)w->io; u32 bad = 0;
  for (u32 i = 0; i < 512; i++, p += 3) bad |= (Q - 1 - (p[0] | (p[1] & 15) << 8)) | (Q - 1 - (p[1] >> 4 | p[2] << 4));
  return bad >> 31; }
void kem_encaps(kem_work *w, const u32 *m, u32 *key) { u32 r[16], rho[8];
  sha3(rho, 32, w->io, KEM_BYTES, 0, 0); sha3(r, 64, m, 32, rho, 32); copy(key, r, 32); copy(rho, w->io + 384, 32);
  for (u32 i = 0; i < 4; i++) noise(w->y[i], r + 8, i), ntt(w->y[i]);
  for (u32 n = 0; n < 5; n++) { u32 i = (n + 4) % 5; wipe(w->t, 512);   // v comes first, while the key is still there
    for (u32 j = 0; j < 4; j++) { if (n) uniform(w->a, rho, i, j); else unpack(w->a, (u8 *)w->io + 384 * j); mac(w->t, w->a, w->y[j]); }
    intt(w->t); noise(w->a, r + 8, 4 + i);
    for (u32 j = 0; j < 256; j++) w->t[j] = full(w->t[j] * 3303 + w->a[j] + (n ? 0 : (Q + 1) / 2 & -(m[j / 32] >> j % 32 & 1)));
    pack((u8 *)w->io + 352 * i, w->t, n ? 11 : 5); } }
