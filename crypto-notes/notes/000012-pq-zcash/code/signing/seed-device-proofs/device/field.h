// K = GF(2^64) and F = K[zeta]/(zeta^3 + zeta + 1), on the kernels that kernels.py writes. No secret is used as an index or decides a branch.
#pragma once
#include "device.h"
#define NOINLINE __attribute__((noinline))
#define INLINE static inline __attribute__((always_inline))
#define UNROLL _Pragma("unroll")
typedef struct { u32 w[6]; } F;
void fm(F *o, const F *a, const F *b, const F *c), fk(F *o, const F *a, const void *k, const F *c), fsq(F *o, const F *a, u32 n);   // o = a b + c, and n squarings
void tmul(F *o, const F *a, const F *tab, const F *c), tmap(F *o, const F *a, const F *tab, const F *c);                            // the same by table, for public a
// A sliced long word is 64 words: bit r of word m is coordinate m of the value in lane r. An element holds one entry of the 44 rows.
typedef u32 element[96];
typedef void twiddle(element *dst, element *src, u32 n);
extern twiddle *const MAC[14], *const FLY[64];   // dst += c src on n / 3 elements; FLY then adds dst to src
void to_poly(u32 *dst, const u32 *src), to_tower(u32 *dst, const u32 *src), unslice(u64 *lanes, u32 *words), slice32(u32 *words, const u32 *lanes), slice_f(u32 *words, const u32 *lanes), unslice_f(u32 *lanes, u32 *words);
static void slice(u32 *words, const u64 *lanes) { slice32(words, (const u32 *)lanes); slice32(words + 32, (const u32 *)lanes + 1); }
void gather(F *dst, const F *src, const u8 *list), add_powers(F *p, const F *a), horner(F *o, const F *p), clear64(void *p, u32 n), flip(u32 *p);   // flip transposes the bits of 32 words that lie 128 bytes apart
void copy64(void *d, const void *s, u32 n), sums(u32 *tab, const u32 *words, u32 g), pick(u32 *out, const u8 *ix, const u32 *tab, u32 g), collapse(u32 *o, const u32 *out);
static const F ZERO = {{0}}, ONE = {{1}};
INLINE void add(F *o, const F *a, const F *b) { u32 t[6]; UNROLL for (u32 i = 0; i < 6; i++) t[i] = a->w[i] ^ b->w[i]; UNROLL for (u32 i = 0; i < 6; i++) o->w[i] = t[i]; }
static inline void mul(F *o, const F *a, const F *b) { fm(o, a, b, &ZERO); }
static inline u32 zero(const F *a) { return !(a->w[0] | a->w[1] | a->w[2] | a->w[3] | a->w[4] | a->w[5]); }
INLINE void step(F *a) { UNROLL for (u32 i = 0; i < 6; i += 2) { u32 t = (i32)a->w[i + 1] >> 31; a->w[i + 1] = a->w[i + 1] << 1 | a->w[i] >> 31; a->w[i] = a->w[i] << 1 ^ (t & 27); } }   // times xi
INLINE void reduce(u32 *o, u32 a, u32 b, u32 c) { o[0] = a ^ c ^ c << 1 ^ c << 3 ^ c << 4; o[1] = b ^ c >> 31 ^ c >> 29 ^ c >> 28; }
static void times_nu(F *a, u32 n) {   // times zeta^(n / 2) xi^(32 (n mod 2))
  if (n & 1) for (u32 i = 0; i < 6; i += 2) reduce(a->w + i, 0, a->w[i], a->w[i + 1]);
  for (n /= 2; n--;) { F t = *a; *a = (F){{t.w[4], t.w[5], t.w[0] ^ t.w[4], t.w[1] ^ t.w[5], t.w[2], t.w[3]}}; } }
INLINE void fold(F *o, const F *p, const F *r) { F d; add(&d, p, p + 1); fm(o, &d, r, p); }
static NOINLINE void halve(F *a, u32 n, const F *r) { for (u32 i = 0; i < n; i += 2) fold(a + i / 2, a + i, r); }
static NOINLINE void inner(F *m, const F *a, const F *b, u32 n) { F p, q; for (u32 i = 0; i < n; i += 2) { fm(m, a + i, b + i, m); add(&p, a + i, a + i + 1); add(&q, b + i, b + i + 1); fm(m + 1, &p, &q, m + 1); } }
static NOINLINE void eq_table(F *t, const F *r, u32 n, const F *s) { t[0] = *s; for (u32 b = 0; b < n; b++) for (u32 i = 0, h = 1 << b; i < h; i++) { mul(t + h + i, t + i, r + b); add(t + i, t + i, t + h + i); } }
// The 16 sums of subsets of four images.
static NOINLINE void nibble(F *t, const F *b) { for (u32 i = 0; i < 6; i++) { u32 p = b[0].w[i], q = b[1].w[i], r = b[2].w[i], s = b[3].w[i], u = p ^ q, *o = t->w + i;
  o[0] = 0; o[6] = p; o[12] = q; o[18] = u; o[24] = r; o[30] = r ^ p; o[36] = r ^ q; o[42] = r ^ u; o[48] = s; o[54] = s ^ p; o[60] = s ^ q; o[66] = s ^ u; r ^= s; o[72] = r; o[78] = r ^ p; o[84] = r ^ q; o[90] = r ^ u; } }
static NOINLINE void table(F *t, const F *r) { F b[4], a = *r; for (u32 n = 0; n < 16; n++) { for (u32 i = 0; i < 4; i++) { b[i] = a; step(&a); } nibble(t + 16 * n, b); } }
static NOINLINE void halve_public(F *a, u32 n, const F *r, F *t) { F d; if (n < 32) { halve(a, n, r); return; } table(t, r); for (u32 i = 0; i < n; i += 2) { add(&d, a + i, a + i + 1); tmul(a + i / 2, &d, t, a + i); } }
// ---- Sums of secret words under public weights. Six words at a time give a table of 64 sums, which the bits of the weights index.
struct under { u32 tab[1024], out[192], words[96], cut[192]; u8 ix[16 * 192]; u32 groups; };
static NOINLINE void weights(struct under *u, const F *w, u32 n) { u32 G = u->groups = (n + 5) / 6;   // n <= 96; reads up to 31 entries beyond, and ignores them
  for (u32 g = 0; g < G; g += 5, w += 30) { u32 k = G - g < 5 ? G - g : 5; for (u32 q = 0; q < 6; q++) slice_f(u->cut + 32 * q, w->w + q);
    u8 *p = u->ix + 6 * g; const u32 *c = u->cut, used = n - 6 * g < 30 ? (1u << (n - 6 * g)) - 1 : ~0u;
    for (u32 b = 0; b < 32; b++, p += 6 * G) UNROLL for (u32 i = 0; i < 6; i++) { u32 x = *c++ & used; u8 *d = p + i;
      d[0] = x << 2; if (k > 1) d[6] = x >> 4 & 252; if (k > 2) d[12] = x >> 10 & 252; if (k > 3) d[18] = x >> 16 & 252; if (k > 4) d[24] = x >> 22 & 252; } }
}
// out[t] ^= bit t of the sum of weight[i] over the words with bit l set, in lane l
static void apply(struct under *u, u32 *out) { sums(u->tab, u->words, u->groups); pick(out, u->ix, u->tab, u->groups); }
static void lanes(struct under *u, F *o, const u32 *out) { copy64(u->cut, out, 12); for (u32 q = 0; q < 6; q++) unslice_f(o->w + q, u->cut + 32 * q); }   // the 32 lanes as elements of F
static NOINLINE void join(F *o, const u32 *out, u32 n) { u32 c[9]; F t; collapse(c, out); for (u32 q = 0; q < 3; q++) reduce(t.w + 2 * q, c[3 * q], c[3 * q + 1], c[3 * q + 2]); times_nu(&t, n); add(o, o, &t); }   // o += nu_n times the sum of xi^l lane l
static void clear(u32 *out) { clear64(out, 12); }
