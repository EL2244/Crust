// K = GF(2^64), E = K[z]/(z^2 + z + xi^61) and F = K[zeta]/(zeta^3 + zeta + 1), on the kernels that kernels.py writes.
#pragma once
#include "device.h"
typedef struct { u32 w[4]; } E;
// Products: o = a b + c. Their time does not depend on the operands.
void km(void *o, const void *a, const void *b, const void *c);   // K K
void ek(E *o, const E *a, const void *b, const E *c);            // E K
void em(E *o, const E *a, const E *b, const E *c);               // E E
void fm(void *o, const void *a, const void *b, const void *c);   // F F
void efrob(E *o, const E *a, u32 n);                             // n squarings
// A sliced element is 64 words: bit r of word m is coordinate m of the value in lane r.
typedef u32 sliced[64];
typedef void twiddle(sliced *dst, sliced *src, u32 n);
extern twiddle *const MAC[33], *const FLY[32];                   // dst += c src; FLY then adds dst to src
void copy_elements(sliced *dst, const sliced *src, u32 n);
void to_poly(u32 *dst, const u32 *src), to_tower(u32 *dst, const u32 *src), slice(u32 *words, const u64 *lanes), unslice(u64 *lanes, u32 *words);
static const E ZERO = {{0}}, ONE = {{1}}, ZED = {{0, 0, 1}};
static inline void add(E *o, const E *a, const E *b) { u32 p = a->w[0] ^ b->w[0], q = a->w[1] ^ b->w[1], r = a->w[2] ^ b->w[2], s = a->w[3] ^ b->w[3]; o->w[0] = p; o->w[1] = q; o->w[2] = r; o->w[3] = s; }
static inline void mul(E *o, const E *a, const E *b) { em(o, a, b, &ZERO); }
static inline u32 zero(const E *a) { return !(a->w[0] | a->w[1] | a->w[2] | a->w[3]); }
static inline void kshift(u32 *a, u32 s) { u32 t = a[1] >> (32 - s); a[1] = (a[1] << s | a[0] >> (32 - s)) ^ t >> 31 ^ t >> 29 ^ t >> 28; a[0] = a[0] << s ^ t ^ t << 1 ^ t << 3 ^ t << 4; }   // times xi^s, 0 < s < 32
static inline void kstep(u32 *a) { u32 t = (i32)a[1] >> 31; a[1] = a[1] << 1 | a[0] >> 31; a[0] = a[0] << 1 ^ (t & 27); }   // times xi
static inline void step(E *a) { kstep(a->w); kstep(a->w + 2); }
static void shift(E *a, u32 s) { for (u32 k; s; s -= k) { k = s < 31 ? s : 31; kshift(a->w, k); kshift(a->w + 2, k); } }   // times xi^s
static void times_nu(E *a, u32 j) {   // times nu_j = xi^(j mod 64) z^(j / 64)
  if (j & 64) { u32 p = a->w[2], q = a->w[3]; a->w[2] ^= a->w[0]; a->w[3] ^= a->w[1]; a->w[0] = p; a->w[1] = q; kshift(a->w, 31); kshift(a->w, 30); }
  shift(a, j & 63); }
#if TABLES   // the faster variant indexes tables by secrets and branches on them
void lanes_to_poly(u64 *lanes, u32 n), em_table(E *o, const E *a, const u32 *table, const E *c);
static u32 multiples[3][2][16];   // of r0, r1 and r0 + r1 by the 16 values of four bits: low words, high words
static void fix(const E *r) { for (u32 k = 0; k < 3; k++) { u32 a[2] = {k ? r->w[2] : r->w[0], k ? r->w[3] : r->w[1]}, *l = multiples[k][0], *h = multiples[k][1]; if (k == 2) a[0] ^= r->w[0], a[1] ^= r->w[1];
  for (u32 b = 1; b < 16; b *= 2, kstep(a)) for (u32 i = 0; i < b; i++) l[b + i] = l[i] ^ a[0], h[b + i] = h[i] ^ a[1]; } }
#define em_fixed(o, a, r, c) em_table(o, a, multiples[0][0], c)
#define IF_BIT(m) if (m)
#else
#define fix(r)
#define em_fixed em
#define IF_BIT(m)
#endif
static void eq_table(E *t, const E *r, u32 n) { t[0] = ONE; for (u32 b = 0; b < n; b++) { fix(r + b); for (u32 i = 0, h = 1 << b; i < h; i++) { em_fixed(t + h + i, t + i, r + b, &ZERO); add(t + i, t + i, t + h + i); } } }
// The XOR of the weights w[k] for which bit l of x[k] is set, and the XOR of the weights w[l] for which bit l of x is set. Bits are masks, not indices or branches.
static __attribute__((noinline)) void by_words(E *o, const E *w, const u32 *x, u32 n) { for (u32 l = 0; l < 32; l++) { u32 p = 0, q = 0, r = 0, s = 0;
  for (u32 k = 0; k < n; k++) { u32 m = (i32)(x[k] << (31 - l)) >> 31; IF_BIT(m) { p ^= w[k].w[0] & m; q ^= w[k].w[1] & m; r ^= w[k].w[2] & m; s ^= w[k].w[3] & m; } }
  o[l] = (E){{p, q, r, s}}; } }
static __attribute__((noinline)) void by_bits(E *o, const E *w, u32 x) { u32 p = 0, q = 0, r = 0, s = 0;
  for (u32 l = 0; l < 32; l++, x >>= 1) { u32 m = -(x & 1); p ^= w[l].w[0] & m; q ^= w[l].w[1] & m; r ^= w[l].w[2] & m; s ^= w[l].w[3] & m; }
  *o = (E){{p, q, r, s}}; }
// dst[i] = the XOR of the src[j] in list i
static void gather(E *dst, const E *src, const u8 *list) { for (u32 i = 0; i < 64; i++) { u32 p = 0, q = 0, r = 0, s = 0, j;
  do { j = *list++; if (j == 192) break; const u32 *a = src[j & 63].w; p ^= a[0]; q ^= a[1]; r ^= a[2]; s ^= a[3]; } while (j < 128);
  dst[i] = (E){{p, q, r, s}}; } }
