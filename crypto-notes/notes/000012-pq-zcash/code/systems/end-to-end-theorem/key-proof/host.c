// prover.c on an ordinary computer: the kernels in plain C. Each input line holds seed, sighash, noise, image digest, alpha and scope in hex; the output is the reply.
#include <stdio.h>
#include <string.h>
#include "signer.h"
typedef struct { u64 a, b; } E;
static unsigned __int128 cl(u64 a, u64 b) { unsigned __int128 r = 0; for (int i = 0; i < 64; i++) if (b >> i & 1) r ^= (unsigned __int128)a << i; return r; }
void kma(u64 *o, const u64 *a, const u64 *b) { unsigned __int128 p = cl(*a, *b); u64 h = p >> 64; h ^= h >> 60 ^ h >> 61 ^ h >> 63; *o ^= p ^ h ^ h << 1 ^ h << 3 ^ h << 4; }
void mul(E *o, const E *x, const E *y) { u64 u = 0, t = 0, c = 0, p = x->a ^ x->b, q = y->a ^ y->b, k = 1ull << 61; kma(&u, &x->a, &y->a); kma(&t, &x->b, &y->b); kma(&c, &p, &q); o->b = c ^ u; kma(&u, &t, &k); o->a = u; }
void fbf(E *l, const E *h, const u64 *t) { kma(&l->a, &h->a, t); kma(&l->b, &h->b, t); }
void cp8(u32 *d, const u32 *s, u32 n) { memcpy(d, s, 32 * n); } void zero8(u32 *d, u32 n) { memset(d, 0, 32 * n); } void xor8(u32 *d, const u32 *s, u32 n) { for (u32 i = 0; i < 8 * n; i++) d[i] ^= s[i]; }
void table5(u32 *T, const u32 *c) { for (int g = 0; g < 4; g++) for (int n = 1; n < 16; n++) for (int j = 0; j < 5; j++) { u32 v = 0; for (int q = 0; q < 4; q++) if (n >> q & 1) v ^= c[160 * (4 * g + q) + 32 * j]; T[64 * g + 4 * n + (j < 4 ? j : 256)] = v; } }
void apply5(u32 *a, const u32 *t, const u32 *T) { for (int r = 0; r < 16; r++) for (int g = 0; g < 4; g++) for (int j = 0; j < 5; j++) a[5 * r + j] ^= T[64 * g + (t[r] >> 8 * g & 255) / 4 + (j < 4 ? j : 256)]; }
void andacc(u32 *o, const u32 *a, const u32 *b) { for (int i = 0; i < 80; i++) o[i] ^= a[i % 5] & b[i]; }
void cl160(u32 *acc, const u32 *a, const u32 *b, u32 s) { for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) { u64 p = cl(a[i], b[j * s / 4]); acc[i + j] ^= p; acc[i + j + 1] ^= p >> 32; } }
void spread(u32 *acc, const u32 *c, u32 s, u32 w) { for (int b = 0; b < 32; b++) if (w >> b & 1) for (int i = 0; i < 5; i++) acc[5 * b + i] ^= c[i * s / 4]; }
void macc(E *a, const E *w, u32 x) { for (int i = 0; i < 32; i++) if (x >> i & 1) a[i].a ^= w->a, a[i].b ^= w->b; }
void bfm(u32 *x, const u32 *y, const u32 *t, u32 *T) { for (int r = 0; r < 16; r++) for (int b = 0; b < 16; b++) if (t[r] >> (8 * (b / 4) + 4 + b % 4) & 1) for (int j = 0; j < 3; j++) x[3 * r + j] ^= y[3 * b + j]; }
void bfly(u32 *x, u32 *y, const u32 *t, u32 *T) { bfm(x, y, t, T); for (int i = 0; i < 48; i++) y[i] ^= x[i]; }
void gather(u32 *o, const u32 *p) { for (int i = 0; i < 48; i++) o[i] = p[2560 * (i % 3) + 160 * (i / 3)]; }
void keccak_round(u32 *s, int r, u32 *before_chi);
void kf8(u32 *o, const u32 *s, int n) { u32 t[50], b[50]; memcpy(t, s, 200); for (int r = 0; r < 12; r++) keccak_round(t, r, b); memcpy(o, t, 8 * n); }
static void split(u32 *o, const u32 *m) { u64 w = m[0] | (u64)m[1] << 32; o[0] = o[1] = 0; for (int i = 0; i < 64; i++) o[i & 1] |= (u32)(w >> i & 1) << i / 2; }
void il(u32 *s, const u32 *m, int n) { u32 t[2]; for (; n--; s += 2, m += 2) split(t, m), s[0] ^= t[0], s[1] ^= t[1]; }
void is(u32 *s, const u32 *m, int n) { u32 t[2]; for (; n--; s += 2, m += 2) split(t, m), s[0] = t[0], s[1] = t[1]; }
void ul(u32 *o, const u32 *s, int n) { for (; n--; s += 2, o += 2) { u64 w = 0; for (int i = 0; i < 64; i++) w |= (u64)(s[i & 1] >> i / 2 & 1) << i; o[0] = w; o[1] = w >> 32; } }
const u32 B3_IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
void b3_short(u32 *out, const u32 *cv, const u32 *m0, u32 t, u32 lf) { static const u8 P[16] = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8}; u32 v[16], m[16], n[16], k[8];
  memcpy(k, cv, 32); memcpy(v, cv, 32); memcpy(v + 8, B3_IV, 16); v[12] = t; v[13] = 0; v[14] = lf & 255; v[15] = lf >> 8 & 255; memcpy(m, m0, 64);
  for (int r = 0; r < 7; r++) { for (int g = 0; g < 8; g++) { int i = g & 3, q = g >> 2; u32 *a = v + i, *b = v + 4 + (i + q) % 4, *c = v + 8 + (i + 2 * q) % 4, *d = v + 12 + (i + 3 * q) % 4;
#define H(x, s, t) *a += *b + m[x]; *d ^= *a; *d = *d >> s | *d << (32 - s); *c += *d; *b ^= *c; *b = *b >> t | *b << (32 - t);
      H(2 * g, 16, 12) H(2 * g + 1, 8, 7) }
    for (int i = 0; i < 16; i++) n[i] = m[P[i]]; memcpy(m, n, 64); }
  for (int i = 0; i < 8; i++) { out[i] = v[i] ^ v[8 + i]; if (lf >> 31) out[8 + i] = v[8 + i] ^ k[i]; } }
void copy(void *d, const void *s, u32 n) { memmove(d, s, n); } void wipe(void *d, u32 n) { memset(d, 0, n); } u32 differ(const void *a, const void *b, u32 n) { return memcmp(a, b, n); }
void port_send(const void *p, u32 n) { for (u32 i = 0; i < n; i++) printf("%02x", ((u8 *)p)[i]); }
int main(void) { u32 w[48]; for (;;) { for (int i = 0; i < 192; i++) if (scanf("%2hhx", (u8 *)w + i) < 1) return 0;
    struct sign_in in = {w, w + 8, w + 16, w + 24, (u8 *)(w + 32), 64}; signer_sign(&in); puts(""); } }
