// Fields, hashes and formats that the prover and the verifier of the approval proof share.
#include <stdint.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
#define FOR(i, n) for (int i = 0; i < (n); i++)
enum { ROWS = 150, MASKS = 5, NROW = ROWS + 8 * MASKS, K0 = 256, T = 144, KG = 400, KP = 1168, ELL = 2304, DIG = 56, B1 = 6, B2 = 8,
       COL = 32 + 2 * NROW, OPEN = COL + 4 * 64, MSG = 16 * (KG + KP), BODY = 32 + 64 + 8 + MSG + T * OPEN, STUB = 2 * DIG };
enum { tCOL = 27, tNODE, tDIG, tAW, tAP };   // tags of h, after the 26 of the ledger
// The body is key, rk, the messages g and p, two nonces, and for each stratum a salt, a column and four siblings.
enum { oKEY = 0, oRK = 32, oMSG = 96, oNONCE = oMSG + MSG, oOPEN = oNONCE + 8 };

static void copy(void *d, const void *s, int n) { FOR(i, n) ((u8 *)d)[i] = ((const u8 *)s)[i]; }
static void zero(void *d, int n) { FOR(i, n / 4) ((u32 *)d)[i] = 0; }

// B = GF(2)[x]/(x^16+x^5+x^3+x^2+1), and K = B[Y]/(Y^8+Y^3+Y+x^2+x) as eight elements of B.
// Point n of B is the sum of the elements of a Cantor basis at the 1 bits of n. Points 0 to 255 are the subfield GF(256), where the table's values lie, and column j is point 256 + j.
typedef struct { u16 c[8]; } __attribute__((aligned(4))) K;
static const u16 CANTOR[12] = {0x1, 0xacca, 0x3c0e, 0x163e, 0xc582, 0xed2e, 0x914c, 0x4012, 0x6c98, 0x10d8, 0x6a72, 0xb900};
static u16 point(int n) { u16 r = 0; FOR(i, 12) if (n >> i & 1) r ^= CANTOR[i]; return r; }
static inline u16 reduce(u32 p) { u32 h = p >> 16; p ^= h ^ h << 2 ^ h << 3 ^ h << 5; h = (h ^ h << 2 ^ h << 3 ^ h << 5) >> 16; return p ^ h ^ h << 2 ^ h << 3 ^ h << 5; }
static inline void multiples(u32 *t, u32 a) { t[0] = 0; t[1] = a; for (int i = 2; i < 16; i += 2) t[i] = t[i / 2] << 1, t[i + 1] = t[i] ^ a; }
static inline u32 times(const u32 *t, u32 b) { return t[b & 15] ^ t[b >> 4 & 15] << 4 ^ t[b >> 8 & 15] << 8 ^ t[b >> 12] << 12; }
static u16 bmul(u16 a, u16 b) { u32 t[16]; multiples(t, a); return reduce(times(t, b)); }
static inline void kadd(K *a, const K *b) { FOR(i, 4) ((u32 *)a)[i] ^= ((const u32 *)b)[i]; }
static K kscale(const K *a, u16 b) { u32 t[16]; K r; multiples(t, b); FOR(i, 8) r.c[i] = reduce(times(t, a->c[i])); return r; }
static K kmul(const K *a, const K *b) {
  u32 s[15] = {0}, t[16]; u16 r[15]; K o;
  FOR(i, 8) { multiples(t, a->c[i]); FOR(j, 8) s[i + j] ^= times(t, b->c[j]); }
  FOR(i, 15) r[i] = reduce(s[i]);
  for (int k = 14; k > 7; k--) r[k - 5] ^= r[k], r[k - 7] ^= r[k], r[k - 8] ^= reduce(r[k] << 2 ^ r[k] << 1);
  FOR(i, 8) o.c[i] = r[i];
  return o;
}

// Keccak-p with twelve rounds. On the device the state is bit-interleaved: il adds lanes to it, ul reads them, and kfo permutes.
static const u64 RC[12] = {0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
                           0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008};
static const u8 RHO[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
static int PI(int i) { return i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5); }
static int next(int i, int k) { return i / 5 * 5 + (i + k) % 5; }
static u64 rol(u64 a, int r) { return r ? a << r | a >> (64 - r) : a; }
static void lin(u64 *b, const u64 *a) {
  u64 c[5]; FOR(x, 5) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
  FOR(i, 25) b[PI(i)] = rol(a[i] ^ c[(i + 4) % 5] ^ rol(c[(i + 1) % 5], 1), RHO[i]);
}
static void chi(u64 *a, const u64 *b, int r) { FOR(i, 25) a[i] = b[i] ^ (~b[next(i, 1)] & b[next(i, 2)]); a[0] ^= RC[r]; }
#ifdef __arm__
#define KR 12
#include "keccak_asm.h"
#else
static void kfo(u32 *o, const u32 *s, int n) { u64 a[25], b[25]; copy(a, s, 200); FOR(r, 12) lin(b, a), chi(a, b, r); copy(o, a, 200); }
static void il(u32 *s, const u32 *m, int n) { FOR(i, 2 * n) s[i] ^= m[i]; }
static void ul(u32 *o, const u32 *s, int n) { FOR(i, 2 * n) o[i] = s[i]; }
#endif
// h on whole lanes: data, zero fill, and a last lane that holds a number, the tag and the padding
typedef struct { u32 s[50]; int n; } Sponge;
static void absorb(Sponge *h, const void *d, int lanes) {
  for (const u32 *p = d; lanes;) { int k = 17 - h->n < lanes ? 17 - h->n : lanes; il(h->s + 2 * h->n, p, k); p += 2 * k; lanes -= k; if ((h->n += k) == 17) kfo(h->s, h->s, 25), h->n = 0; }
}
static void last(u32 *w, int tag, u32 number) { w[0] = number; w[1] = (u32)tag << 19 | 0x9fu << 24; }
static void finish(const u32 *s, int tag, u32 number, u32 *out) { u32 t[50], w[2]; FOR(i, 50) t[i] = s[i]; last(w, tag, number); il(t + 32, w, 1); kfo(t, t, 25); ul(out, t, 8); }
static void node(u32 *out, const u32 *l, const u32 *r, int height) { u32 s[50]; zero(s, 200); il(s, l, 8); il(s + 16, r, 8); finish(s, tNODE, height, out); }

// G is BLAKE3 under a public key that names the role, on fields that carry their lengths, as in the toy chain. Inputs fit one chunk, and block n of the answer is read directly.
typedef struct { u32 cv[8], b[16], len, flags; } Xof;
static void compress(const u32 *cv, const u32 *m, u32 ctr, u32 len, u32 flags, u32 *o) {
  static const u8 S[7][16] = {{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},{2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8},{3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1},{10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6},
    {12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4},{9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7},{11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13}};
  u32 v[16] = {cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, ctr, 0, len, flags};
#define RR(x, n) ((x) >> (n) | (x) << (32 - (n)))
#define MIX(a, b, c, d, x, y) v[a] += v[b] + m[x]; v[d] = RR(v[d] ^ v[a], 16); v[c] += v[d]; v[b] = RR(v[b] ^ v[c], 12); v[a] += v[b] + m[y]; v[d] = RR(v[d] ^ v[a], 8); v[c] += v[d]; v[b] = RR(v[b] ^ v[c], 7);
  FOR(r, 7) { const u8 *s = S[r]; MIX(0,4,8,12,s[0],s[1]) MIX(1,5,9,13,s[2],s[3]) MIX(2,6,10,14,s[4],s[5]) MIX(3,7,11,15,s[6],s[7]) MIX(0,5,10,15,s[8],s[9]) MIX(1,6,11,12,s[10],s[11]) MIX(2,7,8,13,s[12],s[13]) MIX(3,4,9,14,s[14],s[15]) }
  FOR(i, 8) o[i] = v[i] ^ v[i + 8], o[i + 8] = v[i + 8] ^ cv[i];
}
static void gbyte(Xof *x, u8 c) {
  if (x->len == 64) { u32 o[16]; compress(x->cv, x->b, 0, 64, x->flags, o); copy(x->cv, o, 32); zero(x->b, 64); x->len = 0; x->flags = 16; }
  ((u8 *)x->b)[x->len++] = c;
}
static void gstart(Xof *x, const char *role) { const char *p = "pq ledger G "; u8 *k = (u8 *)x->cv; int n = 0; while (*p) k[n++] = *p++; while (*role) k[n++] = *role++; while (n < 32) k[n++] = ' '; zero(x->b, 64); x->len = 0; x->flags = 16 | 1; }
static void gfield(Xof *x, const void *d, int n) { FOR(i, 4) gbyte(x, n >> 8 * i); FOR(i, n) gbyte(x, ((const u8 *)d)[i]); }
static void gblock(const Xof *x, u32 n, u32 *o) { compress(x->cv, x->b, n, x->len, x->flags | 2 | 8, o); }
static void gread(const Xof *x, u32 at, void *out, int n) {   // at and n are multiples of 4
  u32 o[16], *p = out; for (n /= 4, at /= 4; n;) { gblock(x, at / 16, o); do *p++ = o[at % 16], n--; while (++at % 16 && n); }
}
// The query of round i. Its answer holds the link in bytes 0 to 31, the grinding bits from byte 32, and the challenge from byte 64.
static int query(Xof *x, const u8 *ty, u32 i, const u8 *m, const u8 *stub, u8 *link) {
  u32 o[16]; gstart(x, "round"); gfield(x, ty, 32); gfield(x, &i, 4); gfield(x, m, 32); FOR(j, (int)i) gfield(x, stub + DIG * j, DIG); gfield(x, link, 32);
  gblock(x, 0, o); if (o[8] & ((1u << (i == 1 ? B1 : B2)) - 1)) return 0;
  copy(link, o, 32); return 1;
}
static void type(u8 *ty, const u8 *pid) { Xof x; gstart(&x, "type"); gfield(&x, pid, 31); gfield(&x, "approval, two rounds: 150 5 256 400 1168 2304 144 56 6 8", 56); gread(&x, 0, ty, 32); }
// The first challenge. An equation's weight is (dr, db or di) dx et ga, by round modulo 6 or family, lane, (half, call) and bit.
typedef struct { K dr[6], db, di, dx[25], et[4], ga[64], alpha[ROWS + MASKS - 1]; } Challenge;
static int position(const Xof *x, int s) { u32 o[16]; gblock(x, 1 + s / 128, o); return o[s % 128 / 8] >> 4 * (s % 8) & 15; }
