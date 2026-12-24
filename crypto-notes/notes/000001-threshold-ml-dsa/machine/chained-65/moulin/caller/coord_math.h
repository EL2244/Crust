/* Arithmetic, hashing and encodings of the coordinator. Needs unsigned __int128. */
#include <stdlib.h>
#include <string.h>
#define EACH _Pragma("omp parallel for schedule(dynamic, 1)")      /* loops that run on several cores with -fopenmp */
#define SPLIT _Pragma("omp parallel for")
typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8; typedef unsigned __int128 u128; typedef __int128 i128;
#define PP 16291530649ULL
#define QQ 8380417ULL
static inline u64 red(u128 x, u64 m) {            /* x < 2^108 */
  if (m == QQ) return (u64)((x >> 64) % QQ * (u64)(((u128)1 << 64) % QQ) % QQ + (u64)x % QQ) % QQ;
  if (x >> 96) return (u64)(x % PP);
  u64 qh = (u64)(((u128)(u64)(x >> 33) * 9726300643104702738ULL) >> 64);   /* floor(2^97 / P) */
  u64 r = (u64)x - qh * PP; r -= r >= 2 * PP ? 2 * PP : 0; return r - (r >= PP ? PP : 0); }
static inline u64 mul(u64 a, u64 b, u64 m) { return red((u128)a * b, m); }
static u64 pw(u64 a, u64 e, u64 m) { u64 r = 1; for (; e; e >>= 1, a = mul(a, a, m)) if (e & 1) r = mul(r, a, m); return r; }
static u64 inv(u64 a, u64 m) { return pw(a, m - 2, m); }
static inline u64 sub(u64 a, u64 b, u64 m) { return a >= b ? a - b : a + m - b; }
static inline u64 add(u64 a, u64 b, u64 m) { a += b; return a >= m ? a - m : a; }
/* w[i] = Lagrange weight of point x[i] at z */
static void lagr(u64 *w, const u64 *x, int n, u64 z, u64 m) {
  for (int i = 0; i < n; i++) { u64 a = 1, b = 1;
    for (int j = 0; j < n; j++) if (j != i) { a = mul(a, sub(z, x[j], m), m); b = mul(b, sub(x[i], x[j], m), m); }
    w[i] = mul(a, inv(b, m), m); } }
/* c[r n + i]: coefficient r of the basis polynomial of point i */
static void coefs(u64 *c, const u64 *x, int n, u64 m) {
  for (int i = 0; i < n; i++) { u64 p[130] = {1}, d = 1; int k = 0;
    for (int j = 0; j < n; j++) if (j != i) { k++; for (int r = k; r >= 0; r--) p[r] = sub(r ? p[r - 1] : 0, mul(p[r], x[j], m), m);
      d = mul(d, sub(x[i], x[j], m), m); }
    d = inv(d, m); for (int r = 0; r < n; r++) c[r * n + i] = mul(p[r], d, m); } }
static u64 g8[8];                                          /* the powers of 17^((P - 1) / 8) */
static void roots_init(void) { g8[0] = 1; for (int e = 1; e < 8; e++) g8[e] = mul(g8[e - 1], pw(17, (PP - 1) / 8, PP), PP); }
static u64 root(u64 y, u64 t) {                            /* the root below P/2, or 0; t = y^1018220665 */
  if (!y) return 0;
  u64 x = mul(t, y, PP), b = mul(x, t, PP); int e = 0; while (g8[e] != b) e++;
  if (e & 1) return 0;
  x = mul(x, g8[(8 - e / 2) % 8], PP); return 2 * x < PP ? x : PP - x; }
/* o = the roots of n values; the result is 0 if one has none */
static int roots(u64 *o, const u64 *y, u64 n) { int ok = 1;
  SPLIT for (u64 j = 0; j < n; j += 8) { u64 c = n - j < 8 ? n - j : 8, a[8] = {0}, t[8]; memcpy(a, y + j, 8 * c); memcpy(t, a, 64);
    for (int e = 28; e >= 0; e--) { for (int k = 0; k < 8; k++) t[k] = mul(t[k], t[k], PP); if (1018220665 >> e & 1) for (int k = 0; k < 8; k++) t[k] = mul(t[k], a[k], PP); }
    for (u64 k = 0; k < c; k++) if (!(o[j + k] = root(a[k], t[k]))) ok = 0; }
  return ok; }
static void binv(u64 *a, u64 n) { u64 *p = malloc(8 * (n + 1)); p[0] = 1; for (u64 i = 0; i < n; i++) p[i + 1] = mul(p[i], a[i], PP);
  u64 z = inv(p[n], PP); for (u64 i = n; i--;) { u64 t = mul(z, p[i], PP); z = mul(z, a[i], PP); a[i] = t; } free(p); }
static u64 roundP(u64 lam, u64 X, i128 e) { i128 n = 2 * ((i128)QQ * mul(lam, X, PP) + e) + PP, d = 2 * (i128)PP, r = n / d; if (n % d < 0) r--;
  r %= (i128)QQ; return (u64)(r < 0 ? r + QQ : r); }
static u64 lam(int n) { return n < 1280 ? 486 : 108; }

#define ROL(x, n) ((x) << (n) | (x) >> (64 - (n)))
static const u64 rc[24] = {0x1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009,
    0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002,
    0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008};
#define T(o, i, d, n) b[o] = ROL(a[i] ^ d, n);
#define ROUNDS(W) for (int i = 0; i < 24; i++) { W b[25], c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20], c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21], \
      c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22], c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23], c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24], \
      d0 = c4 ^ ROL(c1, 1), d1 = c0 ^ ROL(c2, 1), d2 = c1 ^ ROL(c3, 1), d3 = c2 ^ ROL(c4, 1), d4 = c3 ^ ROL(c0, 1); \
    b[0] = a[0] ^ d0; T(10, 1, d1, 1) T(20, 2, d2, 62) T(5, 3, d3, 28) T(15, 4, d4, 27) T(16, 5, d0, 36) T(1, 6, d1, 44) T(11, 7, d2, 6) \
    T(21, 8, d3, 55) T(6, 9, d4, 20) T(7, 10, d0, 3) T(17, 11, d1, 10) T(2, 12, d2, 43) T(12, 13, d3, 25) T(22, 14, d4, 39) T(23, 15, d0, 41) \
    T(8, 16, d1, 45) T(18, 17, d2, 15) T(3, 18, d3, 21) T(13, 19, d4, 8) T(14, 20, d0, 18) T(24, 21, d1, 2) T(9, 22, d2, 61) T(19, 23, d3, 56) T(4, 24, d4, 14) \
    for (int y = 0; y < 25; y += 5) for (int x = 0; x < 5; x++) a[y + x] = b[y + x] ^ (~b[y + (x + 1) % 5] & b[y + (x + 2) % 5]); \
    a[0] ^= rc[i]; }
static void keccak(u64 *a) { ROUNDS(u64) }
typedef u64 v4 __attribute__((vector_size(32)));
#if defined(__x86_64__)
__attribute__((target_clones("arch=x86-64-v4", "avx2", "default")))
#endif
static void keccak4(v4 *a) { ROUNDS(v4) }      /* four states side by side */
typedef struct { u64 a[25]; unsigned p; } sp;
static void soak(sp *s, const void *in, u64 n) { const u8 *x = in;
  while (n) { if (!s->p && n >= 136) { for (int i = 0; i < 17; i++) { u64 w; memcpy(&w, x + 8 * i, 8); s->a[i] ^= w; } keccak(s->a); x += 136; n -= 136; }
    else { s->a[s->p / 8] ^= (u64)*x++ << 8 * (s->p % 8); n--; if (++s->p == 136) { keccak(s->a); s->p = 0; } } } }
static void cstart(sp *s, int label, int b) { static sp z; static int ok;
  if (!ok) { u8 h[136] = {1, 136, 1, 0, 1, 136}; memcpy(h + 6, "pair ML-DSA-65 v1", 17); soak(&z, h, 136); ok = 1; }
  *s = z; if (label >= 0) { u8 h[3] = {(u8)label, (u8)b, (u8)(b >> 8)}; soak(s, h, 3); } }
static void squeeze(sp *s, int pad, u8 *o, u64 n) { s->a[s->p / 8] ^= (u64)pad << 8 * (s->p % 8); s->a[16] ^= (u64)0x80 << 56;
  while (n) { u64 k = n < 136 ? n : 136; keccak(s->a); memcpy(o, s->a, k); o += k; n -= k; } }
void cshake(u8 *out, size_t n, const u8 *in, size_t len) { sp s; cstart(&s, -1, 0); soak(&s, in, len); squeeze(&s, 4, out, n); }
/* The same on four states, with outputs of one length. */
static void squeeze4(sp *s, u8 *const *o, u64 n) { v4 a[25];
  for (int k = 0; k < 4; k++) { s[k].a[s[k].p / 8] ^= (u64)4 << 8 * (s[k].p % 8); s[k].a[16] ^= (u64)0x80 << 56; for (int i = 0; i < 25; i++) a[i][k] = s[k].a[i]; }
  for (u64 p = 0; p < n; p += 136) { keccak4(a); for (int k = 0; k < 4; k++) { u64 w[17]; for (int i = 0; i < 17; i++) w[i] = a[i][k]; memcpy(o[k] + p, w, n - p < 136 ? n - p : 136); } } }
static void soak4(sp *s, const u8 **x, u64 *n) { v4 a[25]; u64 c = -1;
  for (int k = 0; k < 4; k++) { u64 h = (136 - s[k].p) % 136; if (h > n[k]) h = n[k]; soak(s + k, x[k], h); x[k] += h; n[k] -= h; if (n[k] / 136 < c) c = n[k] / 136; }
  if (c) { for (int i = 0; i < 25; i++) for (int k = 0; k < 4; k++) a[i][k] = s[k].a[i];
    for (u64 t = 0; t < c; t++) { for (int i = 0; i < 17; i++) { u64 w[4]; for (int k = 0; k < 4; k++) memcpy(w + k, x[k] + 136 * t + 8 * i, 8); a[i] ^= (v4){w[0], w[1], w[2], w[3]}; } keccak4(a); }
    for (int i = 0; i < 25; i++) for (int k = 0; k < 4; k++) s[k].a[i] = a[i][k]; }
  for (int k = 0; k < 4; k++) soak(s + k, x[k] + 136 * c, n[k] - 136 * c); }
/* n bytes of the stream of a call whose input after label and block number is x */
static void stream(u8 *o, u64 n, int label, const u8 *x, u64 len) { int b = 0;
  for (; n >= 16384; b += 4, o += 16384, n -= 16384) { sp s[4]; u8 *y[4]; for (int k = 0; k < 4; k++) cstart(s + k, label, b + k), soak(s + k, x, len), y[k] = o + 4096 * k; squeeze4(s, y, 4096); }
  for (; n; b++) { u64 k = n < 4096 ? n : 4096; sp s; cstart(&s, label, b); soak(&s, x, len); squeeze(&s, 4, o, k); o += k; n -= k; } }
static void shake(u8 *o, u64 n, const u8 *a, u64 an, const u8 *b, u64 bn) { sp s = {{0}, 0}; soak(&s, a, an); soak(&s, b, bn); squeeze(&s, 31, o, n); }

static u64 lenP(u64 n) { return 9 * (n / 2) + 5 * (n % 2); }
static u8 *putP(u8 *o, const u64 *v, u64 n) { u64 i = 0;
  for (; i + 1 < n; i += 2, o += 9) { u64 lo = v[i] | v[i + 1] << 34; memcpy(o, &lo, 8); o[8] = (u8)(v[i + 1] >> 30); }
  if (i < n) { memcpy(o, v + i, 5); o += 5; } return o; }
static u8 *putQ(u8 *o, const u64 *v, u64 n) { for (u64 i = 0; i < n; i++, o += 3) memcpy(o, v + i, 3); return o; }
static int getP(u64 *v, const u8 *o, u64 n) { u64 i = 0, bad = 0;
  for (; i + 1 < n; i += 2, o += 9) { u64 a, b; memcpy(&a, o, 8); memcpy(&b, o + 1, 8); v[i] = a & ((1ULL << 34) - 1); v[i + 1] = b >> 26; bad |= v[i] >= PP || v[i + 1] >= PP; }
  if (i < n) { v[i] = 0; memcpy(v + i, o, 5); bad |= v[i] >= PP; } return !bad; }
static int getQ(u64 *v, const u8 *o, u64 n) { int bad = 0; for (u64 i = 0; i < n; i++, o += 3) { v[i] = o[0] | o[1] << 8 | o[2] << 16; bad |= v[i] >= QQ; } return !bad; }
static u8 *le(u8 *o, int n, u64 x) { for (int i = 0; i < n; i++) *o++ = (u8)(i < 8 ? x >> 8 * i : 0); return o; }
static u8 *putV(u8 *o, const u64 *p, u64 a, const u64 *q, u64 b) { o = le(le(o, 4, a), 4, b); return putQ(putP(o, p, a), q, b); }
