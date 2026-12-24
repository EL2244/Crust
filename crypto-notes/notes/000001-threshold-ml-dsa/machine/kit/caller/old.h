/* The tests of the calling programs in plain C, written apart from the proved program, as a reference for checks.py: what all programs share. */
#define _GNU_SOURCE
#include "system.h"
#include "sheet.h"
#include <stdio.h>
#include <string.h>
enum { TH = EK + SK + 1, ID = TH + 64 };
static const u8 *S;      /* the sheet */
/* Keccak-f[1600] by Algorithms 1 to 7 of FIPS 202; lane (x, y) is a[x + 5 y]. */
#define A(x, y) a[(x) % 5 + 5 * ((y) % 5)]
static u64 turned(u64 v, int n) { n %= 64; return n ? v << n | v >> (64 - n) : v; }
static int rc(int t) { u8 R[9] = {1};
  for (t %= 255; t > 0; t--) { memmove(R + 1, R, 8); R[0] = R[8]; R[4] ^= R[8]; R[5] ^= R[8]; R[6] ^= R[8]; }
  return R[0]; }
static void keccak(u64 *a) { static u64 RC[24]; u64 C[5], old[25];
  if (!RC[0]) for (int i = 0; i < 24; i++) for (int j = 0; j <= 6; j++) RC[i] |= (u64)rc(j + 7 * i) << ((1 << j) - 1);
  for (int i = 0; i < 24; i++) {
    for (int x = 0; x < 5; x++) C[x] = A(x, 0) ^ A(x, 1) ^ A(x, 2) ^ A(x, 3) ^ A(x, 4);
    for (int x = 0; x < 5; x++) for (int y = 0; y < 5; y++) A(x, y) ^= C[(x + 4) % 5] ^ turned(C[(x + 1) % 5], 1);
    for (int t = 0, x = 1, y = 0, z; t < 24; t++, z = y, y = (2 * x + 3 * y) % 5, x = z) A(x, y) = turned(A(x, y), (t + 1) * (t + 2) / 2);
    memcpy(old, a, 200); for (int x = 0; x < 5; x++) for (int y = 0; y < 5; y++) A(x, y) = old[(x + 3 * y) % 5 + 5 * x];
    memcpy(old, a, 200); for (int x = 0; x < 5; x++) for (int y = 0; y < 5; y++) A(x, y) ^= ~old[(x + 1) % 5 + 5 * y] & old[(x + 2) % 5 + 5 * y];
    A(0, 0) ^= RC[i]; } }
#undef A
static void sponge(u8 *out, u64 rate, u8 pad, const u8 *a, u64 n, const u8 *b, u64 m) { u64 s[25] = {0}, p = 0; u8 *x = (u8 *)s;
  for (u64 i = 0; i < n + m; i++) { x[p] ^= i < n ? a[i] : b[i - n]; if (++p == rate) keccak(s), p = 0; }
  x[p] ^= pad; x[rate - 1] ^= 128; keccak(s); memcpy(out, s, 64); }
static void sha3_512(u8 *o, const u8 *a, u64 n) { sponge(o, 72, 6, a, n, a, 0); }
u64 get(const u8 *p, int n) { u64 x = 0; while (n--) x = x << 8 | p[n]; return x; }
void put(u8 *p, int n, u64 x) { for (int i = 0; i < n; i++) p[i] = (u8)(x >> 8 * i); }
static char *hex(char *o, const u8 *p, int n) { for (int i = 0; i < n; i++) sprintf(o + 2 * i, "%02x", p[i]); return o; }
static void marked(u8 *h) { sponge(h, 72, 6, S, ML, h, 64); }
static int whole(const u8 *p, u64 have, u64 n, int mark) { u8 h[64]; if (have != n + 64) return 0; sha3_512(h, p, n); if (mark) marked(h); return !memcmp(h, p + n, 64); }
static long slot(int at, u8 *p, size_t max) { u64 n = get(S + at, 8); if (!n) return -1; if (n - 1 > max) return 0; memcpy(p, S + at + 8, n - 1); return (long)n - 1; }      /* a file on the sheet */
static int fetch(int at, u8 *p, size_t n) { long k = slot(at, p, n + 64); return k >= 0 && whole(p, k, n, 0); }
static int valid_keys(const uint8_t *ek, int n) {
  for (; n > 0; n--, ek += EK) for (int b = 0; b < EK - 32; b += 48) { int any = 0;
    for (const uint8_t *x = ek + b; x < ek + b + 48; x += 3) { if ((x[0] | (x[1] & 15) << 8) >= 3329 || (x[1] >> 4 | x[2] << 4) >= 3329) return 0; any |= x[0] | x[1] | x[2]; }
    if (!any) return 0; }
  return 1; }
static int has_place(const u8 *f, u64 n) { return whole(f, n, ID + ML, 0) && !memcmp(f + ID, S, ML); }
static int bound(int at, const u8 *h) { u8 x[128]; return fetch(at, x, 64) && !memcmp(h, x, 64); }
static int later(u64 c) { u8 per[72]; return !get(S + S_PERIOD, 8) || (fetch(S_PERIOD, per, 8) && c > get(per, 8)); }
static int expired(u64 t, u64 up, u64 life, u64 born, u64 wall) { u64 a = up - born;
  return life > 1 << 30 || a >= life || t < wall || t - wall >= life * 1000000000ULL || (t - wall) / 1000000000 > a + 1 + a / 1024; }
static u8 *O; static u64 *N; static int why;      /* the byte of a refusal */
static int no(int c) { why = c; return 0; }
static void add(const void *p, u64 n) { memcpy(O + *N, p, n); *N += n; }
static void byte(int x) { O[(*N)++] = (u8)x; }
/* The entries of all programs; the result is 0 at a refusal. */
static int shared(int e, u64 len, const u8 *inp, u64 n, const u8 *msg, u64 m, const u8 *priv, u64 k, const u8 *fresh, u64 c, u8 *sec, u64 *sn) {
  if (e == C_HASH) return sponge(O, 72, 6, inp, n, msg, m), *N = 64, sponge(sec, 72, 6, priv, k, fresh, c), *sn = 64;
  if (e == C_ENDING) { if (len < ML || n != 1 || *inp > 1) return 0; sha3_512(sec, priv, k); if (*inp) marked(sec); *sn = 64; byte(c == 64 && !memcmp(sec, fresh, 64)); return 1; }
  if (e == C_PLACE) { if (len < ML || !has_place(priv, k)) return 0; byte(1); add(priv, EK); add(priv + EK + SK, 65); return 1; }
  if (e == C_VALID) { if (m % EK || m / EK > 128 || !valid_keys(msg, m / EK)) return 0; byte(1); return 1; }
  if (n != 40 || expired(get(inp, 8), get(inp + 8, 8), get(inp + 16, 8), get(inp + 24, 8), get(inp + 32, 8))) return 0;
  byte(1); return 1; }
static int own(int e, const u8 *inp, u64 n, const u8 *msg, u64 m, const u8 *priv, u64 k, const u8 *fresh, u64 c, u8 *sec, u64 *sn);
void old(int e, const u8 *s, u64 len, const u8 *a, u64 an, const u8 *b, u64 bn, const u8 *c, u64 cn, const u8 *d, u64 dn, u8 *out, u64 *on, u8 *sec, u64 *sn) { S = s; O = out; N = on; why = 16;
#ifdef PRINT
  if (e == C_NONCE) len = SHEET;
#endif
  if (!(e <= C_YOUNG ? shared(e, len, a, an, b, bn, c, cn, d, dn, sec, sn) : len == SHEET && own(e, a, an, b, bn, c, cn, d, dn, sec, sn))) *on = *sn = 0, byte(why); }
