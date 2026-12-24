// What signer and verifier share: hashes, ring products, the two spectral tests, challenges, the coders and Verify.
// TABLES names the header from tables.py. On a Cortex-M4 the kernels come from kernels.py; elsewhere from portable.h.
#include "signer.h"
typedef short i16; typedef signed char i8;
#include TABLES
enum { M1 = L1 * D, N = L2 * D, M = M1 + N, NS = (LK + L2) * D, THETA = LAM + 34, ENTRY = (16 + 3 * LAM + THETA + 3) & ~3, GROUP = 32 };
#ifndef STAT
#define STAT(x)
#endif
void ntt(i32 *a, const i32 *z), intt(i32 *a, const i32 *z);
void mac(i32 *o, const i32 *a, const i32 *y, const i32 *z);   // o = sum of a[j] y[j] / 2^32 over L1 components
struct pick { const u32 *table; u16 *mark; u32 epoch; i32 point, sum, before; u32 j; };
void scan(struct pick *k, const u8 *p, u32 n, u32 end);       // adds the bounds of queries n to end - 1, read from p, to the pick's sum
void join(i32 *u, const i32 *o, const i32 *minus);            // from the residues o and u, the value modulo q, less a vector
void stream(u32 *o, const u32 *cv, u32 n);                    // output block n of BLAKE3, when the last input block is zero
void gather(i32 *g, const i32 *a, const i32 *b, const i32 *z);   // g += a^* b / 2^32, on transforms
void horner(u32 *o, u32 len, u32 m, u32 c);                   // the number o times m, plus c
void load16(i32 *o, const i16 *x);
const u8 *extend(const u8 *p, u32 j, u32 n);
#ifndef MORE
#define MORE 128   // bytes of a query's further output that are tried first
#endif
#define CELL(h) ((h) >> 5 ^ (h) >> 31)
static inline i32 sat(i32 a, i32 b) {
#ifdef __thumb2__
  return __builtin_arm_qadd(a, b);
#else
  i64 t = (i64)a + b; return t > 0x7fffffff ? 0x7fffffff : t;
#endif
}
static inline i32 clip(i32 a) {   // to 16 bits; the coder refuses a clipped value
#ifdef __thumb2__
  return __builtin_arm_ssat(a, 16);
#else
  return a > 32767 ? 32767 : a < -32768 ? -32768 : a;
#endif
}
void product(u32 *m, const u32 *f, u32 n);                    // multiplies the number m[0..6] 2^m[7] by n factors
void draw1(i16 *y, u32 *r, const u32 *sign);                  // D coordinates from P_1; r gets their weights
void draw2(i32 *u, u32 *r, u8 *w);                            // D coordinates from P_2; u gets y_2 and r the weights
void sparse8(u32 *o, const u8 *v, const u16 *off), sparse16(u32 *o, const u8 *v, const u16 *off), sparse32(u32 *o, const u8 *v, const u16 *off);

// Memory. work is shared: transforms, packed strings, the pick's table, shifted copies, a second signature.
static struct { i32 work[1280], u[N], row[D]; i16 y[M1], r[M]; u16 tau[N], e[64]; i8 s[NS], c[D]; u8 w[N], sig[(SIGLEN + 3) & ~3], mu[2 * LAM], ck[64]; u32 head[64]; } *const S = (void *)signer_work;
u32 signer_work[sizeof *S / 4]; const u32 signer_work_len = sizeof *S;

// Hashes: every input starts with pid and a role of 8 bytes.
#if SHAKE
#include "shake.h"
static sponge hs, base;
#define h_in(p, n) sp_absorb(&hs, p, n)
static void h_new(void) { sp_init(&hs, SHAKE256); }
static void h_end(void) { sp_end(&hs, PAD_SHAKE); }
static void h_words(u32 *o, u32 n) { sp_squeeze(&hs, o, 4 * n); }
static void list_end(void) { copy(&base, &hs, sizeof hs); }
static void list_out(u32 *o, u32 t, u32 n) { copy(&hs, &base, sizeof hs); hs.lane[0] = t; hs.pos += 4; h_end(); h_words(o, n / 4); }
#define list_more(o, j, n) list_out(o, (j) | 1 << 16, n)
static void h_out(void *o, u32 n) { h_end(); sp_squeeze(&hs, o, n); }
#else
static b3_state hs; static u32 at;
#define h_in(p, n) b3_update(&hs, p, n)
static void h_new(void) { b3_init(&hs, 0, 0); }
static void h_end(void) {   // a long output: the input is filled up to a block and gets one more block of zeros
  b3_short(hs.cv, hs.cv, hs.buf, 0, B3_LF(64, hs.n <= 64 ? B3_START : 0)); at = 0;
}
static void h_words(u32 *o, u32 n) { for (; n; n -= 16, o += 16) stream(o, hs.cv, at++); }   // n is a multiple of 16
#define list_end h_end
static void list_out(u32 *o, u32 t, u32 n) { at = t * (OUT / 64); h_words(o, n / 4); }
static void list_more(u32 *o, u32 j, u32 n) { at = 65536 + 8 * j; h_words(o, n / 4); }
#define h_out(o, n) b3_final(&hs, o, n)
#endif
static void h_start(u32 role) { u32 r[2] = {role, 0}; h_new(); h_in(PID, LAM); h_in(r, 8); }
static void h_two(void *o, u32 role, const void *a, u32 n, const void *b, u32 m) { h_start(role); h_in(a, n); h_in(b, m); h_out(o, LAM); }

// Products, through transforms modulo two primes.
static inline i32 mont(i64 a, i32 p, u32 pinv) { return (a + (i64)(i32)((u32)a * pinv) * p) >> 32; }
#define ZN (D + 1)
#define MONT(a, z) mont(a, (z)[0], (z)[1])
static inline i32 modq(i32 x) { x += x >> 31 & Q; x -= Q; return x + (x >> 31 & Q); }   // from (-q, 2q)
static inline i32 lift(i32 r0, i32 r1) { return mont((i64)r1 * CRT - (i64)r0 * CRT, P1, P1INV); }   // the value is r0 + p_0 lift
static void load8(i32 *o, const i8 *x) { for (int i = 0; i < D; i++) o[i] = x[i]; }
static void amul(i32 *u, const i16 *x, const i32 *minus) {   // u = A x - minus; the transform of x modulo p_0 stays in work
  for (int p = 1; p >= 0; p--) {
    for (int j = 0; j < L1; j++) { load16(S->work + j * D, x + j * D); ntt(S->work + j * D, ZF + p * ZN); }
    for (int i = 0; i < L2; i++) {
      i32 *o = p ? u + i * D : S->row;
      mac(o, AH + (p * L2 + i) * M1, S->work, ZF + p * ZN); intt(o, ZI + p * ZN);
      if (!p) join(u + i * D, o, minus + i * D);
    }
  }
}
static void finish(i32 *g, int p) { for (int i = 0; i < D; i++) g[i] = MONT((i64)g[i] * SCALE[p], ZF + p * ZN); intt(g, ZI + p * ZN); }
static inline i32 center0(i32 x) { x = mont((i64)x * R0, P0, P0INV); x -= (P0 / 2 - x) >> 31 & P0; return x + ((x + P0 / 2) >> 31 & P0); }
static void spectrum(i64 *o, const i32 *g, int a) {   // 2 sum g_u C_au, for a and for d/2 - 1 - a
  i64 even = 0, odd = 0; u32 st = 2 * a + 1, x = st;
  for (int u = 1; u < D / 2 - 1; u += 2) { odd += (i64)g[u] * COS[x]; x = (x + st) & (2 * D - 1); even += (i64)g[u + 1] * COS[x]; x = (x + st) & (2 * D - 1); }
  odd += (i64)g[D / 2 - 1] * COS[x]; o[0] = 2 * (even + odd); o[1] = 2 * (even - odd);
}
static u32 ok(void) {   // the randomizer test
  i32 *g = S->work, *a = g + 2 * D; i64 v[2], bad = 0;
  for (int p = 0; p < 2; p++) { wipe(g + p * D, 4 * D);
    for (int i = 0; i < L1 + L2; i++) { load16(a, S->r + i * D); ntt(a, ZF + p * ZN); gather(g + p * D, a, a, ZF + p * ZN); }
    finish(g + p * D, p); }
  for (int i = 0; i < D / 2; i++) g[i] += (u32)lift(g[i], g[D + i]) * P0;
  i64 room = 65536LL * BS * BS - (i64)(65536 + D / 2) * g[0];
  for (int i = 0; i < D / 4; i++) { spectrum(v, g, i); bad |= (room - v[0]) | (room - v[1]); }
  return bad >= 0;
}
static u32 filter(void) {   // the key filter
  i32 *g = S->work, *a = g + 2 * D; i64 v[2], bad, y[8] = {0};
  wipe(g, 8 * D);
  for (int i = 0; i < LK + L2; i++) { load8(a, S->s + i * D); ntt(a, ZF); gather(g + (i >= LK) * D, a, a, ZF); }
  finish(g, 0); finish(g + D, 0);
  for (int i = 0; i < D / 2; i++) g[i] = center0(g[i]) * W1 + center0(g[D + i]) * W2;
  i64 g0 = (i64)g[0] << 16, h = (i64)g[0] * (D / 2);
  if (g0 > FILTER[0]) return 0;
  bad = 0;
  for (int i = 0; i < D / 2; i++) {
    if (!(i & 1)) spectrum(v, g, i / 2);
    i64 lo = v[i & 1] - h, hi = v[i & 1] + h;
    bad |= (g0 + lo - FILTER[1]) | (lo - FILTER[2]) | (FILTER[11] - hi);
    for (int j = 0; j < 8; j++) { i64 x = hi - FILTER[3 + j]; y[j] += x & ~(x >> 63); }
  }
  for (int j = 0; j < 8; j++) bad |= FILTER[12 + j] - 2 * y[j];
  return bad >= 0;
}

#include "portable.h"

// Challenges. A term is x^e with e below 2d. Work holds the pick's table, the marks and the hash outputs.
#define TAB ((u32 *)S->work)
#define MARKS ((u16 *)(S->work + 2 * D))
#define LIST ((u8 *)(S->work + 2 * D + D / 2))       // OUT bytes, then 0, 1, ..., d - 1
#define LONG (LIST + ((OUT + D + 3) & ~3))            // one query's part, 384 more bytes, then 0, 1, ..., d - 1
#define LEAD (-PART & 3)
static void list_start(void) {
  u32 g[16]; h_start('H'); h_in(S->w, N); h_in(S->mu, 2 * LAM); h_out(g, 64); h_start('h'); h_in(g, 64); list_end();
  wipe(MARKS, 2 * D); for (int i = 0; i < D; i++) LIST[OUT + i] = LONG[LEAD + PART + 384 + i] = i;
}
const u8 *extend(const u8 *p, u32 j, u32 n) { copy(LONG + LEAD, p, PART); list_more((u32 *)(LONG + LEAD + PART), j, n); return LONG + LEAD; }
static void query(u32 j, u32 epoch) {   // the terms of H(w, mu, j): the first k distinct positions that its bytes name
  list_out((u32 *)LIST, j / 3, OUT); const u8 *p = LIST + j % 3 * PART;
  for (u32 more = 0;; more = 1) {
    const u8 *q = p + (D == 256) * 8;
    for (int i = 0; i < K; i++) {
      u32 b; do b = *q++; while (MARKS[b & (D - 1)] == epoch);
      MARKS[b & (D - 1)] = epoch; S->e[i] = D == 128 ? b : b + (p[i / 32 * 4 + 3 - i % 32 / 8] >> (7 - i % 8) & 1) * D;
    }
    if (more || q <= p + PART) return;
    p = extend(p, j, 384); epoch++;
  }
}
static void dense(u32 turn) { wipe(S->c, D); for (int i = 0; i < K; i++) { u32 e = (S->e[i] + turn * (D / 2)) & (2 * D - 1); S->e[i] = e; S->c[e & (D - 1)] = 1 - 2 * (e / D); } }
// c x over the integers: v holds x, -x, x, and each term reads d entries from its own place.
#define TIMES(T, f, o, x) do { T *v = (T *)(S->work + (sizeof(T) == 4 ? 512 : 640)); u16 off[K]; \
  for (int i = 0; i < D; i++) { T t = x; v[i] = v[2 * D + i] = t; v[D + i] = -t; } \
  for (int i = 0; i < K; i++) off[i] = (2 * D - S->e[i]) * sizeof(T); f((u32 *)(o), (u8 *)v, off); } while (0)

// The string tau, as one number in base J_r.
static void tau_pack(u32 *o) {
  wipe(o, (TAULEN + 11) & ~3);
  for (int i = (N - 1) / 3 * 3; i >= 0; i -= 3)   // the length bounds the words that the digits so far can fill
    horner(o, (N - i) * (TAULEN * 8 * 64 / N + 1) / 2048 + 1, JR * JR * JR, S->tau[i] + JR * ((i + 1 < N ? S->tau[i + 1] : 0) + JR * (i + 2 < N ? S->tau[i + 2] : 0)));
}
static u32 tau_unpack(const u8 *in) {   // 1 if the bytes encode a string in range
  u32 *a = TAB, len = (TAULEN + 3) / 4, r = 0; a[len - 1] = 0; copy(a, in, TAULEN);
  for (int i = 0; i < N; i += 3) {
    r = a[len - 1] >> (32 - DIVSH);
    for (int j = len - 1; j >= 0; j--) {   // division by an invariant, after Moeller and Granlund
      u32 x = a[j] << DIVSH | (j ? a[j - 1] >> (32 - DIVSH) : 0), d = (u32)JR * JR * JR << DIVSH;
      u64 t = (u64)DIVV * r + ((u64)r << 32 | x); u32 q = (t >> 32) + 1; r = x - q * d;
      if (r > (u32)t) q--, r += d;
      if (r >= d) q++, r -= d;
      a[j] = q;
    }
    r >>= DIVSH; while (len > 1 && !a[len - 1]) len--;
    for (int j = i; j < i + 3 && j < N; j++) { S->tau[j] = r % JR; r /= JR; }
  }
  return !r && !a[0] && len == 1;
}

// The signature: low bits of Z_1, then zeros, then an rANS stream of c, the high parts of Z_1 and the hints, whose state ends as j.
#define LOW (1u << 23)
static u32 x; static u8 *xp, *xe;
static inline void put(u32 c, u32 f) { while (x >= f << 15) { STAT(bytes++); if (xp > xe) *--xp = x; else xe = 0, xp = 0; x >>= 8; } u32 h = x / f; x = (h << 16) + x - h * f + c; }
static inline void take(u32 c, u32 f) { x = f * (x >> 16) + (x & 65535) - c; while (x < LOW && xp < xe) x = x << 8 | *xp++; }
static inline u32 nearest(u32 u, const u16 **t) { u32 a = 2 * J * u + Q, j = a / (2 * Q); *t = HC + (a - j * 2 * Q) * 16 / (2 * Q) * (2 * HLO + 2); return j; }
static u32 encode(u8 *o, u32 j) {   // from c, Z_1 in y, w, and Z_2 in u. Returns the bytes used, or 0
  u32 bad = 0, left = 0; x = j; xp = o + SIGLEN; xe = o + RAW;
  for (int i = N - 1; i >= 0; i--) {
    const u16 *t; i32 h = S->w[i] - nearest(modq(REP[REACH + S->w[i]] - S->u[i]), &t);
    if (h < -J / 2) h += J; if (h > J / 2) h -= J;
    u32 s = h + HLO; if (s > 2 * HLO) bad = 1, s = 0;
    put(t[s], (u16)(t[s + 1] - t[s]));
  }
  for (int i = M1 - 1; i >= 0; i--) { u32 s = (S->y[i] >> ZBITS) + ZLO; if (s >= 2 * ZLO) bad = 1, s = 0; put(ZC[s], (u16)(ZC[s + 1] - ZC[s])); }
  for (int i = D - 1; i >= 0; i--) {
    left += S->c[i] & 1; if (!left) continue;
    u32 h = (left << 15) / (D - i);
    if (S->c[i]) put(S->c[i] > 0 ? 0 : h, h); else put(2 * h, 65536 - 2 * h);
  }
  for (; x; x >>= 8) { STAT(bytes++); if (xp > xe) *--xp = x; else xp = 0; }
  if (bad || !xp) return 0;
  wipe(xe, xp - xe);
  u32 a = 0, n = 0; u8 *p = o;
  for (int i = 0; i < M1; i++) { a |= (S->y[i] & ((1 << ZBITS) - 1)) << n; n += ZBITS; if (n >= 8) { *p++ = a; a >>= 8; n -= 8; } }
  return RAW + (o + SIGLEN - xp);
}
static i64 norm(void) { i64 a = 0; for (int i = 0; i < M1; i++) a += S->y[i] * S->y[i]; for (int i = 0; i < N; i++) a += (i64)S->u[i] * S->u[i]; return a; }
// Verify, with tau unpacked and mu derived. 1 if it accepts.
static u32 verify(const u8 *sig) {
  u32 left = K, a = 0, n = 0; const u8 *p = sig;
  x = 0; xp = (u8 *)sig + RAW; xe = (u8 *)sig + SIGLEN; while (x < LOW && xp < xe) x = x << 8 | *xp++;
  for (int i = 0; i < D && left; i++) {
    u32 h = (left << 15) / (D - i), v = x & 65535;
    if (v < 2 * h) { S->e[--left] = i + (v >= h) * D; take(v >= h ? h : 0, h); } else take(2 * h, 65536 - 2 * h);
  }
  dense(0);
  for (int i = 0; i < M1; i++) {
    u32 v = x & 65535, s = ZS[v >> 8]; while (s < 2 * ZLO - 1 && v >= ZC[s + 1]) s++;
    take(ZC[s], (u16)(ZC[s + 1] - ZC[s]));
    if (n < ZBITS) { a |= *p++ << n; n += 8; }
    S->y[i] = (s - ZLO) << ZBITS | (a & ((1 << ZBITS) - 1)); a >>= ZBITS; n -= ZBITS;
  }
  amul(S->u, S->y, BP);
  for (int j = 0; j < L2; j++) {
    TIMES(i32, sparse32, S->row, BV[j * D + i] + DELTA * S->tau[j * D + i]);
    for (int i = 0; i < D; i++) {
      const u16 *t; u32 u = (u32)(S->u[j * D + i] - S->row[i] + 2 * K * Q) % Q, v = x & 65535, s = HLO; i32 w = nearest(u, &t);
      while (v < t[s]) s--;
      while (s < 2 * HLO && v >= t[s + 1]) s++;
      take(t[s], (u16)(t[s + 1] - t[s]));
      w += s - HLO; if (w < 0) w += J; if (w >= J) w -= J;
      i32 z = REP[REACH + w] - u; if (z < -Q / 2) z += Q; if (z > Q / 2) z -= Q;
      S->w[j * D + i] = w; S->u[j * D + i] = z;
    }
  }
  u32 j = x;
  if (j >= NL || norm() > (i64)BN * BN || !encode((u8 *)S->work, j) || differ(S->work, sig, SIGLEN)) return 0;
  i8 c[D]; copy(c, S->c, D); list_start(); query(j, 1);
  for (int g = 0; g < 4; g++) { dense(g > 0); if (!differ(c, S->c, D)) return 1; }
  return 0;
}
// One try of Rand: the draw of r_1, and then, from u = t + A r_1 - b, the rounding and the stopping rule.
static void rand_draw(const u8 *rs, u32 i) {
  u32 c[2] = {i, 0}, *b = (u32 *)S->row, n = D;
  h_start('r'); h_in(rs, 64); h_in(c, 8); h_end();
  for (int a = 0; a < M1;) {
    if (n == D) { h_words(b, D); n = 0; }
    u64 v = (u64)b[n++] * A0; i32 r = v >> 32; v = (u64)(u32)v * A0; r += v >> 32; v = (u64)(u32)v * A0; r += v >> 32;
    S->r[a] = r - 3 * (A0 - 1) / 2; a += (u32)v >= A0REJ;
  }
}
static u32 rand_stop(void) {
  u32 bad = 0;
  for (int a = 0; a < N; a++) { u32 v = modq(S->u[a] + DELTA / 2), t = v / DELTA; S->tau[a] = t; S->r[M1 + a] = DELTA / 2 - (v - t * DELTA); bad |= JR - 1 - t; }
  return !(bad >> 31) && ok();
}
