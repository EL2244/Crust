// The signers under shifted keys, for a device with 16 kB of RAM. The formats are those of ../shifted-keys.
//   SCHEME  1 one message a key (tower), 2 one message a key (under a debt), 3 the key shifted twice
//   RUNS    2 computes each step twice and compares, 1 computes once
//   KAT_IN_SIGN, KECCAK_STACK  save RAM inside the wallet shell: the known-answer test runs when signing starts, and Keccak keeps its frame in the work area
//   FIXED   1 makes all 15 tests of every trial, 0 stops at the first that fails
#include <arm_acle.h>
#include "signer.h"
#include "shake.h"
#include "ntt.h"
#include "shifted.h"
#include "constants.h"   // MATRIX, PID, LEDGER and KAT, written by build.py
#if SCHEME == 2
#define SALT_TAG "debt-salt"
#else
#define SALT_TAG "salt"
#endif
#ifndef KAT_IN_SIGN
#define KAT_IN_SIGN 0
#endif
#ifdef KECCAK_STACK
extern u32 *sp_stack;
#define OWN_STACK(p) (sp_stack = (p))
#define SCRUB (sp_stack ? 308 : 888)
#else
#define OWN_STACK(p)
#define SCRUB 888   // bytes of stack below signer_sign that a signature can use; measure.py checks that none is left unwiped
#endif
#define NI static __attribute__((noinline))
enum { K = 8, L = 7, TAU = 60, GAMMA2 = (NTT_Q - 1) / 32, U_MAX = 392960, OMEGA = 120, TRIALS = 9362, SIG = 64 + 640 * L + OMEGA + K,
#if SCHEME == 3
  G = 3 << 17, BETA = 240, Z_MAX = 523657, R_OFF = 4094, R_BYTES = 429, E_MIN = -4094, E_MAX = 4093, PARTS = 2,
  Q_THETA = 33, Q_ZETA = 97, Q_SEATS = 161, Q_TRY = 165, Q_ROW = 167, Q_KD = 168, Q_PHI = 200, Q_WORDS = 232, Q_MAX = 328
#else
  G = 1 << 18, BETA = 120, Z_MAX = 507783, R_OFF = 4096, R_BYTES = 416, E_MIN = -4095, E_MAX = 4096, PARTS = 1,
#if SCHEME == 1
  Q_THETA = 33, Q_TRY = 97, Q_ROW = 99, Q_KD = 100, Q_PHI = 132, Q_MAX = 164
#else
  Q_THETA = 33, Q_TRY = 97, Q_KD = 99, Q_PHI = 131, Q_IOTA = 163, Q_MAX = 195
#endif
#endif
};
void row_mul(const i32 *row, i32 *h), row_mul_add(const i32 *row, i32 *h, const i32 *e);
const u32 *small_mul(u32 *r, const u32 *lists);

// What lasts from the setup to the reply. The two runs must agree on all of it.
struct keep { u32 x[K + L][32], mu[16], rho[16], sr[16], tau[SCHEME == 2 ? 8 : 0], try, key_sum[2]; };   // x: the secret plus 4, coefficients i and i + 128 in byte i
struct work {
  sponge s;
  i32 h[L][256], p[256];           // seven transforms, and the polynomial in hand
  union {
    u32 w[K][128];                 // in a trial: 16 bits a coefficient of A y, see commit()
    struct { u32 w1[K][32], t1[K][80], spare[128]; };   // afterwards: pack_4(w1) and the shifted key; spare and the next two fields hold a transform
  };
  u32 second[64], list[TAU + 4 * PARTS];    // also the stack of the Keccak permutation, with KECCAK_STACK
  struct keep k;
};
u32 signer_work[sizeof(struct work) / 4]; const u32 signer_work_len = sizeof signer_work, signer_key_len = 32;
#define W ((struct work *)signer_work)

#include "common.h"

// ExpandS, added to x
NI void add_short(const u32 *seed) {
  u32 *out = (u32 *)W->p;
  for (int j = 0; j < K + L; j++) { short_poly((u8 *)out, seed, j); for (int i = 0; i < 32; i++) W->k.x[j][i] += (out[i] | out[32 + i] << 4) - 0x22222222; }
}
// p += x_j
NI void add_x(i32 *p, int j) { const u8 *x = (const u8 *)W->k.x[j]; for (int n = 0; n < 128; n++) { p[n] += (x[n] & 15) - 4; p[128 + n] += (x[n] >> 4) - 4; } }
// Leaves K0 and kappa0 in k0[0..31], and the secret in x.
NI void derive(const u32 *seed, u32 *k0) {
  u32 rho[16]; F("key"); put(seed, 32); put(PID, 32); f_close(rho, 64); get(k0, 128);
  for (int i = 0; i < (K + L) * 32; i++) W->k.x[0][i] = 0x44444444;
  add_short(rho); wipe(rho, 64);
}
NI void row_of(int i) { row_mul(MATRIX + 256 * L * i, W->h[0]); intt(W->p); }
// t1 = the top bits of A (x1 + r) + x2, at 8 + 2 bits a coefficient. h keeps the transforms of x1 + r. Returns 0 if the try passes.
NI u32 shifted_key(void) {
  u32 bad = 0; const u8 *in = (u8 *)W->t1;
  F("shift"); put(W->k.sr, 64); put(&W->k.try, 2); f_close(W->t1, L * R_BYTES + 7 & ~7);
  for (int j = 0; j < L; j++, in += R_BYTES) {
    i32 *h = W->h[j]; u32 n = 0;
    for (u32 i = 0, a = 0, c = 0; i < R_BYTES; i++) {
      a |= in[i] << c; c += 8;
      if (c >= 13) { u32 v = a & 8191; a >>= 13; c -= 13; if (n < 256) h[n] = v - R_OFF; n += SCHEME < 3 || v < 2 * R_OFF; }
    }
    bad |= n < 256; add_x(h, j); ntt(h);
  }
  for (int i = 0; i < K; i++) {
    row_of(i); add_x(W->p, L + i); u8 *lo = (u8 *)W->t1[i], *hi = lo + 256; wipe(hi, 64);
    for (int n = 0; n < 256; n++) {
      i32 t = lift(reduce(W->p[n])), t1 = t + 4095 >> 13, e = t - (t1 << 13);
      bad |= (u32)(t1 - 1 | 1022 - t1 | e - E_MIN | E_MAX - e) >> 31;
      lo[n] = t1; hi[n & 63] |= (t1 >> 8 & 3) << 2 * (n >> 6);
    }
  }
  return bad;
}
// kd, from the bit planes of t1. They go to h.
NI void key_digest(u32 *kd, u32 row) {
  u32 *pl = (u32 *)W->h;
  for (int b = 0; b < 10; b++) for (int n = 0; n < 64; n++) {
    u32 v = 0;
    for (int i = 0; i < K; i++) v |= ((b < 8 ? W->t1[i][n] >> b : W->t1[i][64 + (n & 15)] >> 2 * (n >> 4) + b - 8) & 0x01010101) << i;
    pl[64 * b + n] = v;
  }
#if SCHEME == 1
  key_chain(kd, pl, 20, row);
#else
  h_open(198, PID); b3_update(B3, pl, 2560); b3_final(B3, kd, 32);
#endif
}
// Everything before the first trial. q is the request.
NI u32 setup(const struct sign_in *in, const u8 *q) {
  struct keep *k = &W->k; u32 *k0 = W->w[0], *kappa = k0 + 16, *phi = k0 + 32, *kd = k0 + 48, bad = 0, row = 0;
  wipe(k, sizeof *k); derive(in->seed, k0); k->try = q[Q_TRY] | q[Q_TRY + 1] << 8;
#if SCHEME == 1
  row = q[Q_ROW]; copy(phi, in->msg, 32);
  F("sr1"); put(q + Q_THETA, 64); put(PID, 32); put(kappa, 64); put(in->image, 32); put(phi, 32); put(&row, 1); f_close(k->sr, 64);
#elif SCHEME == 2
  F("sr2"); put(kappa, 64); put(q + Q_THETA, 64); put(in->image, 32); put(in->msg, 32); f_close(k->sr, 64);
  F("xi"); put(k->sr, 64); put(&k->try, 2); f_close(phi, 32);
  h_pair(k->tau, 1053, phi, in->msg); h_pair(phi, 1057, k->tau, q + Q_IOTA);
#else
  row = q[Q_ROW]; copy(phi, in->msg, 32);
  F("sr3"); put(q + Q_THETA, 64); put(q + Q_SEATS, 4); put(PID, 32); put(kappa, 64); put(&row, 1); f_close(k->sr, 64);
  F("narrow"); put(k->sr, 64); f_close(k->rho, 64); add_short(k->rho);
  F("word"); put(q + Q_ZETA, 68); put(&row, 1); put(in->image, 32); put(phi, 32); f_close(phi + 8, 32);
  bad = differ(phi + 8, q + Q_WORDS + 32 * row, 32);
  F("words"); put(PID, 32); put(q + Q_WORDS, 32 * q[Q_SEATS]); f_close(phi + 8, 32);
#endif
  F("mask-salt"); put(k->sr, 64); put(&k->try, 2); f_close(k->rho, 64);
  F("coin"); put(k0, 64); put(in->image, 32); put(k->rho, 64); f_close(k->rho, 64); wipe(k0, 128);
  bad |= shifted_key(); sum(k->key_sum, W->t1, sizeof W->t1); key_digest(kd, row); bad |= differ(kd, q + Q_KD, 32);
  u32 tail[2] = {row + (SCHEME < 3 ? 1 << 16 : 1 << 17), 0};
  sp_init(&W->s, SHAKE256); put(kd, 32); put(PID, 32); put(phi, SCHEME < 3 ? 32 : 64); put(tail, SCHEME < 3 ? 8 : 7); s_close(k->mu, 64);
  sp_init(&W->s, SHAKE256); put(k->rho, 64); put(k->mu, 64); s_close(k->rho, 64);
  return bad ? REFUSE_KEY : 0;
}

// The transform of one polynomial of the mask.
NI void mask(i32 *y, u32 nonce) {
  sp_seed(&W->s, SHAKE256, (u8 *)W->k.rho, 64, nonce);
#if SCHEME < 3
  const u32 *a = (u32 *)y + 96; get(y + 96, 640);
  for (int i = 0; i < 32; i++, a += 5, y += 8) {
    u32 a0 = a[0], a1 = a[1], a2 = a[2], a3 = a[3], a4 = a[4];
#define Y(v) (G - (i32)((v) >> 1 & 0x7ffff))
    y[0] = Y(a0); y[1] = Y(a0 >> 20 | a1 << 12); y[2] = Y(a1 >> 8); y[3] = Y(a1 >> 28 | a2 << 4);
    y[4] = Y(a2 >> 16 | a3 << 16); y[5] = Y(a3 >> 4); y[6] = Y(a3 >> 24 | a4 << 8); y[7] = Y(a4 >> 12);
  }
#else
  const u32 *a = (u32 *)y + 112; u32 *b = W->second, d[14], n = 0; u8 *c = (u8 *)d; get(y + 112, 576);
  for (u32 len = 104; n < 52; len = 136) {   // keep the bytes below 243; a second round is as good as never needed
    get(b, len);
    for (u32 i = 0; i < len; i++) { u32 v = ((u8 *)b)[i]; c[n] = v; n += (v < 243) & (n < 52); }
  }
  for (u32 i = 0, m = 0, acc = 0, bits = 0; i < 52; i++) {   // five digits of two bits from each
    u32 v = c[i], e = 0;
#pragma unroll
    for (int k = 0; k < 4; k++) { u32 t = v * 171 >> 9; e |= v - 3 * t << 2 * k; v = t; }
    e |= v << 8; acc |= e << bits; bits += 10;
    if (bits >= 32) { b[m++] = acc; bits -= 32; acc = e >> 10 - bits; }
  }
  for (int i = 0; i < 16; i++, a += 9, y += 16) {
    u32 v[9], e = b[i];
#pragma unroll
    for (int k = 0; k < 9; k++) v[k] = a[k];
#pragma unroll
    for (int k = 0; k < 16; k++) {
      int s = 18 * k & 31; u32 l = v[18 * k >> 5] >> s; if (s > 14) l |= v[(18 * k >> 5) + 1] << 32 - s;
      y[k] = G - (i32)(l & 0x3ffff | (e >> 2 * k & 3) << 18);
    }
  }
  wipe(b, 136); wipe(d, sizeof d);
#endif
  ntt(y - 256);
}
static inline i32 high(i32 a) { return (unsigned long long)(u32)(a + GAMMA2 - 1) * (u32)((1ULL << 48) / (2 * GAMMA2) + 1) >> 48; }   // the floor of (a + GAMMA2 - 1) / (2 GAMMA2): 0..16, where 16 stands for 0
// Row i of A y. A coefficient keeps its high part, and the distance d of its low part from the nearer end of the range, cut to 11 bits:
// |Lo(w - c x2)| < GAMMA2 - BETA exactly if |d - c x2| > BETA. The halves of a word are coefficients 0, 2 or 1, 3 of each four.
NI void commit(int i) {
  row_of(i); u8 *w1 = (u8 *)W->p;
  for (int n = 0; n < 256; n += 4) {
    u32 v[4];
#pragma unroll
    for (int k = 0; k < 4; k++) {
      i32 a = lift(W->p[n + k]), j = high(a), w0 = a - j * 2 * GAMMA2 - (j >> 4), m = w0 - 1 >> 31;
      v[k] = (u32)(__ssat(w0 - (GAMMA2 ^ m) + m, 11) + BETA) << 4 | j & 15;
    }
    W->w[i][n / 2] = v[0] & 0xffff | v[2] << 16; W->w[i][n / 2 + 1] = v[1] & 0xffff | v[3] << 16;
    *(u16 *)(w1 + n / 2) = v[0] & 15 | (v[1] & 15) << 4 | (v[2] & 15) << 8 | v[3] << 12;
  }
  put(w1, 128);
}
// SampleInBall on one block, into c. Returns 0 if the block is enough.
NI u32 ball(signed char *c, const u32 *ct) {
  u8 *b = (u8 *)W->p; u32 at = 8, i = 256 - TAU;
  sp_init(&W->s, SHAKE256); put(ct, 64); sp_end(&W->s, PAD_SHAKE); sp_block(&W->s, (u32 *)b, 17); wipe(c, 256);
  for (; at < 136 && i < 256; at++) { u32 j = b[at], t = i - (256 - TAU); if (j <= i) { c[i] = c[j]; c[j] = 1 - 2 * (b[t >> 3] >> (t & 7) & 1); i++; } }
  return i < 256;
}
// The lists that small_mul reads: PARTS groups of terms, each split by exponent modulo 4. A term points into the table x, -x, x in p.
NI void lists(const signed char *c) {
  u32 *o = W->list, n = 0;
  for (int part = 0; part < PARTS; part++) {
    u32 from = n, left = TAU / PARTS; while (left) left -= c[n++] & 1;
    for (u32 b = 4; b--;) { for (u32 i = (from & ~3) + b; i < n; i += 4) if (i >= from && c[i]) *o++ = (u32)W->p + (c[i] > 0 ? 512 : 256) - (i - b); *o++ = 0; }
  }
}
// c x_j, in signed bytes: at p + 768, and with two parts the rest in second
NI void times_c(int j) {
  u32 *t = (u32 *)W->p, *r = t + 192;
  for (int i = 0; i < 32; i++) {
    u32 a = W->k.x[j][i] & 0x0f0f0f0f, b = W->k.x[j][i] >> 4 & 0x0f0f0f0f;
    t[i] = t[128 + i] = __usub8(a, 0x04040404); t[64 + i] = __usub8(0x04040404, a);
    t[32 + i] = t[160 + i] = __usub8(b, 0x04040404); t[96 + i] = __usub8(0x04040404, b);
    r[i] = r[32 + i] = 0; if (PARTS > 1) W->second[i] = W->second[32 + i] = 0;
  }
  const u32 *l = small_mul(r, W->list); if (PARTS > 1) small_mul(W->second, l);
}
NI void back(i32 *o, const i32 *h) { for (int n = 0; n < 256; n++) o[n] = mont(h[n]); intt(o); }
NI u32 test_z(int j) {
  i32 *y = W->h[j]; const signed char *r = (signed char *)(W->p + 192), *s = (signed char *)W->second; u32 f = 0;
  back(y, y); times_c(j);
  for (int n = 0; n < 256; n++) { i32 z = reduce(y[n]) + r[n] + (PARTS > 1 ? s[n] : 0); f |= G - BETA - 1 - z | G - BETA - 1 + z; }
  return f >> 31;
}
NI u32 test_low(int i) {
  const u32 *r = (u32 *)W->p + 192, *w = W->w[i]; u32 f = 0; times_c(L + i);
  for (int n = 0; n < 64; n++) {
    u32 a = __sxtb16(r[n]), b = __sxtb16(__ror(r[n], 8));
    if (PARTS > 1) a = __sadd16(a, __sxtb16(W->second[n])), b = __sadd16(b, __sxtb16(__ror(W->second[n], 8)));
    a = __usub16(w[2 * n], a << 4 & 0xfff0fff0); b = __usub16(w[2 * n + 1], b << 4 & 0xfff0fff0);
    f |= __uqsub16(0x10001 * 16 * (2 * BETA + 1), a) | __uqsub16(0x10001 * 16 * (2 * BETA + 1), b);
  }
  return f != 0;
}
// Trial j. Leaves a check sum of the challenge digest in cs. Returns 0 if it succeeds, else the number of the first test that fails, from 1 to 16.
NI u32 trial(u32 j, u32 *cs) {
  for (int i = 0; i < L; i++) mask(W->h[i], L * j + i);
  sp_init(&W->s, SHAKE256); put(W->k.mu, 64);
  for (int i = 0; i < K; i++) commit(i);
  u32 *ct = (u32 *)W->p + 64; s_close(ct, 64); sum(cs, ct, 64);
  if (ball((signed char *)W->second, ct)) return 1;
  lists((signed char *)W->second); u32 first = 0;
  for (int i = 0; i < K + L; i++) {
    u32 f = i < L ? test_z(i) : test_low(i - L);
    if (!FIXED && f) return i + 2;
    first |= i + 2 & -(f & first == 0);
  }
  return first;
}
NI void keep_w1(void) {
  for (int n = 0; n < K * 64; n++) { u32 a = W->w[0][2 * n], b = W->w[0][2 * n + 1]; ((u16 *)W->w1)[n] = a & 15 | (b & 15) << 4 | (a >> 16 & 15) << 8 | (b >> 16 & 15) << 12; }
}
// The signature from the successful trial j, at the start of h. It finds u and the hints from the verifier's equation, and checks the challenge again.
NI u32 finish(u32 j, const u32 *cs) {
  signed char *c = (signed char *)W->second; i32 *p = W->p, *d = (i32 *)W->spare; u32 bad, refuse = 0, count = 0, t[2], ct[16];
  bad = shifted_key(); sum(t, W->t1, sizeof W->t1); bad |= differ(t, W->k.key_sum, 8);
  sp_init(&W->s, SHAKE256); put(W->k.mu, 64); put(W->w1, sizeof W->w1); s_close(ct, 64);
  sum(t, ct, 64); bad |= differ(t, cs, 8) | ball(c, ct);
  for (int n = 0; n < 256; n++) p[n] = c[n] * NTT_R;
  ntt(p);
  for (int i = 0; i < L; i++) for (int n = 0; n < 256; n++) W->h[i][n] = mont((i64)W->h[i][n] * p[n]);
  for (int i = 0; i < L; i++) { mask(p, L * j + i); for (int n = 0; n < 256; n++) W->h[i][n] += p[n]; }
  bad |= ball(c, ct); for (int n = 0; n < 256; n++) p[n] = c[n] * -8192;
  ntt(p); for (int n = 0; n < 256; n++) d[n] = reduce(p[n]);
  u8 *hint = (u8 *)W->t1;   // takes the place of the first row of t1
  for (int i = 0; i < K; i++) {
    const u8 *lo = (u8 *)W->t1[i], *hi = lo + 256, *w1 = (u8 *)W->w1[i];
    for (int n = 0; n < 256; n++) p[n] = lo[n] | (hi[n & 63] >> 2 * (n >> 6) & 3) << 8;
    if (!i) wipe(hint, OMEGA + K);
    ntt(p); row_mul_add(MATRIX + 256 * L * i, W->h[0], d); intt(p);
    for (int n = 0; n < 256; n++) {
      i32 v = lift(p[n]), w = w1[n >> 1] >> 4 * (n & 1) & 15, u = reduce(v - w * 2 * GAMMA2);
      refuse |= U_MAX - u | U_MAX - 1 + u;
      if ((high(v) & 15) != w) { if (count < OMEGA) hint[count] = n; count++; }
    }
    hint[OMEGA + i] = count;
  }
  u32 *o = (u32 *)W->h + 16;
  for (int i = 0; i < L; i++, o += 160) {
    back(p, W->h[i]);
    for (int n = 0; n < 256; n++) { i32 z = reduce(p[n]); refuse |= Z_MAX - z | Z_MAX + z; p[n] = (1 << 19) - z & 0xfffff; }
    pack(o, p, 20);
  }
  copy(o, hint, OMEGA + K); copy(W->h, ct, 64);
  return bad ? HALT : refuse >> 31 | count > OMEGA ? REFUSE_FINAL : 0;
}

static u32 malformed(const struct sign_in *in, const u8 *q) {
#if SCHEME == 3
  u32 rows = q[Q_SEATS]; if (rows < 2 || rows > 3 || q[Q_ROW] >= rows || in->aux_len != Q_WORDS + 32 * rows) return 1;
#else
  if (in->aux_len != Q_MAX) return 1;
#endif
  return q[0] != SCHEME || differ(q + Q_PHI, in->msg, 32);
}
static u32 changed(const u32 *s) { u32 t[2]; sum(t, &W->k, sizeof W->k); return differ(s, t, 8); }
NI u32 prepare(const struct sign_in *in, u32 *s) {
  u8 *q = (u8 *)W->w[1];
  if (in->aux_len > Q_MAX) return REFUSE_FORM;
  wipe(q, Q_MAX); copy(q, in->aux, in->aux_len);
  if (malformed(in, q)) return REFUSE_FORM;
  if (differ(q + 1, in->image, 32)) return REFUSE_BUILD;
  MARK(1); u32 r = setup(in, q); sum(s, &W->k, sizeof W->k);
  if (RUNS > 1) { MARK(2); if (setup(in, q) != r || changed(s)) return HALT; }
  return r;
}
NI u32 sign(const struct sign_in *in) {
  u32 s[2], t[2], u[2], r = prepare(in, s), j = 0; volatile u32 passed = 0, done = 0;   // the loop's state, a second time
  if (r) return r;
  for (;; j++) {
    if (RUNS > 1 && (passed || j != done++)) return HALT;
    if (j == TRIALS) return REFUSE_TRIALS;
    MARK(3); r = trial(j, t);
    if (RUNS > 1) { MARK(4); u32 again = trial(j, u); passed = !again; if (again != r || differ(t, u, 8) || changed(s)) return HALT; }
    OUTCOME(r);
    if (!r) break;
  }
  keep_w1(); MARK(5); r = finish(j, t);
  if (RUNS > 1) {
    sum(t, W->h, SIG); MARK(6);
    if (finish(j, u) != r || changed(s) || !passed || j + 1 != done) return HALT;
    sum(s, W->h, SIG); if (differ(s, t, 8)) return HALT;
  }
  return r;
}
NI void scrub(void) { u32 n = SCRUB; wipe(__builtin_alloca(n), n); }
static u32 known_answer(void);
u32 signer_sign(const struct sign_in *in) {
  OWN_STACK(W->list + TAU + 4 * PARTS);
  u32 r = KAT_IN_SIGN && known_answer() ? HALT : sign(in), *tau = (u32 *)W->h + SIG / 4; copy(tau, W->k.tau, sizeof W->k.tau);
  u8 *rest = (u8 *)tau + sizeof W->k.tau; wipe(rest, (u8 *)(W + 1) - rest); wipe(&W->s, sizeof W->s); scrub(); OWN_STACK(0); MARK(7);
  if (!r) { if (SCHEME == 2) port_send(tau, 32); port_send(W->h, SIG); }
  else if (r != HALT) { port_send(&r, 1); if (r == REFUSE_BUILD) port_send(in->image, 32); }
  wipe(W->h, SIG + 32);
  return r;
}

// t = A s1 + s2: public_key prepares, and public_row(i) leaves row i in p. kappa0 is at w + 64 bytes.
NI void public_key(const u32 *seed) {
  derive(seed, W->w[0]); wipe(W->w, 64); wipe(W->h, sizeof W->h);
  for (int j = 0; j < L; j++) { add_x(W->h[j], j); ntt(W->h[j]); }
}
NI void public_row(int i) { row_of(i); add_x(W->p, L + i); for (int n = 0; n < 256; n++) W->p[n] = lift(reduce(W->p[n])); }
// The key word lk. It uses only the first KEY_ROOM bytes of the work area, and so transforms s1 again for each row.
enum { KEY_ROOM = sizeof(sponge) + 5 * 1024 + 128 * L };
void signer_key(const u32 *seed, u8 *key) {
  u8 *pl = (u8 *)W->h[0], *x = (u8 *)W->h[5]; i32 *p = W->h[3], *t = W->h[4]; u32 rho[16], salt[16]; u8 *b = (u8 *)p;
  F("key"); put(seed, 32); put(PID, 32); f_close(rho, 64); get(salt, 64); get(salt, 64);
  for (int j = 0; j < L; j++) { short_poly(b, rho, j); for (int n = 0; n < 128; n++) x[128 * j + n] = b[n] | b[128 + n] << 4; }
  sponge outer; wipe(pl, 3072); F(SALT_TAG); put(salt, 64); outer = W->s;
  for (int i = 0; i < K; i++) {
    wipe(t, 1024);
    for (int j = 0; j < L; j++) {
      for (int n = 0; n < 128; n++) p[n] = (x[128 * j + n] & 15) - 2, p[128 + n] = (x[128 * j + n] >> 4) - 2;
      ntt(p); for (int n = 0; n < 256; n++) t[n] += mont((i64)p[n] * MATRIX[(256 * i + n) * L + j]);
    }
    for (int n = 0; n < 256; n++) t[n] = reduce(t[n]);
    intt(t); short_poly(b, rho, L + i);
    for (int n = 0; n < 256; n += 4) {
      u32 lo = 0, hi = 0;
      for (int k = 0; k < 4; k++) { i32 v = lift(reduce(t[n + k] + b[n + k] - 2)), h = v + 1023 >> 11; lo |= (h & 255) << 8 * k; hi |= h >> 8 << 8 * k; t[n + k] = SCHEME == 2 ? v : v - (h << 11) + 1023; }
      for (int k = 0; k < 12; k++) *(u32 *)(pl + 256 * k + n) |= ((k < 8 ? lo >> k : hi >> k - 8) & 0x01010101) << i;
    }
    pack((u32 *)t, t, SCHEME == 2 ? 23 : 11); sp_absorb(&outer, t, SCHEME == 2 ? 736 : 352);
  }
  W->s = outer; f_close(salt, 64); h_open(196, LEDGER + 2); b3_update(B3, salt, 64); b3_update(B3, pl, 3072); b3_final(B3, key, 32);
  wipe(salt, 64); wipe(rho, 64); wipe(&outer, sizeof outer); wipe(W, KEY_ROOM); scrub();
}
// The export. With two runs, each part is sent once both have given it the same check sum.
u32 signer_export(const u32 *seed) {
  u32 s[K + 1][2], t[2], r = 0;
  for (int run = 0; run < RUNS; run++) {
    public_key(seed);
    for (int i = 0; i <= K && !r; i++) {
      u32 *o = W->w[0] + 16, n = 64;
      if (i < K) { public_row(i); pack(o = (u32 *)W->p, W->p, 23); n = 736; }
      sum(t, o, n);
      if (run && differ(t, s[i], 8)) r = HALT;
      else if (run == RUNS - 1) port_send(o, n);
      copy(s[i], t, 8);
    }
  }
  wipe(W, sizeof *W); scrub(); return r;
}
// Known answer: a fixed secret and mask go through the hashing and arithmetic of one trial.
static u32 known_answer(void) {
  u32 s[2], t[2]; wipe(W, sizeof *W); derive(W->k.mu, W->w[0]); trial(0, t); times_c(0);
  u32 r = t[0]; sum(s, W->w, sizeof W->w); sum(t, W->p, sizeof W->p); r ^= s[0] ^ t[0];
  wipe(W, sizeof *W); OUTCOME(r); return r == KAT ? 0 : HALT;
}
u32 signer_kat(void) { return KAT_IN_SIGN ? 0 : known_answer(); }
