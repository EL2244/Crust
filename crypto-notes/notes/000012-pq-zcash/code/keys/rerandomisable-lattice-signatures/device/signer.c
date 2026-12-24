// The many-message signer for a Cortex-M4. The formats are those of scheme 4 in ../../../shared/shifted-keys.
//   RUNS  1 computes once, 2 also repeats the setup and the accepted trial (the replay), 3 repeats every trial
// The time of a trial up to the exact test depends only on how many draws the mask discards.
#include <arm_acle.h>
#include "signer.h"
#include "shake.h"
#include "ntt.h"
#include "shifted.h"
#include "../table_full.h"
#include "constants.h"   // MATRIX, PID, LEDGER and KAT, written by build.py
#define NI static __attribute__((noinline))
enum { K = KK, L = LL, P2 = 8383489, CODE = 1464, SIG = 3840 + CODE, REPLY = SIG + 64, TRIALS = 512, R2 = 2365951,   // R2 = 2^64 mod q
  Q_THETA = 1, Q_OB = 65, Q_ROW = 97, Q_KD = 98, Q_M = 130, Q_LEN = 162, SCRUB = 936 };   // SCRUB: bytes of stack below signer_sign that a signature can use
void ntt2(i32 *), intt2(i32 *), row_mul(const i32 *row, i32 *h), row_mul_add(const i32 *row, i32 *h);
void conj_mul(i32 *acc, const i32 *x, const i32 *y), conj_mul2(i32 *acc, const i32 *x, const i32 *y);
i64 moved(const i32 *gamma, const i32 *k, u32 n);

struct keep { short x[K + L][256]; u8 t1[K][2][256]; i32 gamma[256]; u32 mu[16], co[16], tag[16], rv, ie; };   // t1: low and high bytes
struct work {
  i32 h[L + 1][256], p[256], y[256], t[256], a[256], a2[256];   // transforms of y1 and y0; three polynomials in hand; x* y modulo two primes
  struct keep k;
  u8 w1[K][256]; signed char y0[256];
  u32 block[34], at, cells[32][2], count[32];
  sponge s, c;
};
u32 signer_work[sizeof(struct work) / 4]; const u32 signer_work_len = sizeof signer_work, signer_key_len = 32;
#define W ((struct work *)signer_work)
#include "common.h"

NI void load_x(i32 *p, int j) { const i32 *x = (i32 *)W->k.x[j]; for (int n = 0; n < 128; n += 2) { i32 a = x[n], b = x[n + 1]; p[2 * n] = (short)a; p[2 * n + 1] = a >> 16; p[2 * n + 2] = (short)b; p[2 * n + 3] = b >> 16; } }
static inline i32 reduce2(i32 a) { return a - (a + (1 << 22) >> 23) * P2; }
static inline u32 high(u32 a) { return (u64)(a + GAM / 2) * 33587233 >> 40 & 255; }
// a += x_j* y modulo both primes. y is left as its transform; p and t are used up.
NI void add_inner(i32 *y, int j) {
  copy(W->p, y, 1024); ntt2(W->p); load_x(W->t, j); ntt2(W->t); conj_mul2(W->a2, W->t, W->p);
  ntt(y); load_x(W->t, j); ntt(W->t); conj_mul(W->a, W->t, y);
}
// Transforms a and a2 back. inner(n) is then coefficient n over the integers.
NI void close_inner(void) { for (int n = 0; n < 256; n++) W->a[n] = reduce(W->a[n]), W->a2[n] = reduce2(W->a2[n]); intt(W->a); intt2(W->a2); }
static inline i64 inner(int n) {
  i32 a = reduce(W->a[n]); i64 d = (i64)(W->a2[n] - a) * CRT; d = d + (i64)(i32)((u32)d * P2_INV) * P2 >> 32;
  return a + (i64)reduce2(d) * Q;
}
NI void key_row(int i) { for (int n = 0; n < 256; n++) W->p[n] = -DEL * (W->k.t1[i][0][n] | W->k.t1[i][1][n] << 8); ntt(W->p); row_mul_add(MATRIX + 256 * (L + 1) * i, W->h[0]); intt(W->p); }

NI void derive(const u32 *seed, u32 *k0) {
  u32 rho[16]; u8 *out = (u8 *)W->p; F("key"); put(seed, 32); put(PID, 32); f_close(rho, 64); get(k0, 128);
  for (int j = 0; j < K + L; j++) { short_poly(out, rho, j); for (int n = 0; n < 256; n++) W->k.x[j][n] = out[n] - 2; }
  wipe(rho, 64);
}
// Row i of A x1 + x2 + b0 into p, in [0, q) after adding off. h holds the transforms of x1, and ones for b0.
NI void open_rows(void) { for (int j = 0; j < L; j++) { load_x(W->h[j], j); ntt(W->h[j]); } for (int n = 0; n < 256; n++) W->h[L][n] = 1; }
NI void public_row(int i, i32 off) { row_mul(MATRIX + 256 * (L + 1) * i, W->h[0]); intt(W->p); for (int n = 0; n < 256; n++) W->p[n] = lift(reduce(W->p[n] + W->k.x[L + i][n] + off)); }
NI u32 setup(const struct sign_in *in, const u8 *q) {
  struct keep *k = &W->k; u32 *k0 = (u32 *)W->y, *kappa = k0 + 16, *sr = k0 + 32, *kd = k0 + 48, bad = 0, row = q[Q_ROW], nr = 0, ne = 0;
  wipe(k, sizeof *k); derive(in->seed, k0);
  F("sr4"); put(q + Q_THETA, 64); put(PID, 32); put(kappa, 64); put(q + Q_OB, 32); put(&row, 1); f_close(sr, 64);
  F("shift"); put(sr, 64); sp_end(&W->s, PAD_CSHAKE);
  for (u32 n = 0; n < L * 256;) {
    sp_block(&W->s, W->block, 17);
    for (int i = 0; i < 68 && n < L * 256; i++) { u32 b = ((u16 *)W->block)[i], keep = b < 65280; i32 r = (b - ((b >> 7) * 171 >> 9) * NR - NR / 2) * keep; k->x[0][n] += r; nr += r * r; n += keep; }
  }
  open_rows();
  for (int i = 0; i < K; i++) {
    public_row(i, DEL / 2);
    for (int n = 0; n < 256; n++) { u32 u = W->p[n]; i32 e = (u & 511) - 256; bad |= u >= Q / DEL * DEL; k->t1[i][0][n] = u >> 9; k->t1[i][1][n] = u >> 17; k->x[L + i][n] -= e; ne += (2 * e + 1) * (2 * e + 1); }
  }
  bad |= nr < R1L | nr > R1H | ne < R2L | ne > R2H;
  wipe(W->a, 2048);
  for (int j = 0; j < K + L; j++) { load_x(W->h[0], j); add_inner(W->h[0], j); }
  close_inner(); for (int n = 0; n < 256; n++) k->gamma[n] = WT * (i32)inner(n);
  u32 v4 = (k->gamma[0] += WZ) >> SH; u64 rem = 1 << 25, sq = v4 * CEC;
  for (int b = 31; b >= 0; b--) {   // 2^57 / v4 and the root of sq, bit by bit
    rem <<= 1; u32 m = -(rem >= v4); rem -= v4 & m; k->rv |= m & 1u << b;
    u32 z = k->ie | 1u << b; k->ie |= -((u64)z * z <= sq) & 1u << b;
  }
  u32 *pl = (u32 *)W->h; wipe(pl, 2816);
  for (int p = 0; p < 14 * K; p++) { const u32 *t = (u32 *)k->t1[p % K][p / K >> 3]; for (int n = 0; n < 64; n++) pl[64 * (p >> 3) + n] |= (t[n] >> (p / K & 7) & 0x01010101) << (p & 7); }
  key_chain(kd, pl, 22, row); bad |= differ(kd, q + Q_KD, 32);
  u32 tail[2] = {row + (3 << 16), 0};
  sp_init(&W->s, SHAKE256); put(kd, 32); put(PID, 32); put(in->msg, 32); put(tail, 8); s_close(k->mu, 64);
  F("tag"); put(kappa, 128); put(k->mu, 64); f_close(k->tag, 64);
  F("mask-salt"); put(sr, 64); f_close(sr, 64);
  F("coin4"); put(PID, 32); put(k0, 64); put(in->image, 32); put(sr, 64); put(k->mu, 64); put(in->noise, 32); f_close(k->co, 64);
  wipe(k0, 256); return bad ? REFUSE_KEY : 0;
}
#include "sampler.h"
#include "finish.h"

static u32 changed(const u32 *s) { u32 t[2]; sum(t, &W->k, sizeof W->k); return differ(s, t, 8); }
NI u32 prepare(const struct sign_in *in, u32 *s) {
  u8 *q = W->w1[0];
  if (in->aux_len != Q_LEN) return REFUSE_FORM;
  copy(q, in->aux, Q_LEN);
  if (q[0] != 4 || differ(q + Q_M, in->msg, 32)) return REFUSE_FORM;
  MARK(1); u32 r = setup(in, q); sum(s, &W->k, sizeof W->k);
  if (RUNS > 1) { MARK(2); if (setup(in, q) != r || changed(s)) return HALT; }
  return r;
}
// A trial and what follows it. t gets a check sum of the signature, or of the commitment if there is none.
NI u32 attempt(u32 j, u32 *t) { u32 r = trial(j); MARK(5); if (!r) r = finish(); if (r) sum(t, W->w1, sizeof W->w1); else sum(t, W->h, REPLY); return r; }
NI u32 sign(const struct sign_in *in) {
  u32 s[2], t[2], u[2], r = prepare(in, s);
  if (r) return r;
  for (u32 j = 0; j < TRIALS; j++) {
    MARK(3); r = attempt(j, t);
    if (r == OVER) return HALT;
    if (RUNS > 2 || RUNS > 1 && !r) { MARK(4); if (attempt(j, u) != r || differ(t, u, 8) || changed(s)) return HALT; }
    OUTCOME(r);
    if (!r) return 0;
  }
  return REFUSE_TRIALS;
}
NI void scrub(void) { u32 b[SCRUB / 4]; wipe(b, sizeof b); }
u32 signer_sign(const struct sign_in *in) {
  u32 r = sign(in);
  wipe((u8 *)W + REPLY, sizeof *W - REPLY); scrub(); MARK(7);
  if (!r) port_send(W, REPLY); else port_send(&r, 1);
  wipe(W, REPLY);
  return r;
}
// The key word lk. The planes of h take the place of t1 and gamma.
void signer_key(const u32 *seed, u8 *key) {
  u32 *k0 = (u32 *)W->y, salt[16]; u8 *pl = W->k.t1[0][0];
  derive(seed, k0); open_rows(); wipe(pl, 3328); F("salt"); put(k0 + 16, 64);
  for (int i = 0; i < K; i++) {
    public_row(i, 0);
    for (int n = 0; n < 256; n++) { i32 t = W->p[n], h = t + 32 >> 6; for (int b = 0; b < 17; b++) pl[256 * (K * b + i >> 3) + n] |= (h >> b & 1) << (K * b + i & 7); W->p[n] = t - (h << 6) + 32; }
    pack((u32 *)W->p, W->p, 6); put(W->p, 192);
  }
  f_close(salt, 64); h_open(196, LEDGER + 2); b3_update(B3, salt, 64); b3_update(B3, pl, 3328); b3_final(B3, key, 32);
  wipe(salt, 64); wipe(W, sizeof *W); scrub();
}
u32 signer_export(const u32 *seed) {
  u32 *k0 = (u32 *)W->y; derive(seed, k0); open_rows();
  for (int i = 0; i < K; i++) { public_row(i, 0); pack((u32 *)W->p, W->p, 23); port_send(W->p, 736); }
  port_send(k0 + 16, 64); wipe(W, sizeof *W); scrub(); return 0;
}
// Known answer: one trial with the secret 0.
u32 signer_kat(void) {
  u32 s[2]; wipe(W, sizeof *W); W->k.gamma[0] = 640000000; W->k.rv = 3602879701u; W->k.ie = 1557534615; u32 r = trial(0);
  sum(s, W->t, 3072); r ^= s[0]; sum(s, W->w1, sizeof W->w1); r ^= s[0]; wipe(W, sizeof *W); OUTCOME(r); return r == KAT ? 0 : HALT;
}
