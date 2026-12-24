// The device's part of the shift-after-sign signature, for a Cortex-M4: KeyGen with its filter, Tag and Sign. Keys, tags, challenges and replies are those of ../signer.h.
//   RUNS  1 computes once, 2 also repeats the setup and the accepted trial, 3 repeats every trial
// Vectors are kept in blocks of 256 words. At degree 128 a block holds two polynomials a and b as a(X^2) + X b(X^2), so that one transform of length 256 serves both.
#include <arm_acle.h>
#include "signer.h"
#include "shake.h"
#include "ntt.h"
#include "shifted.h"
#include "constants.h"   // the set and its tables, written by build.py
#define NI static __attribute__((noinline))
enum { M1 = L1 * D, M2 = L2 * D, B1 = 5, B2 = 4, P2 = 8383489, STEP = 256 / D, TRIALS = 128 * M, ROOM = 2400,
  Q_RHO = 4, Q_SALT = Q_RHO + LAM, Q_THETA = Q_SALT + 64, Q_OM = Q_THETA + LAM + 34, Q_MSG = Q_OM + 64, Q_LEN = Q_MSG + LAM, SCRUB = 976 };   // SCRUB: bytes of stack below signer_sign that a signature can use
enum { FAILED = 1, GAP };
#if D == 128
typedef short coef;
#define ROW(p) row128##p
#else
typedef i32 coef;
#define ROW(p) row256##p
#endif
void ntt2(i32 *), intt2(i32 *), ROW()(const i32 *row, i32 *h), ROW(_2)(const i32 *row, i32 *h), conj_mul(i32 *acc, const i32 *x, const i32 *y);
const u32 *small_mul(u32 *r, const u32 *lists);
struct keep { u32 x[B1 + B2][32], seed[16], slice[3 * LAM / 4]; };   // x: s + 4, words i and i + 128 of a block in byte i; slice: rho, tau and the sighash
struct work {
  i32 h[B1][256], p[256], a[B2][256];   // transforms, the block in hand, and A y1 mod q
  coef y[B1 + B2][256];
  struct keep k;
  u8 w[M2]; signed char c[D];
  u32 list[KC + 4], block[34], at, cells[2][32][2], count[2][16];
  sponge s, o;
};
u32 signer_work[sizeof(struct work) / 4]; const u32 signer_work_len = sizeof signer_work, signer_key_len = LAM;
#define W ((struct work *)signer_work)
#include "common.h"
#define ASM_MANTISSAS
#include "big.h"
static const big ONE = ONE_, BETA[2] = BETA_, KEEP = KEEP_, RATE = RATE_;
// coordinate u of polynomial j, counted from the start of a part that begins at block b
#define AT(b, j, u) (256 * ((b) + (j) / STEP) + STEP * (u) + (j) % STEP)
static void role(u32 r) { sp_init(&W->s, SHAKE256); put(&r, 1); }
static inline u32 high(u32 v) { u32 j = (2 * v * J + Q) / (2 * Q); return j & -(j != J); }

// a = A y1 mod q, through its values modulo two primes
NI void apply(void) {
  for (int second = 0; second < 2; second++) {
    for (int j = 0; j < B1; j++) { for (int n = 0; n < 256; n++) W->h[j][n] = W->y[j][n]; (second ? ntt2 : ntt)(W->h[j]); }
    for (int i = 0; i < B2; i++) {
      i32 *a = W->a[i], *p = W->p;
      if (!second) { ROW()(MATRIX[0][i], W->h[0]); intt(p); copy(a, p, 1024); continue; }
      ROW(_2)(MATRIX[1][i], W->h[0]); intt2(p);
      for (int n = 0; n < 256; n++) {
        i64 t = (i64)(p[n] - a[n]) * CRT; i32 m = t + (i64)(i32)((u32)t * P2_INV) * P2 >> 32; m -= (m + (1 << 22) >> 23) * P2;   // the sum is a + m NTT_Q
        t = (i64)a[n] * R_Q + (i64)m * RP_Q; m = t + (i64)(i32)((u32)t * Q_INV) * Q >> 32; a[n] = m + (m >> 31 & Q);
      }
    }
  }
}
static inline u32 plus(u32 a, i32 y) { i32 v = a + y; v += v >> 31 & Q; v -= Q; return v + (v >> 31 & Q); }

// X = floor(2^256 (1 - t / (2^32 S))) in nine words, where t = c e. Returns 0 if it is positive.
NI u32 fraction(u32 *x, i64 e, u32 c) {
  u64 lo = (u64)(u32)e * c; i64 hi = (i64)S1 * S1 * S2 * S2 - (e >> 32) * c - (lo >> 32) - ((u32)lo != 0); u32 n[10] = {0}, neg = hi >> 63;
  n[7] = -(u32)lo & ~neg; n[8] = hi & ~neg; n[9] = hi >> 32 & ~neg; u32 bad = !(n[7] | n[8] | n[9]);
  u8 *b = (u8 *)n; u32 r = 0, s = 0;
  for (int i = 39; i >= 0; i--) { u32 v = r << 8 | b[i], q = v / (S1 * S1); r = v - q * (S1 * S1); v = s << 8 | q; q = v / (S2 * S2); s = v - q * (S2 * S2); b[i] = q; }
  copy(x, n, 36); return bad;
}
NI void scale(u32 *x, const u32 *y) {   // x = floor(x y / 2^256)
  u32 r[18] = {0};
  for (int i = 0; i < 9; i++) { u32 c = 0; for (int j = 0; j < 9; j++) { u64 t = (u64)x[j] * y[i] + r[i + j] + c; r[i + j] = t; c = t >> 32; } r[i + 9] = c; }
  copy(x, r + 8, 36);
}
// The key filter on the secret in y. Returns 0 if it passes.
NI u32 filter(void) {
  i32 *g = W->a[0]; u32 x[9], f[9]; wipe(g, 2048);
  for (int j = 0; j < B1 + B2; j++) { for (int n = 0; n < 256; n++) W->p[n] = W->y[j][n]; ntt(W->p); conj_mul(g + 256 * (j >= B1), W->p, W->p); }
  for (int n = 0; n < 512; n++) g[n] = reduce(g[n]);
  intt(g); intt(g + 256);
  u32 *two = (u32 *)W->p; for (int u = 0; u < D / 2; u++) two[u] = reduce(g[STEP * u]) & 0xffff | reduce(g[256 + STEP * u]) << 16;   // the sums of s s* over each part
  i64 g0 = (i64)(two[0] & 0xffff) * (S2 * S2) + (i64)(two[0] >> 16) * (S1 * S1);
  u32 bad = fraction(x, g0 << 16, LAMBDA * KC);
  for (int i = 0; i < 16; i++) scale(x, x);
  for (int a = 1; a < D; a += 2) {
    i64 e1 = 0, e2 = 0;
    for (int u = 1, at = a; u < D / 2; u++, at = at + a & 2 * D - 1) { e1 += (i64)(short)two[u] * COS[at]; e2 += (i64)((i32)two[u] >> 16) * COS[at]; }
    bad |= fraction(f, D / 2 * g0 + 2 * (e1 * (S2 * S2) + e2 * (S1 * S1)), 2 * LAMBDA * VHAT); scale(x, f);
  }
  i64 c = 0; for (int i = 0; i < 9; i++) c = c + x[i] - THR[i] >> 32;
  return bad | c & 1;
}
// s into x, and ak. Leaves t - s2 in a.
NI void keygen(const u32 *seed, const u8 *id, u32 *ak) {
  role('k'); put(seed, 32); put(PID, LAM); put(id, 4); sp_end(&W->s, PAD_SHAKE); wipe(W->y, sizeof W->y);
  do {
    u8 *b = (u8 *)W->h; get(b, (M1 + M2) / 2);
    for (int j = 0; j < L1 + L2; j++) for (int u = 0; u < D; u++) {
      u32 v = b[(D * j + u) / 2] >> 4 * (u & 1); v = (v & 5) + (v >> 1 & 5);
      W->y[0][j < L1 ? AT(0, j, u) : AT(B1, j - L1, u)] = (v & 3) + (v >> 2) - 2;
    }
    OUTCOME(100);
  } while (filter());
  for (int j = 0; j < B1 + B2; j++) for (int n = 0; n < 128; n++) ((u8 *)W->k.x[j])[n] = W->y[j][n] + 4 | W->y[j][128 + n] + 4 << 4;
  apply(); role('K'); put(PID, LAM);
  for (int j = 0; j < L2; j += STEP) {   // 256 coordinates at a time
    for (int n = 0; n < 256; n++) { int at = AT(0, j + n / D, n % D); W->p[n] = plus(W->a[0][at], W->y[B1][at]); }
    pack((u32 *)W->p, W->p, 19); put(W->p, (j + STEP > L2 ? D : 256) * 19 / 8);
  }
  s_close(ak, LAM);
}
NI void setup(const struct sign_in *in, const u8 *q) {
  struct keep *k = &W->k; u32 ak[12], one = 1, *tau = k->slice + LAM / 4;
  keygen(in->seed, q, ak); copy(k->slice, q + Q_RHO, LAM); copy(tau + LAM / 4, q + Q_MSG, LAM);
  role('C'); put(ak, LAM); put(q + Q_OM, 64); s_close(tau, LAM);
  role('G'); put(&one, 1); put(tau, LAM); put(q + Q_THETA, LAM + 34); s_close(tau, LAM);
  role('n'); put(in->seed, 32); put(PID, LAM); put(in->image, 32); put(q, 4); put(ak, LAM); put(q + Q_SALT, 64); put(in->noise, 32); put(k->slice, 3 * LAM); s_close(k->seed, 64);
}
#include "trial.h"

static u32 changed(const u32 *s) { u32 t[2]; sum(t, &W->k, sizeof W->k); return differ(s, t, 8); }
NI u32 attempt(u32 j, u32 *t, u32 *len) { u32 r = trial(j); MARK(5); if (r) sum(t, W->w, sizeof W->w); else *len = reply(), sum(t, W->h, ROOM), t[0] ^= *len; return r; }
NI u32 sign(const struct sign_in *in, u32 *len) {
  u32 s[2], t[2], u[2]; u8 *q = W->w;
  if (in->aux_len != Q_LEN) return REFUSE_FORM;
  copy(q, in->aux, Q_LEN); if (differ(q + Q_MSG, in->msg, 32)) return REFUSE_FORM;
  MARK(1); setup(in, q); sum(s, &W->k, sizeof W->k);
  if (RUNS > 1) { MARK(2); setup(in, q); if (changed(s)) return HALT; }
  for (u32 j = 0; j < TRIALS; j++) {
    MARK(3); u32 r = attempt(j, t, len);
    if (r == GAP) return HALT;
    if (RUNS > 2 || RUNS > 1 && !r) { MARK(4); if (attempt(j, u, len) != r || differ(t, u, 8) || changed(s)) return HALT; }
    OUTCOME(r);
    if (!r) return *len ? 0 : REFUSE_FINAL;
  }
  return REFUSE_TRIALS;
}
NI void scrub(void) { u32 b[SCRUB / 4]; wipe(b, sizeof b); }
u32 signer_sign(const struct sign_in *in) {
  u32 len = 0, r = sign(in, &len);
  wipe((u8 *)W + ROOM, sizeof *W - ROOM); scrub(); MARK(7);
  if (!r) port_send(W, len); else port_send(&r, 1);
  wipe(W, ROOM); return r;
}
void signer_key(const u32 *seed, u8 *key) { u32 id = 0; keygen(seed, (u8 *)&id, (u32 *)key); wipe(W, sizeof *W); scrub(); }
u32 signer_export(const u32 *seed) { return REFUSE_FORM; }
u32 signer_kat(void) { u32 s[2]; wipe(W, sizeof *W); u32 r = trial(0); sum(s, W->w, sizeof W->w); r ^= s[0]; wipe(W, sizeof *W); OUTCOME(r); return r == KAT ? 0 : HALT; }
