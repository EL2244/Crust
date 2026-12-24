// ML-DSA (FIPS 204) for a device that keeps only a seed. Include once; link shake.c, ntt_asm.s, mac_asm.s, sparse_asm.s and device.c of ../device-kit.
//   SET     44, 65 or 87
//   MATRIX  0: expanded from rho at each use   1: one shared matrix in flash (matrix.h)   2: expanded once into RAM
//   KEEP_T  1: t1 and t0 stay in RAM           0: computed again, a row at a time
//   KEEP_S  1: s1 and s2 stay in RAM           0: expanded at each use
// Vectors are held at three bytes a coefficient in x->w, where the signature also ends up.
#include "device.h"
#include "shake.h"
#include "ntt.h"
#include "mac.h"
#include "sparse.h"
#ifndef MATRIX
#define MATRIX 0
#endif
#ifndef KEEP_T
#define KEEP_T 1
#endif
#ifndef KEEP_S
#define KEEP_S 0
#endif
#define Q NTT_Q
#define K (SET / 10)
#define L (SET % 10)
#define ETA (SET == 65 ? 4 : 2)
#define TAU (SET == 44 ? 39 : SET == 65 ? 49 : 60)
#define OMEGA (SET == 44 ? 80 : SET == 65 ? 55 : 75)
#define CT (SET == 44 ? 32 : SET == 65 ? 48 : 64)
#define ZBITS (SET == 44 ? 18 : 20)
#define WBITS (SET == 44 ? 6 : 4)
#define G1 (1 << (ZBITS - 1))
#define G2 ((Q - 1) / (SET == 44 ? 88 : 32))
#define BETA (TAU * ETA)
#define ZB (32 * ZBITS)
#define PK_BYTES (32 + 320 * K)
#define SIG_BYTES (CT + L * ZB + OMEGA + K)
#define MAX(a, b) ((a) > (b) ? (a) : (b))
#define NI static __attribute__((noinline))
typedef u32 __attribute__((aligned(1), may_alias)) u32u;

typedef struct {
  u8 w[MAX(MAX(768 * K, CT + L * ZB + 768), 768 * L + 528) + 4];
  i32 p[256];
#if KEEP_T
  u8 t1[320 * K], t0[416 * K];
#else
  i32 acc[256];
#endif
#if KEEP_S
  u32 s[32 * (K + L)];
#endif
#if MATRIX == 2
  u8 a[768 * K * L + 4];
#endif
  sponge g, h; u32 block[43];
  u8 rho[32], rhos[64], key[32], tr[64], mu[64], rhoy[64], ct[64], hint[OMEGA + K];
  u16 c[TAU];
} mldsa;
#if MATRIX == 1
#include "matrix.h"   // shared_rho[32], shared_a[]: the entries in [0, q), three bytes each, row by row
#define STORED(i, j) (shared_a + 768 * ((i) * L + (j)))
#elif MATRIX == 2
#define STORED(i, j) (x->a + 768 * ((i) * L + (j)))
#endif

static inline i32 get24(const u8 *w, int n) { return (i32)(*(const u32u *)(w + 3 * n) << 8) >> 8; }
static inline void put24(u8 *w, int n, i32 v) { u32u *q = (u32u *)(w + 3 * n); *q = (*q & 0xff000000) | (v & 0xffffff); }
static inline u32 over(i32 a, i32 bound) { i32 m = a >> 31; return bound - 1 - ((a ^ m) - m); }   // top bit set if |a| >= bound
NI void pack(u8 *o, const i32 *p, int bits) {   // may run in place
  u32 a = 0; int c = 0;
  for (int n = 0; n < 256; n++) { u32 v = p[n]; a |= v << c; c += bits; if (c >= 32) { *(u32u *)o = a; o += 4; c -= 32; a = c ? v >> (bits - c) : 0; } }
}
static inline i32 field(const u8 *in, int n, int bits) { u32 b = n * bits; return *(const u32u *)(in + b / 8) >> b % 8 & ((1 << bits) - 1); }
// Decompose, for a in [0, q), as in note 000003: the floor of (a + G2 - 1) / (2 G2), except that the top value maps to 0.
// Multiplication by ceil(2^48 / (2 G2)) gives the exact quotient below 2^24.
static inline i32 high(i32 a, i32 *low) {
  i32 h = (unsigned long long)(u32)(a + G2 - 1) * (u32)((1ULL << 48) / (2 * G2) + 1) >> 48, top = ((Q - 1) / (2 * G2) - 1 - h) >> 31;
  *low = a - h * 2 * G2 + top; return h & ~top;
}

// The product of entry (i, j) of the matrix with a transformed polynomial is added to a row.
typedef u32 kernel(void *sum, const void *v, const u8 *a, u32 range);
static void times(mldsa *x, int i, int j, kernel *f, void *sum, const void *v) {
#if MATRIX
  f(sum, v, STORED(i, j), MAC_RANGE(0, 256));
#else
  sp_seed(&x->g, SHAKE128, x->rho, 32, j | i << 8);
  for (u32 n = 0; n < 256;) { sp_block(&x->g, x->block, 21); n = f(sum, v, (u8 *)x->block, MAC_RANGE(n, 56)); }
#endif
}
NI void entry(mldsa *x, int i, int j, i32 *o) {   // RejNTTPoly
  sp_seed(&x->g, SHAKE128, x->rho, 32, j | i << 8);
  for (int n = 0; n < 256;) {
    sp_block(&x->g, x->block, 21);
    for (int c = 0; c < 168 && n < 256; c += 3) { i32 a = *(u32u *)((u8 *)x->block + c) & 0x7fffff; if (a < Q) o[n++] = a; }
  }
}
// o[n] = eta + s_j[n], where s = (s1, s2)
NI void expand_s(mldsa *x, u8 *o, int j) {
  sp_seed(&x->g, SHAKE256, x->rhos, 64, j);
  for (int n = 0; n < 256;) {
    sp_block(&x->g, x->block, 17);
    for (int c = 0; c < 272 && n < 256; c++) {
      u32 t = ((u8 *)x->block)[c / 2] >> 4 * (c & 1) & 15;
      if (ETA == 2) { if (t < 15) o[n++] = 4 - t + 5 * (13 * t >> 6); } else if (t < 9) o[n++] = 8 - t;
    }
  }
}
static void secret(mldsa *x, u8 *o, int j) {
#if KEEP_S
  for (int i = 0; i < 32; i++) { u32 v = x->s[32 * j + i]; ((u32 *)o)[i] = v & 0x0f0f0f0f; ((u32 *)o)[i + 32] = v >> 4 & 0x0f0f0f0f; }
#else
  expand_s(x, o, j);
#endif
}
NI void secret_poly(mldsa *x, i32 *p, int j) { u8 *b = (u8 *)p; secret(x, b, j); for (int n = 255; n >= 0; n--) p[n] = b[n] - ETA; }
// Products with the challenge. For s, a table eta+s, eta-s, eta+s of bytes turns both the sign and the wrap into an offset, and four sums share a word.
NI void table_s(mldsa *x, u32 *t, int j) { secret(x, (u8 *)t, j); for (int i = 0; i < 64; i++) { t[i + 64] = 0x02020202 * ETA - t[i]; t[i + 128] = t[i]; } }
NI void times_s(const mldsa *x, const u8 *t, u16 *o) {   // o[n] = beta + (c s)[n] for 32 places from t
  enum { RUN = 255 / (2 * ETA) };
  for (int i = 0; i < TAU;) {
    u32 a[8]; int first = !i, n = TAU - i < RUN ? TAU - i : RUN;
    sparse_bytes(a, t, x->c + i, n); i += n;
    for (int k = 0; k < 8; k++) {
      u32 lo = (a[k] & 0xff) | (a[k] & 0xff00) << 8, hi = (a[k] >> 16 & 0xff) | (a[k] >> 24) << 16, *d = (u32 *)o + 2 * k;
      if (first) { d[0] = lo; d[1] = hi; } else { d[0] += lo; d[1] += hi; }
    }
  }
}
// For t0 and t1, the table has the 256 coefficients in 16 bits, after the negatives of the last eight.
static void close_table(short *t) { for (int n = 0; n < 8; n++) t[n] = -t[256 + n]; }
NI void challenge(mldsa *x) {   // SampleInBall
  signed char *c = (signed char *)x->p; u8 s[8], j;
  sp_init(&x->g, SHAKE256); sp_absorb(&x->g, x->ct, CT); sp_end(&x->g, PAD_SHAKE); sp_squeeze(&x->g, s, 8); wipe(c, 256);
  for (int i = 256 - TAU, t = 0; i < 256; i++, t++) { do sp_squeeze(&x->g, &j, 1); while (j > i); c[i] = c[j]; c[j] = 1 - 2 * (s[t / 8] >> t % 8 & 1); }
  for (int n = 0, m = 0; n < 256; n++) if (c[n]) x->c[m++] = SPARSE_TERM(n, c[n] < 0);
}
NI void mask(mldsa *x, u32 nonce) {   // ExpandMask, one polynomial into p
  u8 *b = (u8 *)x->p + 1024 - ZB; sp_seed(&x->g, SHAKE256, x->rhoy, 64, nonce); sp_squeeze(&x->g, b, ZB);
  for (int n = 0; n < 255; n++) x->p[n] = G1 - field(b, n, ZBITS);
  x->p[255] = G1 - (*(u32u *)(b + ZB - 4) >> (32 - ZBITS));
}
NI void column(mldsa *x, int j) { ntt(x->p); for (int i = 0; i < K; i++) times(x, i, j, mac_into24, x->w + 768 * i, x->p); }
NI void row(mldsa *x, int i) { for (int n = 0; n < 256; n++) x->p[n] = get24(x->w + 768 * i, n); intt(x->p); }
static inline i32 round13(i32 t, i32 *t0) { i32 h = (t + 4095) >> 13; *t0 = t - (h << 13); return h; }
NI void add_s2(mldsa *x, i32 *t, u8 *b, int i) { secret(x, b, L + i); for (int n = 0; n < 256; n++) t[n] = lift(reduce(t[n] + b[n] - ETA)); }

#if !KEEP_T
NI void t_row(mldsa *x, int i) {   // row i of t into acc; uses p
  wipe(x->acc, 1024);
  for (int j = 0; j < L; j++) { secret_poly(x, x->p, j); ntt(x->p); times(x, i, j, mac_32, x->acc, x->p); }
  for (int n = 0; n < 256; n++) x->acc[n] = reduce(x->acc[n]);
  intt(x->acc); add_s2(x, x->acc, (u8 *)x->p, i);
}
#endif
NI const u8 *t1_row(mldsa *x, int i) {   // 320 bytes of the public key
#if KEEP_T
  return x->t1 + 320 * i;
#else
  i32 lo; t_row(x, i); for (int n = 0; n < 256; n++) x->acc[n] = round13(x->acc[n], &lo);
  pack((u8 *)x->acc, x->acc, 10); return (u8 *)x->acc;
#endif
}
NI void t0_table(mldsa *x, short *t, int i) {
#if KEEP_T
  for (int n = 0; n < 256; n++) t[8 + n] = 4096 - field(x->t0 + 416 * i, n, 13);
#else
  i32 lo; t_row(x, i); for (int n = 0; n < 256; n++) { round13(x->acc[n], &lo); t[8 + n] = lo; }
#endif
  close_table(t);
}

// The seeds of KeyGen_internal, and what is kept of their expansion.
NI void ml_seeds(mldsa *x, const void *xi) {
  static const u8 kl[2] = {K, L};
  sp_init(&x->g, SHAKE256); sp_absorb(&x->g, xi, 32); sp_absorb(&x->g, kl, 2); sp_end(&x->g, PAD_SHAKE); sp_squeeze(&x->g, x->rho, 128);
#if MATRIX == 1
  copy(x->rho, shared_rho, 32);
#elif MATRIX == 2
  for (int i = 0; i < K * L; i++) { entry(x, i / L, i % L, x->p); pack(x->a + 768 * i, x->p, 24); }
#endif
#if KEEP_S
  for (int j = 0; j < K + L; j++) { u32 *b = (u32 *)x->p; expand_s(x, (u8 *)b, j); for (int i = 0; i < 32; i++) x->s[32 * j + i] = b[i] | b[i + 32] << 4; }
#endif
}
// KeyGen_internal. Leaves tr, and t if it is kept.
NI void ml_keygen(mldsa *x, const void *xi) {
  u8 *b = x->w; ml_seeds(x, xi); wipe(x->w, 768 * K);
  for (int j = 0; j < L; j++) { secret_poly(x, x->p, j); column(x, j); }
  sp_init(&x->h, SHAKE256); sp_absorb(&x->h, x->rho, 32);
  for (int i = 0; i < K; i++, b += 768) {
    row(x, i); add_s2(x, x->p, b, i);
    for (int n = 0; n < 256; n++) { i32 lo; x->p[n] = round13(x->p[n], &lo); ((short *)b)[n] = 4096 - lo; }
    pack((u8 *)x->p, x->p, 10); sp_absorb(&x->h, x->p, 320);
#if KEEP_T
    copy(x->t1 + 320 * i, x->p, 320);
    for (int n = 0; n < 256; n++) x->p[n] = ((short *)b)[n];
    pack(x->t0 + 416 * i, x->p, 13);
#endif
  }
  sp_end(&x->h, PAD_SHAKE); sp_squeeze(&x->h, x->tr, 64);
}
// mu for pure mode, with nc at most 255
NI void ml_message(mldsa *x, const void *ctx, u32 nc, const void *m, u32 n) {
  u8 pre[2] = {0, nc};
  sp_init(&x->h, SHAKE256); sp_absorb(&x->h, x->tr, 64); sp_absorb(&x->h, pre, 2); sp_absorb(&x->h, ctx, nc); sp_absorb(&x->h, m, n);
  sp_end(&x->h, PAD_SHAKE); sp_squeeze(&x->h, x->mu, 64);
}
NI void ml_hedge(mldsa *x, const void *rnd) {
  sp_init(&x->h, SHAKE256); sp_absorb(&x->h, x->key, 32); sp_absorb(&x->h, rnd, 32); sp_absorb(&x->h, x->mu, 64);
  sp_end(&x->h, PAD_SHAKE); sp_squeeze(&x->h, x->rhoy, 64);
}
static void absorb_w1(mldsa *x) { pack((u8 *)x->p, x->p, WBITS); sp_absorb(&x->h, x->p, 32 * WBITS); }
NI u32 z_rows(mldsa *x, u32 kappa, u32 *t, int store) {   // 0 if z is in range
  u16 c[32] __attribute__((aligned(4)));
  for (int j = 0; j < L; j++) {
    u32 bad = 0; table_s(x, t, j); mask(x, kappa + j);
    for (int b = 0; b < 256; b += 32) {
      times_s(x, (u8 *)t + b, c);
      for (int n = 0; n < 32; n++) { i32 z = x->p[b + n] + c[n] - BETA; bad |= over(z, G1 - BETA); x->p[b + n] = G1 - z; }
    }
    if (bad >> 31) return 1;
    if (store) pack(x->w + CT + ZB * j, x->p, ZBITS);
  }
  return 0;
}
// One pass through the loop of Sign_internal. Returns 1 with the signature in w, or 0.
NI u32 ml_attempt(mldsa *x, u32 kappa) {
  u16 c[32] __attribute__((aligned(4))); u32 count = 0;
  wipe(x->w, 768 * K);
  for (int j = 0; j < L; j++) { mask(x, kappa + j); column(x, j); }
  sp_init(&x->h, SHAKE256); sp_absorb(&x->h, x->mu, 64);
  for (int i = 0; i < K; i++) {
    row(x, i);
    for (int n = 0; n < 256; n++) { i32 v = lift(x->p[n]), lo; put24(x->w + 768 * i, n, v); x->p[n] = high(v, &lo); }
    absorb_w1(x);
  }
  sp_end(&x->h, PAD_SHAKE); sp_squeeze(&x->h, x->ct, CT); challenge(x);
  for (int i = 0; i < K; i++) {   // w becomes w - c s2
    u32 bad = 0; u8 *w = x->w + 768 * i; table_s(x, (u32 *)x->p, L + i);
    for (int b = 0; b < 256; b += 32) {
      times_s(x, (u8 *)x->p + b, c);
      for (int n = 0; n < 32; n++) {
        i32 lo, r = lift(get24(w, b + n) + BETA - c[n]); r = lift(r - Q);
        put24(w, b + n, r); high(r, &lo); bad |= over(lo, G2 - BETA);
      }
    }
    if (bad >> 31) return 0;
  }
#if !KEEP_T
  if (z_rows(x, kappa, (u32 *)x->acc, 0)) return 0;   // t0 is dear here, so z is tested first
#endif
  wipe(x->hint, OMEGA + K);
  for (int i = 0; i < K; i++) {
    u32 bad = 0; t0_table(x, (short *)x->p, i);
    for (int b = 0; b < 256; b += 8) {
      i32 u[8]; sparse_shorts(u, (short *)x->p, x->c, TAU, b);
      for (int n = 0; n < 8; n++) {
        i32 lo, r = get24(x->w + 768 * i, b + n); bad |= over(u[n], G2);
        if (high(r, &lo) != high(lift(lift(r + u[n]) - Q), &lo)) { if (count == OMEGA) return 0; x->hint[count++] = b + n; }
      }
    }
    if (bad >> 31) return 0;
    x->hint[OMEGA + i] = count;
  }
  if (z_rows(x, kappa, (u32 *)(x->w + CT + L * ZB), 1)) return 0;
  copy(x->w, x->ct, CT); copy(x->w + CT + L * ZB, x->hint, OMEGA + K); return 1;
}
// Sign_internal after ml_message and ml_hedge. Returns the number of attempts, or 0 after 814 (Appendix C of FIPS 204).
NI u32 ml_sign(mldsa *x) { for (u32 n = 0; n < 814; n++) if (ml_attempt(x, n * L)) return n + 1; return 0; }
// Verify_internal of the signature in w, which it overwrites, under rho and t1. It also hashes the key and compares with the tr in mu. 0 if valid.
NI u32 ml_verify(mldsa *x) {
  sponge k; short *t = (short *)(x->w + 768 * L); u32 bad = 0, at = 0; u8 d[64];
  copy(x->ct, x->w, CT); copy(x->hint, x->w + CT + L * ZB, OMEGA + K);
  for (int i = 0; i < K; i++) {   // HintBitUnpack
    u32 e = x->hint[OMEGA + i]; if (e < at || e > OMEGA) return 1;
    for (u32 f = at; at < e; at++) if (at > f && x->hint[at - 1] >= x->hint[at]) return 1;
  }
  for (; at < OMEGA; at++) if (x->hint[at]) return 1;
  for (int j = L - 1; j >= 0; j--) {
    for (int n = 0; n < 256; n++) { x->p[n] = G1 - field(x->w + CT + ZB * j, n, ZBITS); bad |= over(x->p[n], G1 - BETA); }
    ntt(x->p); for (int n = 0; n < 256; n++) put24(x->w + 768 * j, n, reduce(x->p[n]));
  }
  if (bad >> 31) return 2;
  challenge(x); at = 0;
  sp_init(&k, SHAKE256); sp_absorb(&k, x->rho, 32); sp_init(&x->h, SHAKE256); sp_absorb(&x->h, x->mu, 64);
  for (int i = 0; i < K; i++) {
    const u8 *t1 = t1_row(x, i); sp_absorb(&k, t1, 320);
    for (int n = 0; n < 256; n++) t[8 + n] = field(t1, n, 10);
    close_table(t); wipe(x->p, 1024);
    for (int j = 0; j < L; j++) times(x, i, j, mac_from24, x->p, x->w + 768 * j);
    for (int n = 0; n < 256; n++) x->p[n] = reduce(x->p[n]);
    intt(x->p);
    for (int b = 0; b < 256; b += 8) {
      i32 u[8]; sparse_shorts(u, t, x->c, TAU, b);
      for (int n = 0; n < 8; n++) {
        i32 lo, h = high(lift(reduce(x->p[b + n] - u[n] * 8192)), &lo);
        if (at < x->hint[OMEGA + i] && x->hint[at] == b + n) { enum { M = (Q - 1) / (2 * G2) }; at++; h = (h + (lo > 0 ? 1 : M - 1)) % M; }   // UseHint
        x->p[b + n] = h;
      }
    }
    absorb_w1(x);
  }
  sp_end(&k, PAD_SHAKE); sp_squeeze(&k, d, 64); bad = differ(d, x->tr, 64);
  sp_end(&x->h, PAD_SHAKE); sp_squeeze(&x->h, d, CT); return (bad | differ(d, x->ct, CT)) ? 3 : 0;
}
