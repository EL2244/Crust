// Ring arithmetic for ring.py: negacyclic products in Z_m[X]/(X^n+1), n = 16384,
// computed exactly over the integers through two auxiliary NTT primes, and slots modulo P.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;

static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powmod(u64 a, u64 e, u64 m) { u64 r = 1 % m; a %= m; while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; } return r; }

typedef struct { u64 p; int logn; u64 *w, *ws, *iw, *iws, *psi, *psis, *ipsi, *ipsis; u64 ninv; } plan_t;
static u64 shoup(u64 w, u64 p) { return (u64)(((u128)w << 64) / p); }
static inline u64 mul_shoup(u64 a, u64 w, u64 ws, u64 p) { u64 q = (u64)(((u128)a * ws) >> 64); u64 r = a * w - q * p; return r >= p ? r - p : r; }

// find a primitive 2n-th root: g^((p-1)/2n) for a generator-ish g, checked.
static u64 root2n(u64 p, int logn) {
  u64 two_n = 2ULL << logn;
  for (u64 g = 2; g < 1000; g++) {
    u64 r = powmod(g, (p - 1) / two_n, p);
    if (powmod(r, two_n >> 1, p) == p - 1) return r;
  }
  return 0;
}

plan_t *plan_new(u64 p, int logn, u64 psi) {
  plan_t *pl = calloc(1, sizeof(plan_t)); int n = 1 << logn; pl->p = p; pl->logn = logn;
  if (!psi) psi = root2n(p, logn);
  u64 w = mulmod(psi, psi, p), iw = powmod(w, p - 2, p), ipsi = powmod(psi, p - 2, p);
  pl->w = malloc(8 * n); pl->ws = malloc(8 * n); pl->iw = malloc(8 * n); pl->iws = malloc(8 * n);
  pl->psi = malloc(8 * n); pl->psis = malloc(8 * n); pl->ipsi = malloc(8 * n); pl->ipsis = malloc(8 * n);
  u64 a = 1, b = 1, c = 1, d = 1;
  for (int k = 0; k < n; k++) {
    pl->w[k] = a; pl->ws[k] = shoup(a, p); pl->iw[k] = b; pl->iws[k] = shoup(b, p);
    pl->psi[k] = c; pl->psis[k] = shoup(c, p); pl->ipsi[k] = d; pl->ipsis[k] = shoup(d, p);
    a = mulmod(a, w, p); b = mulmod(b, iw, p); c = mulmod(c, psi, p); d = mulmod(d, ipsi, p);
  }
  pl->ninv = powmod(n, p - 2, p);
  return pl;
}

static void bitrev(u64 *a, int logn) {
  int n = 1 << logn;
  for (int i = 1, j = 0; i < n; i++) { int bit = n >> 1; for (; j & bit; bit >>= 1) j ^= bit; j ^= bit; if (i < j) { u64 t = a[i]; a[i] = a[j]; a[j] = t; } }
}

// cyclic DFT with root table tw (powers of w), natural order in and out
static void dft(u64 *a, int logn, const u64 *tw, const u64 *tws, u64 p) {
  int n = 1 << logn; bitrev(a, logn);
  for (int len = 2; len <= n; len <<= 1) {
    int half = len >> 1, step = n / len;
    for (int i = 0; i < n; i += len)
      for (int j = 0; j < half; j++) {
        u64 u = a[i + j], v = mul_shoup(a[i + j + half], tw[j * step], tws[j * step], p);
        u64 s = u + v; a[i + j] = s >= p ? s - p : s;
        a[i + j + half] = u >= v ? u - v : u + p - v;
      }
  }
}

// values at psi^(2i+1), natural order; a is reduced mod p
void ntt_fwd(plan_t *pl, u64 *a) {
  int n = 1 << pl->logn;
  for (int k = 0; k < n; k++) a[k] = mul_shoup(a[k], pl->psi[k], pl->psis[k], pl->p);
  dft(a, pl->logn, pl->w, pl->ws, pl->p);
}
// inverse, with the factor 1/n when scale != 0
void ntt_inv(plan_t *pl, u64 *a, int scale) {
  int n = 1 << pl->logn;
  dft(a, pl->logn, pl->iw, pl->iws, pl->p);
  for (int k = 0; k < n; k++) { a[k] = mul_shoup(a[k], pl->ipsi[k], pl->ipsis[k], pl->p); if (scale) a[k] = mulmod(a[k], pl->ninv, pl->p); }
}

static plan_t *auxs[20][2]; static plan_t *aux[2]; static u64 auxp[2] = {0, 0}; static u64 aux_inv01;
static void aux_init(int logn) {
  if (auxs[logn][0]) { aux[0] = auxs[logn][0]; aux[1] = auxs[logn][1]; auxp[0] = aux[0]->p; auxp[1] = aux[1]->p; aux_inv01 = powmod(auxp[0] % auxp[1], auxp[1] - 2, auxp[1]); return; }
  // two primes just below 2^62 with 2^(logn+1) | p - 1
  u64 step = 2ULL << logn; int found = 0;
  for (u64 c = ((1ULL << 62) / step) * step + 1; found < 2; c -= step) {
    // Miller-Rabin, deterministic for 64-bit
    u64 d = c - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    static const u64 bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    int prime = 1;
    for (int b = 0; b < 12 && prime; b++) {
      u64 x = powmod(bases[b], d, c);
      if (x == 1 || x == c - 1) continue;
      int ok = 0; for (int r = 1; r < s; r++) { x = mulmod(x, x, c); if (x == c - 1) { ok = 1; break; } }
      if (!ok) prime = 0;
    }
    if (prime) { auxp[found] = c; aux[found] = plan_new(c, logn, 0); auxs[logn][found] = aux[found]; found++; }
  }
  aux_inv01 = powmod(auxp[0] % auxp[1], auxp[1] - 2, auxp[1]);
}

// out = a * b in Z_m[X]/(X^n + 1); inputs reduced mod m, m < 2^54. cnt products at once (a, b, out are cnt*n).
void polymul_mod(const u64 *a, const u64 *b, u64 *out, u64 m, int logn, int cnt) {
  aux_init(logn); int n = 1 << logn;
  u64 *x0 = malloc(8 * n), *y0 = malloc(8 * n), *x1 = malloc(8 * n), *y1 = malloc(8 * n);
  for (int c = 0; c < cnt; c++) {
    const u64 *A = a + (size_t)c * n, *B = b + (size_t)c * n; u64 *O = out + (size_t)c * n;
    for (int k = 0; k < n; k++) { x0[k] = A[k] % auxp[0]; y0[k] = B[k] % auxp[0]; x1[k] = A[k] % auxp[1]; y1[k] = B[k] % auxp[1]; }
    ntt_fwd(aux[0], x0); ntt_fwd(aux[0], y0); ntt_fwd(aux[1], x1); ntt_fwd(aux[1], y1);
    for (int k = 0; k < n; k++) { x0[k] = mulmod(x0[k], y0[k], auxp[0]); x1[k] = mulmod(x1[k], y1[k], auxp[1]); }
    ntt_inv(aux[0], x0, 1); ntt_inv(aux[1], x1, 1);
    // the exact value v in [-M/2, M/2) for M = p0 p1, where v is the negacyclic sum of products of values in [0, m)
    // v lies in (-n m^2, n m^2). With n <= 2^14 and m < 2^54 this is below 2^122, and M/2 is near 2^123.
    u128 M = (u128)auxp[0] * auxp[1];
    for (int k = 0; k < n; k++) {
      u64 r0 = x0[k], r1 = x1[k];
      u64 t = mulmod((r1 + auxp[1] - r0 % auxp[1]) % auxp[1], aux_inv01, auxp[1]);
      u128 v = (u128)r0 + (u128)auxp[0] * t;          // in [0, M)
      if (v >= M / 2) { u128 neg = M - v; u64 r = (u64)(neg % m); O[k] = r ? m - r : 0; }
      else O[k] = (u64)(v % m);
    }
  }
  free(x0); free(y0); free(x1); free(y1);
}

// exact integer negacyclic product with values |a|,|b| given as signed int64, result as 128-bit signed (lo, hi) pairs
void polymul_exact(const int64_t *a, const int64_t *b, int64_t *out_lo_hi, int logn) {
  aux_init(logn); int n = 1 << logn;
  u64 *x0 = malloc(8 * n), *y0 = malloc(8 * n), *x1 = malloc(8 * n), *y1 = malloc(8 * n);
  for (int k = 0; k < n; k++) {
    x0[k] = a[k] >= 0 ? (u64)a[k] % auxp[0] : auxp[0] - (u64)(-a[k]) % auxp[0]; if (x0[k] == auxp[0]) x0[k] = 0;
    y0[k] = b[k] >= 0 ? (u64)b[k] % auxp[0] : auxp[0] - (u64)(-b[k]) % auxp[0]; if (y0[k] == auxp[0]) y0[k] = 0;
    x1[k] = a[k] >= 0 ? (u64)a[k] % auxp[1] : auxp[1] - (u64)(-a[k]) % auxp[1]; if (x1[k] == auxp[1]) x1[k] = 0;
    y1[k] = b[k] >= 0 ? (u64)b[k] % auxp[1] : auxp[1] - (u64)(-b[k]) % auxp[1]; if (y1[k] == auxp[1]) y1[k] = 0;
  }
  ntt_fwd(aux[0], x0); ntt_fwd(aux[0], y0); ntt_fwd(aux[1], x1); ntt_fwd(aux[1], y1);
  for (int k = 0; k < n; k++) { x0[k] = mulmod(x0[k], y0[k], auxp[0]); x1[k] = mulmod(x1[k], y1[k], auxp[1]); }
  ntt_inv(aux[0], x0, 1); ntt_inv(aux[1], x1, 1);
  u128 M = (u128)auxp[0] * auxp[1];
  for (int k = 0; k < n; k++) {
    u64 r0 = x0[k], r1 = x1[k];
    u64 t = mulmod((r1 + auxp[1] - r0 % auxp[1]) % auxp[1], aux_inv01, auxp[1]);
    u128 v = (u128)r0 + (u128)auxp[0] * t;
    __int128 s = v >= M / 2 ? -(__int128)(M - v) : (__int128)v;
    out_lo_hi[2 * k] = (int64_t)(u64)s; out_lo_hi[2 * k + 1] = (int64_t)(s >> 64);
  }
  free(x0); free(y0); free(x1); free(y1);
}

// slots modulo P: forward (values at rt^(2i+1)) and the unscaled inverse, for cnt vectors
static plan_t *pplan = 0; static u64 pp = 0; static int plog = -1;
void slots_init(u64 p, int logn, u64 rt) { pplan = plan_new(p, logn, rt); pp = p; plog = logn; }
void slots_fwd(u64 *a, int cnt) { int n = 1 << plog; for (int c = 0; c < cnt; c++) ntt_fwd(pplan, a + (size_t)c * n); }
void slots_inv_unscaled(u64 *a, int cnt) { int n = 1 << plog; for (int c = 0; c < cnt; c++) ntt_inv(pplan, a + (size_t)c * n, 0); }

// forward transforms of signed vectors under both auxiliary primes: out is cnt * 2 * n
void fwd_many(const int64_t *a, u64 *out, int logn, int cnt) {
  aux_init(logn); int n = 1 << logn;
  for (int c = 0; c < cnt; c++) for (int t = 0; t < 2; t++) {
    u64 *o = out + ((size_t)c * 2 + t) * n; const int64_t *x = a + (size_t)c * n;
    for (int k = 0; k < n; k++) o[k] = x[k] >= 0 ? (u64)x[k] : auxp[t] - (u64)(-x[k]);
    ntt_fwd(aux[t], o);
  }
}
// out = sum of A[c] * B[c] modulo m; the exact sum must lie within half the product of the auxiliary primes
void dot_inv(const u64 *A, const u64 *B, u64 *out, u64 m, int logn, int cnt) {
  aux_init(logn); int n = 1 << logn;
  u64 *x[2] = {malloc(8 * n), malloc(8 * n)}; u128 *acc = malloc(16 * n);
  for (int t = 0; t < 2; t++) {
    memset(acc, 0, 16 * n);
    for (int c = 0; c < cnt; c++) {
      const u64 *a = A + ((size_t)c * 2 + t) * n, *b = B + ((size_t)c * 2 + t) * n;
      for (int k = 0; k < n; k++) acc[k] += (u128)a[k] * b[k];
      if (c % 14 == 13) for (int k = 0; k < n; k++) acc[k] %= auxp[t];
    }
    for (int k = 0; k < n; k++) x[t][k] = (u64)(acc[k] % auxp[t]);
    ntt_inv(aux[t], x[t], 1);
  }
  u128 M = (u128)auxp[0] * auxp[1];
  for (int k = 0; k < n; k++) {
    u64 t = mulmod((x[1][k] + auxp[1] - x[0][k] % auxp[1]) % auxp[1], aux_inv01, auxp[1]);
    u128 v = (u128)x[0][k] + (u128)auxp[0] * t;
    if (v >= M / 2) { u64 r = (u64)((M - v) % m); out[k] = r ? m - r : 0; } else out[k] = (u64)(v % m);
  }
  free(x[0]); free(x[1]); free(acc);
}
