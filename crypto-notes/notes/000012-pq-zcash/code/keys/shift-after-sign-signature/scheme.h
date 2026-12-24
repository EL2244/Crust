// Parameters, tests on keys and randomisers, coders.
#include "arith.h"
typedef struct { const char *name; int d, l1, l2, k, lam, q, s1, s2, r1, r2, JT, J, M, gam, B, Bs, lgd, pad, grp, gbits, lastbits; } set;
static const set SETS[3] = {
  {"I", 128, 9, 7, 31, 32, 319733, 793, 913, 67, 121, 1552, 102, 18, 30, 57750, 5415, 66, 1858, 5, 53, 11},
  {"II", 128, 9, 8, 31, 32, 288733, 1201, 1431, 133, 193, 891, 70, 16, 58, 91550, 9475, 131, 1993, 5, 49, 40},
  {"III", 256, 5, 4, 60, 48, 464413, 1659, 2213, 86, 214, 1290, 56, 16, 60, 146000, 10925, 131, 2233, 3, 31, 11}};
enum { MX = 2304, NX = 1024, BUF = 4096, CZ = 4, CH = 128, SC = 24 };
static set S; static int m1, n, m, q, cbytes, kbytes;
static u64 AH[8][9][256]; static i32 bb[NX], COS[512], *GRID; static u8 pid[48];
static gauss Y1[2], Y2[2], G1, G2; static double *LN, *W2, pN;
static mpz_t THR, BIN[257][62], CSIZE; static i64 vhat;
typedef struct { i32 c[256]; int pos[60]; } chal;
typedef struct { int lo, ns; u32 cum[CH][256]; } table;
typedef struct { table z, h; } coder; static coder CS, CR;

static inline i32 mq(i64 x) { x %= q; return x < 0 ? x + q : x; }
static inline i32 cen(i32 x, i32 M) { return x > M / 2 ? x - M : x; }
static inline i32 hi(i32 w) { u32 j = (2u * w * S.J + q) / (2u * q); return j == (u32)S.J ? 0 : j; }
static inline int hctx(i32 w) { return (u32)((2u * w * S.J + q) % (2u * q)) * CH / (2u * q); }
static inline i32 rep(i32 j) { return (2 * j * q + S.J) / (2 * S.J); }
static void amul(i32 *o, const i32 *x) {  // A x mod q
  u64 X[9][256], t[256]; i64 r[256];
  for (int j = 0; j < S.l1; j++) ntt(X[j], x + j * d);
  for (int i = 0; i < S.l2; i++) {
    for (int u = 0; u < d; u++) { u128 a = 0; for (int j = 0; j < S.l1; j++) a += (u128)AH[i][j][u] * X[j][u]; t[u] = red(a); }
    intt(r, t); for (int u = 0; u < d; u++) o[i * d + u] = mq(r[u]);
  }
}
static void fmap(i32 *o, const i32 *x) { amul(o, x); for (int i = 0; i < n; i++) o[i] = mq(o[i] + x[m1 + i]); }
static void cmul(i32 *o, const chal *c, const i32 *x, int l) {  // c x over the integers
  memset(o, 0, 4 * l * d);
  for (int i = 0; i < l; i++) for (int a = 0; a < S.k; a++) {
    int p = c->pos[a], s = c->c[p]; i32 *y = o + i * d; const i32 *v = x + i * d;
    for (int u = 0; u < d - p; u++) y[u + p] += s * v[u];
    for (int u = d - p; u < d; u++) y[u + p - d] -= s * v[u];
  }
}
static void autoc(i64 *g, const i32 *x, int l) {  // sum of x x^*
  u64 a[256], t[256] = {0};
  for (int i = 0; i < l; i++) { ntt(a, x + i * d); for (int u = 0; u < d; u++) t[u] = (t[u] + mul(mul(a[u], a[d - 1 - u]), R2)) % P; }
  intt(g, t);
}
static inline i128 csum(const i64 *g, int a) { i128 s = 0; for (int u = 1; u < d / 2; u++) s += (i128)g[u] * COS[(u * (2 * a + 1)) & (2 * d - 1)]; return 2 * s; }
static int NO_RANGE;  // turns off the range checks on r and t, for the tests
// A vector that passes has norm at most Bs. Within that range g stays below 2^39, so the transform gives it exactly.
static int okr(const i32 *r) {
  for (int i = 0; i < m && !NO_RANGE; i++) if (r[i] > S.Bs || r[i] < -S.Bs) return 0;
  i64 g[256]; autoc(g, r, S.l1 + S.l2);
  for (int a = 0; a < d / 2; a++) if ((i128)(65536 + d / 2) * g[0] + csum(g, a) > (i128)65536 * S.Bs * S.Bs) return 0;
  return 1;
}
static void zset(mpz_t z, i128 v) { int s = v < 0; u128 a = s ? -v : v; mpz_set_ui(z, a >> 64); mpz_mul_2exp(z, z, 64); mpz_add_ui(z, z, (u64)a); if (s) mpz_neg(z, z); }
static void ghat(i64 *g, const i32 *s) {
  i64 h[256]; autoc(g, s, S.l1); autoc(h, s + m1, S.l2);
  for (int u = 0; u < d; u++) g[u] = g[u] * S.s2 * S.s2 + h[u] * S.s1 * S.s1;
}
static int keyfilter(const i32 *s, double *lgx) {
  i64 g[256]; ghat(g, s); i128 Sh = (i128)S.s1 * S.s1 * S.s2 * S.s2; i64 lam = S.gam * (S.gam + 1) / 2;
  mpz_t X, a, den; mpz_inits(X, a, den, NULL); int ok = 1;
  zset(den, Sh << 16); zset(X, (Sh << 16) - (i128)lam * S.k * g[0]); mpz_mul_2exp(X, X, 256); mpz_fdiv_q(X, X, den);
  if (mpz_sgn(X) <= 0) ok = 0;
  for (int i = 0; i < 16; i++) { mpz_mul(X, X, X); mpz_fdiv_q_2exp(X, X, 256); }
  zset(den, Sh << 32);
  for (int i = 0; ok && i < d / 2; i++) {
    zset(a, (Sh << 32) - 2 * lam * vhat * ((i128)(d / 2) * g[0] + csum(g, i))); mpz_mul_2exp(a, a, 256); mpz_fdiv_q(a, a, den);
    if (mpz_sgn(a) <= 0) ok = 0; else { mpz_mul(X, X, a); mpz_fdiv_q_2exp(X, X, 256); }
  }
  if (ok && mpz_cmp(X, THR) < 0) ok = 0;
  if (lgx) *lgx = log2(mpz_get_d(THR) / mpz_get_d(X)) - S.lgd;  // log2 of the bound on the rejection error
  mpz_clears(X, a, den, NULL); return ok;
}

static double Phi(double x) { return 0.5 * erfc(-x / sqrt(2)); }
static void fill(u32 *cum, const double *p, int ns) {  // every symbol keeps weight at least 1 of 2^SC
  double t = 0; int b = 0; u32 f[256], s = 0;
  for (int i = 0; i < ns; i++) t += p[i];
  for (int i = 0; i < ns; i++) { f[i] = 1 + (u32)(p[i] / t * ((1 << SC) - ns)); s += f[i]; if (p[i] > p[b]) b = i; }
  f[b] += (1 << SC) - s; cum[0] = 0; for (int i = 0; i < ns; i++) cum[i + 1] = cum[i] + f[i];
}
// High parts of z given the top two bits of the low byte; hints given the place of u in its cell. Both cut at 12 widths.
static int cmake(coder *c, double w1, double w2) {
  double p[256], st = (double)q / S.J; int a = ceil(12 * w1 / 256), b = ceil(12 * w2 / st);
  c->z.lo = -a; c->z.ns = 2 * a; c->h.lo = -b; c->h.ns = 2 * b + 1;
  for (int x = 0; x < CZ; x++) {
    for (int i = 0; i < 2 * a; i++) { double v = 256.0 * (i - a) + 64 * x + 31.5; p[i] = exp(-v * v / (2 * w1 * w1)); }
    fill(c->z.cum[x], p, 2 * a);
  }
  for (int x = 0; x < CH; x++) {
    double f = (x + 0.5) / CH;
    for (int i = 0; i <= 2 * b; i++) p[i] = Phi((i - b + 1 - f) * st / w2) - Phi((i - b - f) * st / w2);
    fill(c->h.cum[x], p, 2 * b + 1);
  }
  return CZ * c->z.ns + CH * c->h.ns;
}
static void crank(u8 *o, const chal *c) {
  mpz_t r; mpz_init(r); u64 sg = 0;
  for (int i = 0; i < S.k; i++) { mpz_add(r, r, BIN[c->pos[i]][i + 1]); sg |= (u64)(c->c[c->pos[i]] < 0) << i; }
  mpz_mul_2exp(r, r, S.k); mpz_add_ui(r, r, sg); memset(o, 0, cbytes); mpz_export(o, NULL, -1, 1, 0, 0, r); mpz_clear(r);
}
static void cunrank(chal *c, const u8 *in) {
  mpz_t r; mpz_init(r); mpz_import(r, cbytes, -1, 1, 0, 0, in); mpz_mod(r, r, CSIZE);
  u64 sg = mpz_get_ui(r); mpz_fdiv_q_2exp(r, r, S.k); memset(c->c, 0, sizeof c->c);
  for (int i = S.k, p = d - 1; i >= 1; i--, p--) {
    while (mpz_cmp(BIN[p][i], r) > 0) p--;
    mpz_sub(r, r, BIN[p][i]); c->pos[i - 1] = p; c->c[p] = (sg >> (i - 1)) & 1 ? -1 : 1;
  }
  mpz_clear(r);
}
#define L0 (1ULL << 32)
static inline void put(u64 *x, u8 **p, const u32 *cum, int s) {
  u64 f = cum[s + 1] - cum[s]; while (*x >= f << (40 - SC)) { *--*p = *x; *x >>= 8; }
  *x = ((*x / f) << SC) + *x % f + cum[s];
}
static inline int get(u64 *x, const u8 **p, const u8 *e, const u32 *cum, int ns) {
  u32 v = *x & ((1 << SC) - 1); int s = ns / 2;
  while (v < cum[s]) s--;
  while (v >= cum[s + 1]) s++;
  *x = (u64)(cum[s + 1] - cum[s]) * (*x >> SC) + v - cum[s];
  for (int i = 0; i < 5 && *x < L0; i++) *x = *x << 8 | (*p < e ? *(*p)++ : 0);
  return s;
}
// Bytes of (c, z, h), where u = A z - c key gives the hint contexts. Returns the length, or 0 if a value is out of range.
static int enc(u8 *o, const coder *C, const chal *c, const i32 *z, const i32 *h, const i32 *u, u64 x) {
  u8 t[2 * BUF], *p = t + 2 * BUF;
  for (int i = n - 1; i >= 0; i--) { int s = cen(h[i], S.J) - C->h.lo; if (s < 0 || s >= C->h.ns) return 0; put(&x, &p, C->h.cum[hctx(u[i])], s); }
  for (int i = m1 - 1; i >= 0; i--) { int s = (z[i] >> 8) - C->z.lo; if (s < 0 || s >= C->z.ns) return 0; put(&x, &p, C->z.cum[(z[i] & 255) >> 6], s); }
  for (int i = 0; i < 5; i++) { *--p = x; x >>= 8; }
  int l = t + 2 * BUF - p; if (cbytes + m1 + l > BUF) return 0;
  memset(o, 0, BUF); crank(o, c); for (int i = 0; i < m1; i++) o[cbytes + i] = z[i];
  memcpy(o + cbytes + m1, p, l); return cbytes + m1 + l;
}
static void resid(i32 *u, const i32 *z, const chal *c, const i32 *key) {
  i32 t[NX]; amul(u, z); cmul(t, c, key, S.l2); for (int i = 0; i < n; i++) u[i] = mq(u[i] - t[i]);
}
static void dec(chal *c, i32 *z, i32 *h, i32 *u, const coder *C, const u8 *in, int len, const i32 *key) {
  cunrank(c, in); const u8 *lo = in + cbytes, *p = lo + m1, *e = in + len; u64 x = 0;
  for (int i = 0; i < 5; i++) x = x << 8 | *p++;
  for (int i = 0; i < m1; i++) z[i] = (get(&x, &p, e, C->z.cum[lo[i] >> 6], C->z.ns) + C->z.lo) * 256 + lo[i];
  resid(u, z, c, key);
  for (int i = 0; i < n; i++) h[i] = (get(&x, &p, e, C->h.cum[hctx(u[i])], C->h.ns) + C->h.lo + S.J) % S.J;
}
static void kenc(u8 *o, const i32 *ix) {  // grid indices in groups
  u128 a = 0; int nb = 0;
  for (int i = 0; i < n; i += S.grp) {
    int c = n - i < S.grp ? n - i : S.grp; u64 v = 0; for (int j = c - 1; j >= 0; j--) v = v * S.JT + ix[i + j];
    a |= (u128)v << nb; nb += c < S.grp ? S.lastbits : S.gbits; for (; nb >= 8; nb -= 8, a >>= 8) *o++ = a;
  }
  if (nb) *o = a;
}
static void kdec(i32 *ix, i32 *rk, const u8 *in) {
  u128 a = 0; int nb = 0;
  for (int i = 0; i < n; i += S.grp) {
    int c = n - i < S.grp ? n - i : S.grp, w = c < S.grp ? S.lastbits : S.gbits;
    for (; nb < w; nb += 8) a |= (u128)*in++ << nb;
    u64 v = a & ((1ULL << w) - 1); a >>= w; nb -= w;
    for (int j = 0; j < c; j++) { ix[i + j] = v % S.JT; v /= S.JT; }
  }
  for (int i = 0; i < n; i++) { i32 v = bb[i] + GRID[ix[i]]; rk[i] = v >= q ? v - q : v; }
}
// Offsets x with a + x on the grid and |x| at most 13 widths.
static int near(i32 a, i32 *x, i32 *ix) {
  int j0 = (i64)a * S.JT / q, w = 13LL * S.r2 * S.JT / q + 2, c = 0;
  for (int j = j0 - w; j <= j0 + w; j++) {
    int i = (j + S.JT) % S.JT; i32 v = cen(mq(GRID[i] - a), q);
    if (abs(v) <= 13 * S.r2) { x[c] = v; ix[c++] = i; }
  }
  return c;
}
static int ents, entr;
static void setup(int w) {
  S = SETS[w]; q = S.q; ntt_init(S.d); m1 = S.l1 * d; n = S.l2 * d; m = m1 + n;
  kbytes = (n / S.grp * S.gbits + S.lastbits + 7) / 8;
  xof x, h; xstart(&x, 'A'); xin(&x, &S.d, 16 * sizeof(int)); xend(&x);
  xstart(&h, 'P'); xin(&h, &S.d, 16 * sizeof(int));
  for (int i = 0; i < S.l2; i++) for (int j = 0; j <= S.l1; j++) {
    i32 a[256]; for (int u = 0; u < d; u++) do a[u] = x64(&x) & 0x7ffff; while (a[u] >= q);
    xin(&h, a, 4 * d);
    if (j == S.l1) memcpy(bb + i * d, a, 4 * d);
    else { for (int u = 0; u < d; u++) a[u] = cen(a[u], q); ntt(AH[i][j], a); for (int u = 0; u < d; u++) AH[i][j][u] = mul(AH[i][j][u], R2); }
  }
  xend(&h); xout(&h, pid, S.lam);
  for (int u = 0; u < 2 * d; u++) COS[u] = lround(65536 * cos(M_PI * u / d));
  Y1[0] = gmake(S.s1, 53); Y2[0] = gmake(S.s2, 53); Y1[1] = gmake(S.s1, 24); Y2[1] = gmake(S.s2, 24);
  G1 = gmake(S.r1, 53); G2 = gmake(S.r2, 53);
  GRID = malloc(4 * S.JT); for (int j = 0; j < S.JT; j++) GRID[j] = (2LL * j * q + S.JT) / (2 * S.JT);
  W2 = malloc(8 * (13 * S.r2 + 1)); for (int v = 0; v <= 13 * S.r2; v++) W2[v] = exp(-(double)v * v / (2.0 * S.r2 * S.r2));
  LN = malloc(8 * q); double mx = 0, av = 0;
  for (int a = 0; a < q; a++) { i32 v[64], ix[64]; int c = near(a, v, ix); double s = 0; while (c--) s += W2[abs(v[c])]; LN[a] = s; av += s; if (s > mx) mx = s; }
  for (int a = 0; a < q; a++) LN[a] = log(LN[a] / mx);
  pN = pow(av / q / mx, n);
  for (int a = 0; a <= d; a++) for (int b = 0; b <= S.k; b++) { mpz_init(BIN[a][b]); mpz_bin_uiui(BIN[a][b], a, b); }
  mpz_init(CSIZE); mpz_mul_2exp(CSIZE, BIN[d][S.k], S.k); cbytes = (mpz_sizeinbase(CSIZE, 2) + 7) / 8;
  vhat = floor(65536 * sqrt(S.k / (3.0 * d))) + 1;
  mpz_t a, b; mpz_inits(THR, a, b, NULL);  // threshold of the key filter, rounded up
  mpz_ui_pow_ui(THR, S.gam, S.gam); mpz_ui_pow_ui(a, d, d); mpz_mul(THR, THR, a); mpz_mul_2exp(THR, THR, 256 + S.lgd);
  mpz_ui_pow_ui(b, S.gam + 1, S.gam + 1); mpz_ui_pow_ui(a, S.M, S.gam); mpz_mul(b, b, a); mpz_mul(b, b, BIN[d][S.k]);
  mpz_ui_pow_ui(a, S.k, S.k); mpz_mul(b, b, a); mpz_ui_pow_ui(a, d - S.k, d - S.k); mpz_mul(b, b, a); mpz_cdiv_q(THR, THR, b);
  ents = cmake(&CS, sqrt((double)S.s1 * S.s1 + S.k * S.r1 * S.r1), sqrt((double)S.s2 * S.s2 + S.k * S.r2 * S.r2));
  entr = cmake(&CR, S.s1, S.s2);
}
