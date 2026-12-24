// Reference signer and verifier, with schoolbook ring arithmetic and run statistics. Built by build.sh, for a
// little-endian machine.
//
// signer SEED N PER ZERO [CAP [CONTROL]]
//   makes N signatures, PER under each shifted key. ZERO = 1 signs with s = 0. CAP is the length cap, and 0 stops at
//   the exact test. CONTROL breaks the sampler on purpose, to show what the statistics see: with 1 the steps redraw
//   and never fail, with 2 there is no exact test, and with 3 the steps are also uncentered.
// signer          prints the error of ex2.
// signer V0:V1    also prints the error of the step weights on that range.
// signer cells    checks the cells of the two mask tables.
// signer lines    prints the step tables on four lines.
// signer broken   makes signatures that fail exactly one of Ver's tests.
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef uint32_t u32;
typedef uint64_t u64;
typedef int32_t i32;
typedef int64_t i64;
typedef uint8_t u8;
#include SET
#define n 256
#define MM (LL + KK)
// Coefficient i of a vector of polynomials, counted across the whole vector.
#define AT(v, i) (v)[(i) / n][(i) % n]

// SHAKE256: xi starts, xa absorbs, xf pads, xo and r32 squeeze. xs absorbs a tag and two strings, and pads.
typedef struct {
  u64 s[25];
  int p;
} X;

static inline u64 rotl(u64 v, int r) { return v << r | v >> (-r & 63); }

// Keccak-f[1600], by the step mappings of FIPS 202, Section 3.2. Lane (x, y) is a[x + 5 y].
static void kf(u64 *a) {
  u8 lfsr = 1;
  for (int round = 0; round < 24; round++) {
    u64 C[5] = {0}, B[25];
    // theta
    for (int i = 0; i < 25; i++)
      C[i % 5] ^= a[i];
    for (int i = 0; i < 25; i++)
      a[i] ^= C[(i + 4) % 5] ^ rotl(C[(i + 1) % 5], 1);
    // rho
    for (int t = 0, x = 1, y = 0; t < 24; t++) {
      int next = (2 * x + 3 * y) % 5;
      a[x + 5 * y] = rotl(a[x + 5 * y], (t + 1) * (t + 2) / 2 % 64);
      x = y;
      y = next;
    }
    // pi
    for (int y = 0; y < 5; y++)
      for (int x = 0; x < 5; x++)
        B[x + 5 * y] = a[(x + 3 * y) % 5 + 5 * x];
    // chi
    for (int y = 0; y < 5; y++)
      for (int x = 0; x < 5; x++)
        a[x + 5 * y] = B[x + 5 * y] ^ (~B[(x + 1) % 5 + 5 * y] & B[(x + 2) % 5 + 5 * y]);
    // iota
    for (int j = 0; j < 7; j++) {
      a[0] ^= (u64)(lfsr & 1) << ((1 << j) - 1);
      lfsr = (lfsr << 1) ^ (lfsr >> 7) * 0x71;
    }
  }
}

static void xi(X *x) { memset(x, 0, sizeof *x); }

static void xa(X *x, const void *d, int l) {
  const u8 *b = d;
  while (l--) {
    ((u8 *)x->s)[x->p++] ^= *b++;
    if (x->p == 136)
      kf(x->s), x->p = 0;
  }
}

static void xf(X *x) {
  ((u8 *)x->s)[x->p] ^= 0x1f;
  ((u8 *)x->s)[135] ^= 0x80;
  x->p = 136;
}

static void xo(X *x, void *d, int l) {
  u8 *b = d;
  while (l--) {
    if (x->p == 136)
      kf(x->s), x->p = 0;
    *b++ = ((u8 *)x->s)[x->p++];
  }
}

static inline u32 r32(X *x) {
  if (x->p == 136)
    kf(x->s), x->p = 0;
  u32 v;
  memcpy(&v, (u8 *)x->s + x->p, 4);
  x->p += 4;
  return v;
}

static void xs(X *x, int tag, const void *a, int la, const void *b, int lb) {
  u8 t = tag;
  xi(x);
  xa(x, &t, 1);
  xa(x, a, la);
  xa(x, b, lb);
  xf(x);
}

// Ring arithmetic: mac adds a product, cj conjugates, md and cen reduce modulo q.
static void mac(i64 *o, const i32 *a, const i32 *b) {
  i64 t[2 * n] = {0};
  for (int i = 0; i < n; i++) {
    i64 u = a[i];
    if (u)
      for (int j = 0; j < n; j++)
        t[i + j] += u * b[j];
  }
  for (int i = 0; i < n; i++)
    o[i] += t[i] - t[i + n];
}

static void cj(i32 *o, const i32 *a) {
  o[0] = a[0];
  for (int i = 1; i < n; i++)
    o[i] = -a[n - i];
}

static inline i32 md(i64 a) {
  a %= Q;
  return a < 0 ? a + Q : a;
}

static inline i32 cen(i64 a) {
  i32 b = md(a);
  return b > Q / 2 ? b - Q : b;
}

static inline i32 Hi(i32 u) { return (u + GAM / 2) / GAM % WW; }

// The function ex of Appendix B: about 2^(31 - e / 2^26).
static inline u32 ex2(u32 e) {
  u32 f = e << 6, y = EC[7], s = e >> 26;
  for (int i = 6; i >= 0; i--)
    y = EC[i] - ((u64)y * f >> 32);
  return y >> (s > 31 ? 31 : s);
}

// Numbers with 192-bit mantissas: fn normalizes, fm and fx multiply, fe gives a power of two.
typedef struct {
  u32 m[6];
  i32 e;
} F;

static void fn(F *a) {
  int s = __builtin_clz(a->m[5] | 1);
  a->e -= s;
  for (int i = 5; i > 0; i--)
    a->m[i] = a->m[i] << s | (a->m[i - 1] >> 1) >> (31 - s);
  a->m[0] <<= s;
}

static void fm(F *a, u32 v) {
  int s = __builtin_clz(v);
  v <<= s;
  a->e += 32 - s;
  u64 t = (u64)a->m[0] * v >> 32;
  for (int i = 1; i < 6; i++)
    t += (u64)a->m[i] * v, a->m[i - 1] = t, t >>= 32;
  a->m[5] = t;
  fn(a);
}

static void fx(F *a, const u32 *b) {
  u32 r[12] = {0};
  for (int i = 0; i < 6; i++) {
    u64 t = 0;
    for (int j = 0; j < 6; j++)
      t += (u64)a->m[j] * b[i] + r[i + j], r[i + j] = t, t >>= 32;
    r[i + 6] = t;
  }
  memcpy(a->m, r + 6, 24);
}

static void fe(F *y, i64 e) {
  u32 f = (u32)e << (6 - SH);
  memcpy(y->m, EH[41], 24);
  for (int i = 40; i >= 0; i--) {
    u64 t = (u64)y->m[0] * f >> 32;
    i64 b = 0;
    for (int j = 0; j < 6; j++) {
      if (j < 5)
        t += (u64)y->m[j + 1] * f;
      b += (i64)EH[i][j] - (u32)t;
      y->m[j] = b;
      b >>= 32;
      t >>= 32;
    }
  }
  y->e = 1 - (i32)(e >> (26 + SH));
  fn(y);
}

double lastp;

// The exact test: 1 with probability num / den, or -1 if num > den.
static int coin(X *x, F *den, F *num) {
  u32 b[6];
  for (int i = 0; i < 6; i++)
    b[i] = r32(x);
  lastp = ldexp(((double)num->m[5] + num->m[4] / 4294967296.) / ((double)den->m[5] + den->m[4] / 4294967296.),
                num->e - den->e);
  {
    int g = num->e > den->e;
    if (num->e == den->e)
      for (int i = 5; i >= 0; i--)
        if (num->m[i] != den->m[i]) {
          g = num->m[i] > den->m[i];
          break;
        }
    if (g)
      return -1;
  }
  fx(den, b);
  i32 s = den->e - num->e;
  if (s > 191)
    return 0; // pass iff floor(U den) + 2 <= floor(num >> s)
  for (; s >= 32; s -= 32) {
    memmove(num->m, num->m + 1, 20);
    num->m[5] = 0;
  }
  i64 c = 1;
  for (int i = 0; i < 6; i++) {
    c += (i64)den->m[i] - (num->m[i] >> s | (i < 5 ? (num->m[i + 1] << 1) << (31 - s) : 0));
    c >>= 32;
  }
  return c & 1;
}

i32 A[KK][LL + 1][n];

typedef struct {
  i32 s[MM][n], t[KK][n];
  u8 K0[64];
} Key;

typedef struct {
  i32 t1[KK][n], z0[n], z1[LL][n], h[KK][n], bk[KK][n];
} Row;

static void setup() {
  X x;
  xs(&x, 0, "matrix", 6, 0, 0);
  for (int i = 0; i < KK * (LL + 1) * n;) {
    u32 v = r32(&x) >> __builtin_clz(Q);
    if (v < Q)
      A[i / ((LL + 1) * n)][i / n % (LL + 1)][i % n] = v, i++;
  }
}

static i64 sq(const i32 *a, int m) {
  i64 s = 0;
  while (m--)
    s += (i64)a[m] * a[m];
  return s;
}

static i64 sqv(i32 a[][n], int rows) {
  i64 s = 0;
  while (rows--)
    s += sq(a[rows], n);
  return s;
}

// KeyGen. The last column of A is b_0.
static void keygen(Key *k, u64 id, int zero) {
  X x;
  xs(&x, 1, &id, 8, 0, 0);
  xo(&x, k->K0, 64);
  memset(k->s, 0, sizeof k->s);
  if (!zero)
    for (int j = 0; j < MM; j++)
      for (int i = 0; i < n;) {
        u8 b;
        xo(&x, &b, 1);
        if ((b & 15) < 15)
          k->s[j][i++] = 2 - (b & 15) % 5;
        if (i < n && b >> 4 < 15)
          k->s[j][i++] = 2 - (b >> 4) % 5;
      }
  for (int r = 0; r < KK; r++) {
    i64 a[n] = {0};
    for (int j = 0; j < LL; j++)
      mac(a, k->s[j], A[r][j]);
    for (int i = 0; i < n; i++)
      k->t[r][i] = md(a[i] + k->s[LL + r][i] + A[r][LL][i]);
  }
}

// One try of Rand: the shift and remainder (r, e) in re, the shifted key in t1, and whether the try passes.
// For tests: the signer breaks one test of Ver, the norm (1), Sp (2) or the range of t1 (3).
static int BREAK;

static int rnd(const Key *k, const u8 *th, i32 re[MM][n], i32 t1[KK][n]) {
  X x;
  xs(&x, 2, th, 64, 0, 0);
  for (int i = 0; i < LL * n;) {
    uint16_t b;
    xo(&x, &b, 2);
    if (b < 65536 / NR * NR)
      AT(re, i) = b % NR - NR / 2, i++;
  }
  int ok = 1;
  for (int r = 0; r < KK; r++) {
    i64 a[n] = {0};
    for (int j = 0; j < LL; j++)
      mac(a, re[j], A[r][j]);
    for (int i = 0; i < n; i++) {
      i32 u = md(a[i] + k->t[r][i] + DEL / 2);
      t1[r][i] = u / DEL;
      re[LL + r][i] = u % DEL - DEL / 2;
      ok &= u < Q / DEL * DEL;
    }
  }
  if (BREAK == 3) { // the same point, written with t1 above its range
    int i = 0;
    while (i < KK * n && AT(t1, i) >= 16)
      i++;
    if (i == KK * n)
      return 0;
    AT(t1, i) += Q / DEL;
    AT(re + LL, i) += Q % DEL;
  }
  i64 a = sqv(re, LL), d = 0;
  for (int i = 0; i < KK * n; i++)
    d += (2 * AT(re + LL, i) + 1) * (2 * AT(re + LL, i) + 1);
  return ok && a <= R1H && a >= R1L && d <= R2H && d >= R2L;
}

// The relation of the link, on the honest witness.
static int link(const Key *k, i32 re[MM][n], i32 t1[KK][n]) {
  int ok = 1;
  i64 s = sqv(re, LL);
  for (int r = 0; r < KK; r++) {
    i64 a[n] = {0};
    for (int j = 0; j < LL; j++)
      mac(a, re[j], A[r][j]);
    for (int i = 0; i < n; i++) {
      i32 hi = (k->t[r][i] + DHH / 2) / DHH, e = re[LL + r][i] - (k->t[r][i] - DHH * hi);
      s += e * e;
      ok &= abs(e) <= (DEL + DHH) / 2 && !md((i64)DEL * t1[r][i] + e - DHH * hi - a[i]);
    }
  }
  return ok && s <= LC;
}

static void mkmu(u8 *mu, i32 t1[KK][n], u64 m) {
  X x;
  xs(&x, 3, t1, sizeof(i32) * KK * n, &m, 8);
  xo(&x, mu, 64);
}

static void chal(u8 *c, const u8 *mu, const u8 *w1) {
  X x;
  xi(&x);
  xa(&x, mu, 64);
  xa(&x, w1, KK * n);
  xf(&x);
  xo(&x, c, n / 8);
}

// The largest of the 512 linear forms in the spectral test Sp.
static int sp(const i32 *z) {
  int mx = 0;
  for (int a = 0; a < n / 2; a++)
    for (int t = 0; t < 4; t++) {
      int s = 0;
      for (int u = 0; u < n; u++)
        s += z[u] * CS[(u + 64 * t) * (2 * a + 1) & 511];
      if (abs(s) > mx)
        mx = abs(s);
    }
  return mx;
}

// w = A z1 - z0 rk.
static void Fv(i32 w[KK][n], i32 rk[KK][n], const i32 *z0, i32 z1[][n]) {
  for (int r = 0; r < KK; r++) {
    i64 a[n] = {0}, b[n] = {0};
    for (int j = 0; j < LL; j++)
      mac(a, z1[j], A[r][j]);
    mac(b, z0, rk[r]);
    for (int i = 0; i < n; i++)
      w[r][i] = md(a[i] - b[i]);
  }
}

static void lift(i32 rk[KK][n], i32 t1[KK][n]) {
  for (int r = 0; r < KK; r++)
    for (int i = 0; i < n; i++)
      rk[r][i] = md((i64)DEL * t1[r][i] - A[r][LL][i]);
}

// The rANS code for z0, the high bits of z1 and the hints. bucket gives the context of a hint.
static int bucket(i32 v) {
  i32 lo = cen(v - (i64)GAM * Hi(v)), b = (lo + GAM / 2 + 1) * 16 / (GAM + 2);
  return b < 0 ? 0 : b;
}

u8 cb[8192];
int cl;
static u32 rs;

static void put(const u32 *f, int s) {
  u32 q = f[s + 1] - f[s];
  while (rs >= q << 16)
    cb[cl++] = rs, rs >>= 8;
  rs = (rs / q << 15) + rs % q + f[s];
}

static int get(const u32 *f, int *p) {
  u32 v = rs & 32767;
  int s = 0;
  while (f[s + 1] <= v)
    s++;
  rs = (f[s + 1] - f[s]) * (rs >> 15) + v - f[s];
  while (rs < 1u << 23 && *p > 0)
    rs = rs << 8 | cb[--*p];
  return s;
}

static int enc(const Row *o) {
  rs = 1u << 23;
  cl = 0;
  for (int i = KK * n - 1; i >= 0; i--) {
    if (AT(o->h, i) < -4 || AT(o->h, i) > 3)
      return 9999;
    put(FH[AT(o->bk, i)], AT(o->h, i) + 4);
  }
  for (int i = LL * n - 1; i >= 0; i--) {
    int h = AT(o->z1, i) >> KC;
    if (h < -16 || h > 15)
      return 9999;
    put(FZ, h + 16);
  }
  for (int i = n - 1; i >= 0; i--)
    put(F0, o->z0[i] + 8);
  for (int i = 0; i < 4; i++)
    cb[cl++] = rs, rs >>= 8;
  return cl;
}

// Ver. It decodes the stream in cb, and reads t1 and the low bits of z1 from o.
static int ver(Row *o, u64 m) {
  static i32 rk[KK][n], v[KK][n];
  static Row d;
  u8 mu[64], c[32];
  u8 w1[KK * n];
  int p = cl;
  if (p < 4)
    return 0;
  rs = 0;
  for (int i = 0; i < 4; i++)
    rs = rs << 8 | cb[--p];
  if (rs < 1u << 23 || rs >> 31)
    return 0;
  memset(&d, 0, sizeof d);
  for (int i = 0; i < n; i++)
    d.z0[i] = get(F0, &p) - 8;
  for (int i = 0; i < LL * n; i++)
    AT(d.z1, i) = (get(FZ, &p) - 16) * (1 << KC) + (AT(o->z1, i) & ((1 << KC) - 1));
  lift(rk, o->t1);
  Fv(v, rk, d.z0, d.z1);
  i64 s = sqv(d.z1, LL);
  for (int i = 0; i < KK * n; i++) {
    if (AT(o->t1, i) >= Q / DEL)
      return 0;
    AT(d.bk, i) = bucket(AT(v, i));
    AT(d.h, i) = get(FH[AT(d.bk, i)], &p) - 4;
    w1[i] = (Hi(AT(v, i)) + AT(d.h, i) + WW) % WW;
    i64 r = cen((i64)GAM * w1[i] - AT(v, i));
    s += r * r;
    if (r < -131072 || r > 131071)
      return 0;
  }
  {
    static u8 sv_[8192];
    int l0 = cl;
    u32 r0 = rs;
    memcpy(sv_, cb, l0);
    int l1 = enc(&d), df = l1 != l0 || memcmp(sv_, cb, l0);
    memcpy(cb, sv_, l0);
    cl = l0;
    rs = r0;
    if (df)
      return 0;
  }
  if (p || rs != 1u << 23 || s > B2S || sp(d.z0) > T1C)
    return 0;
  mkmu(mu, o->t1, m);
  chal(c, mu, w1);
  for (int i = 0; i < n; i++)
    if ((d.z0[i] ^ c[i / 8] >> i % 8) & 1)
      return 0;
  return 1;
}

// Statistics of a run.
long tr, pt, pn, ps, pl, sf, hist[16];
double mxp, mnp = 9, s1, s2, s4, sw, sv, z1v, z2v, cnt, bm, bv, hmax, f1, f2;
int CAP = 1464, CONTROL;

// floor(sqrt(Vq CEC)), and the centre of a line with the two terms of the exponent that depend on it
static u32 inv_e(u64 Vq) {
  u32 iE = 0;
  for (int b = 31; b >= 0; b--) {
    u64 z = iE | 1u << b;
    if (z * z <= Vq * CEC)
      iE = z;
  }
  return iE;
}

static i64 centre(i64 a, i64 V, u64 rV, i64 *ap, i64 *c0) {
  i64 tt = ((a >> SH) * (i64)(rV >> 1) + (1LL << 55)) >> 56;
  *ap = (a - tt * V) >> SH;
  *c0 = (((u64)(*ap * *ap) >> 20) * rV >> 37) + 2;
  return tt;
}

// The step weight tm of Appendix B.
static u32 term(i64 V, i64 a, i64 c0, u32 iE, i64 d) {
  i64 e = V * d * d + 2 * a * d + c0;
  if (e > 0x7fffffff)
    e = 0x7fffffff;
  return (u64)ex2(e) * iE >> 31;
}

// Sign.
static int sign(const Key *k, const u8 *th, u64 m, u64 rd, Row *o) {
  static i32 x[MM][n], xc[MM][n], y[MM][n], rk[KK][n], w[KK][n], y0[n], ka[n];
  i64 Gm[n] = {0}, G[n];
  u8 mu[64], c[32], in[136];
  u8 w1[KK * n];
  if (!rnd(k, th, x, o->t1))
    return 0;
  for (int j = 0; j < MM; j++) {
    for (int i = 0; i < n; i++)
      x[j][i] = k->s[j][i] + (j < LL ? x[j][i] : -x[j][i]);
    cj(xc[j], x[j]);
    mac(Gm, xc[j], x[j]);
  }
  for (int i = 0; i < n; i++)
    Gm[i] *= WT;
  i64 V = Gm[0] += WZ;
  i64 Vq = V >> SH;
  u64 rV = (1ULL << 57) / Vq;
  u32 iE = inv_e(Vq);
  lift(rk, o->t1);
  mkmu(mu, o->t1, m);
  memcpy(in, th, 64);
  memcpy(in + 64, mu, 64);
  memcpy(in + 128, &rd, 8);
  X r;
  xs(&r, 4, k->K0, 64, in, 136);
  for (int T = 0; T < 512; T++) {
    tr++;
    F den = {{0, 0, 0, 0, 0, 1u << 31}, 1}, num = den, ez;
    memset(y0, 0, sizeof y0);
    // Draw the mask.
    for (int i = 0; i < n; i++) {
      u32 u = r32(&r);
      int j = 0;
      u64 cum = M0[0];
      while (u >= cum)
        cum += M0[++j];
      y0[i] = j - 32;
      fm(&den, M0[j]);
    }
    for (int i = 0; i < MM * n;) {
      u32 u = r32(&r), b = r32(&r), xx = 31;
      u64 cum = 1;
      while (u >= cum)
        cum += MX[--xx];
      u32 v = b & ((1 << KB) - 1), sg = b >> KB & 1, z = (xx << KB) + v,
          q = (ex2((u64)WT * v * (v + (xx << (KB + 1))) >> SH) >> KB) + 2;
      if (q > 1u << (31 - KB))
        q = 1u << (31 - KB);
      if (b >> (KB + 1) < q && (z || !sg))
        AT(y, i) = sg ? -(i32)z : (i32)z, i++, fm(&den, MX[xx]), fm(&den, q);
    }
    // Compute the challenge and G.
    Fv(w, rk, y0, y);
    for (int i = 0; i < KK * n; i++)
      AT(w, i) = md(AT(w, i) + AT(y + LL, i)), w1[i] = Hi(AT(w, i));
    chal(c, mu, w1);
    memset(G, 0, sizeof G);
    for (int j = 0; j < MM; j++)
      mac(G, xc[j], y[j]);
    for (int i = 0; i < n; i++)
      G[i] = WT * G[i] + (i64)WZ * y0[i];
    i64 EY = WT * sqv(y, MM) + WZ * sq(y0, n);
    int bad = 0;
    memset(ka, 0, sizeof ka);
    // Sweep.
    for (int i = 0; i < n; i++) {
      int j = y0[i];
      i64 a = G[i] - j * V;
      if (a >= 1LL << (31 + SH) || a <= -(1LL << (31 + SH)))
        bad = 1, a = 0;
      i64 ap, c0, tt = centre(a, V, rV, &ap, &c0);
      u64 rest = 1ULL << 32;
      u32 Kj = 0;
      for (int d = -8; d <= 8; d++)
        if (d) {
          u32 u = term(Vq, ap, c0, iE, d);
          u = u > DK ? u - DK : 0;
          rest -= u;
          if (d == j + tt)
            Kj = u;
        }
      if (j + tt == 0)
        Kj = rest;
      u32 hs = 0;
      u64 cum;
      int jp = j, ci = c[i / 8] >> i % 8 & 1;
      if (CONTROL == 3)
        ap = c0 = tt = 0, Kj = 1;
      do {
        u32 U = r32(&r);
        cum = 0;
        for (int u = 0; u < 8; u++) {
          int jj = -8 + ci + 2 * u;
          u64 h = ((u64)term(Vq, ap, c0, iE, jj + tt) * C2C >> 31) + DH;
          if (U >= cum && U < cum + h)
            jp = jj, hs = h;
          cum += h;
        }
      } while (CONTROL == 1 && !hs);
      if (cum > hmax)
        hmax = cum;
      if (!hs || !Kj)
        bad = 1, hs = Kj = 1;
      fm(&num, Kj);
      fm(&den, hs);
      i64 kk = ka[i] = jp - j;
      EY += 2 * kk * G[i] + kk * kk * V;
      for (int u = 0; u < n; u++)
        G[u] += u >= i ? kk * Gm[u - i] : -kk * Gm[u - i + n];
    }
    // Run the exact test.
    fe(&ez, EY);
    fx(&num, ez.m);
    num.e += ez.e;
    fn(&num);
    fx(&num, KM);
    num.e += KE;
    fn(&num);
    int ok = coin(&r, &den, &num);
    if (CONTROL > 1)
      ok = 1;
    if (bad) {
      sf++;
      continue;
    }
    if (ok < 0) {
      puts("HALT: w > W0");
      return 0;
    }
    if (lastp > mxp)
      mxp = lastp;
    if (lastp < mnp)
      mnp = lastp;
    if (!ok)
      continue;
    pt++;
    for (int j = 0; j < MM; j++) {
      i64 a[n] = {0};
      mac(a, ka, x[j]);
      for (int i = 0; i < n; i++)
        y[j][i] += a[i];
    }
    for (int i = 0; i < n; i++)
      o->z0[i] = y0[i] + ka[i];
    memcpy(o->z1, y, sizeof o->z1);
    if (EY != WT * sqv(y, MM) + WZ * sq(o->z0, n))
      puts("EY mismatch");
    // Gather statistics.
    {
      double u = sqrt(2 * M_LN2 / 67108864. / (1 << SH)), nx = sqrt((double)(V - WZ)), a = 0, b = 0, e = 0;
      for (int i = 0; i < n; i++) {
        double g = (G[i] - (i64)WZ * o->z0[i]) * u / nx;
        a += g * o->z0[i];
        e += g * g;
        b += o->z0[i] * o->z0[i];
        hist[o->z0[i] + 8]++;
      }
      a /= sqrt(b);
      s1 += a;
      s2 += a * a;
      s4 += a * a * a * a;
      sv += e / n;
      sw += e * e / n / n;
      z1v += sqv(y, LL) * u * u * WT / (LL * n);
      z2v += sqv(y + LL, KK) * u * u * WT / (KK * n);
      cnt++;
      double ph = 0, zs = 0, zc = 0;
      for (int i = 0; i < n; i++)
        ph += cos(M_PI * G[i] / V) / n;
      for (int j = -8; j < 8; j++) {
        double p = exp(-.5 * u * u * WZ * j * j);
        zs += p;
        zc += p * cos(M_PI * j * WZ / V);
      } // phase cos(pi <z,v_i>/V) less its mean under the target law
      ph -= zc / zs * exp(-M_PI * M_PI * (V - WZ) / (2 * u * u * V * V));
      f1 += ph;
      f2 += ph * ph;
    }
    // Apply the verifier's tests and the length cap.
    if (CAP == 0)
      return 0;
    i64 s = sqv(y, LL);
    for (int i = 0; i < KK * n; i++) {
      i32 v = md(AT(w, i) - AT(y + LL, i));
      i64 rh = cen((i64)GAM * w1[i] - v);
      s += rh * rh;
      if (rh < -131072 || rh > 131071)
        s += B2S;
      AT(o->h, i) = (w1[i] - Hi(v) + WW + WW / 2) % WW - WW / 2;
      AT(o->bk, i) = bucket(v);
    }
    if ((s > B2S) != (BREAK == 1))
      continue;
    pn++;
    if ((sp(o->z0) > T1C) != (BREAK == 2))
      continue;
    ps++;
    int l = enc(o);
    if (l > CAP)
      continue;
    pl++;
    bm += l;
    bv += (double)l * l;
    return 1;
  }
  return 0;
}

// Check that each cell of the two mask tables gets its stated weight.
static int cells(void) {
  u64 cn[64] = {0}, cx[32] = {0};
  for (u64 u = 0; u < 1ULL << 32; u++) {
    int j = 0;
    u64 cum = M0[0];
    while (u >= cum)
      cum += M0[++j];
    u64 e = cum;
    cn[j] += e - u;
    u = e - 1;
  }
  for (u64 u = 0; u < 1ULL << 32; u++) {
    u32 xx = 31;
    u64 cum = 1;
    while (u >= cum)
      cum += MX[--xx];
    cx[xx] += cum - u;
    u = cum - 1;
  }
  int bad = 0;
  u64 s0 = 0, s1_ = 0;
  for (int i = 0; i < 64; i++)
    bad += cn[i] != M0[i], s0 += M0[i];
  for (int i = 0; i < 32; i++)
    bad += cx[i] != MX[i], s1_ += MX[i];
  u32 mn = -1;
  for (u32 xx = 0; xx < 32; xx++)
    for (u32 v = 0; v < 1u << KB; v++) {
      u64 e = (u64)WT * v * (v + (xx << (KB + 1))) >> SH;
      if (e >> 31)
        bad++;
      u32 q = (ex2(e) >> KB) + 2;
      if (q < mn)
        mn = q;
    }
  printf("cells: bad %d sums %d %d least n %u\n", bad, s0 == 1ULL << 32, s1_ == 1ULL << 32, mn);
  return bad;
}

// Print the step tables on a few lines: V, a, c, then 2^32 h and 2^32 K at j + c = -9..9.
static int lines(void) {
  static const i64 L[4][2] = {{557200000, 0}, {580000001, -1234567890}, {610790000, 20000000003}, {600000007, -34359738367}};
  for (int l = 0; l < 4; l++) {
    i64 V = L[l][0], a = L[l][1], Vq = V >> SH;
    u64 rV = (1ULL << 57) / Vq, rest = 1ULL << 32;
    u32 iE = inv_e(Vq), K[19] = {0};
    i64 ap, c0, tt = centre(a, V, rV, &ap, &c0);
    printf("line %ld %ld %ld h", V, a, tt);
    for (int d = -9; d <= 9; d++) {
      u32 u = term(Vq, ap, c0, iE, d);
      printf(" %lu", (u64)(((u64)u * C2C >> 31) + DH));
      if (d && abs(d) <= 8)
        rest -= K[d + 9] = u > DK ? u - DK : 0;
    }
    K[9] = rest;
    printf(" K");
    for (int d = 0; d < 19; d++)
      printf(" %u", K[d]);
    puts("");
  }
  return 0;
}

// Ten signatures for each value of BREAK, and how many of them verify.
static int broken(void) {
  static Key k;
  static Row o;
  static i32 re[MM][n];
  u8 th[64] = {0};
  u64 id = 0;
  keygen(&k, 1, 0);
  printf("accepted of 10: honest, norm, Sp, range of t1:");
  for (BREAK = 0; BREAK < 4; BREAK++) {
    int ok = 0;
    for (int i = 0; i < 10; i++) {
      do {
        ++id;
        memcpy(th, &id, 8);
      } while (!rnd(&k, th, re, o.t1) || !sign(&k, th, i, 1, &o));
      ok += ver(&o, i);
    }
    printf(" %d", ok);
  }
  puts("");
  return 0;
}

int main(int ac, char **av) {
  if (ac == 2 && !strcmp(av[1], "lines"))
    return lines();
  if (ac == 2 && !strcmp(av[1], "cells"))
    return cells();
  setup();
  if (ac == 2 && !strcmp(av[1], "broken"))
    return broken();
  if (ac < 3) {
    long double mx = 0;
    for (u32 e = 0; e < 1u << 26; e++) {
      long double d = fabsl(ex2(e) - 2147483648.L * exp2l(-(e / 67108864.L)));
      if (d > mx)
        mx = d;
    }
    printf("ex2 max error %.3Lf units of 2^-31\n", mx);
    if (ac == 2) {
      X x;
      xs(&x, 5, "t", 1, 0, 0);
      long double lo = 0, hi = 0, of = 0, U = 67108864.L * (1 << SH), v0 = atof(av[1]),
                  v1 = atof(strchr(av[1], ':') + 1);
      for (int it = 0; it < 4000000; it++) {
        i64 V = (v0 + (v1 - v0) * r32(&x) / 4294967296.L) * U / (2 * M_LN2l), Vq = V >> SH,
            a = (i64)((i32)r32(&x) / 2147483648.L * (it & 1 ? 41 : 3) * V);
        u64 rV = (1ULL << 57) / Vq;
        u32 iE = inv_e(Vq);
        i64 ap, c0, tt = centre(a, V, rV, &ap, &c0);
        long double r = (long double)(a - tt * V) / V;
        if (fabsl(r) > of)
          of = fabsl(r);
        for (int d = -9; d <= 9; d++) {
          long double e = term(Vq, ap, c0, iE, d) -
                          4294967296.L * exp2l(-V * (d + r) * (d + r) / U) * sqrtl(V * M_LN2l / (M_PIl * U));
          if (e < lo)
            lo = e;
          if (e > hi)
            hi = e;
        }
      }
      printf("tm error in [%.1Lf, %.1Lf], |a'/V| <= 1/2 + %.3Lg\n", lo, hi, of - .5L);
    }
    return 0;
  }
  int seed = atoi(av[1]), N = atoi(av[2]), per = atoi(av[3]), zero = atoi(av[4]);
  if (ac > 5)
    CAP = atoi(av[5]);
  if (ac > 6)
    CONTROL = atoi(av[6]);
  static Key k;
  static Row o;
  static i32 re[MM][n];
  u64 id = (u64)seed << 32;
  long rt = 0, rk = 0, ok = 0, neg = 0, nt = 0, lk = 0;
  u8 th[64] = {0};
  for (int i = 0; i < N; i++) {
    if (i % per == 0) {
      if (i % (8 * per) == 0)
        keygen(&k, ++id, zero);
      rk++;
      do {
        rt++;
        ++id;
        memcpy(th, &id, 8);
      } while (!rnd(&k, th, re, o.t1));
      lk += link(&k, re, o.t1);
    }
    if (!sign(&k, th, i, i * 7 + 1, &o))
      continue;
    ok += ver(&o, i);
    if (i % 16 == 0) {
      neg += ver(&o, i + 1);
      o.t1[1 % KK][i & 255] ^= 1;
      neg += ver(&o, i);
      o.t1[1 % KK][i & 255] ^= 1;
      o.z1[2 % LL][i & 255] ^= 1 << (KC - 1);
      neg += ver(&o, i);
      o.z1[2 % LL][i & 255] ^= 1 << (KC - 1);
      cb[i % cl] ^= 4;
      neg += ver(&o, i);
      nt += 4;
    }
  }
  printf("sigs %d ok %ld neg %ld/%ld link %ld/%ld tries %.3f trials %ld pass %ld stepfail %ld norm %ld sp %ld len %ld "
         "maxp %.6f minp %.4f hmax/2^32 %.7f | cov mean %.5f var %.5f gvar %.6f z1 %.6f z2 %.6f n %.0f | code %.2f sd "
         "%.2f | hist",
         N, ok, neg, nt, lk, rk, 1. * rt / rk, tr, pt, sf, pn, ps, pl, mxp, mnp, hmax / 4294967296., s1 / cnt, s2 / cnt,
         sv / cnt, z1v / cnt, z2v / cnt, cnt, pl ? bm / pl : 0, pl ? sqrt(bv / pl - bm * bm / pl / pl) : 0);
  for (int i = 0; i < 16; i++)
    printf(" %ld", hist[i]);
  printf("\nSE n %.0f cov %.6f %.6f var %.6f %.6f gvar %.6f %.6f phase %.7f %.7f rate %ld %ld\n", cnt, s1 / cnt,
         sqrt(s2) / cnt, s2 / cnt - 1, sqrt(s4 - s2 * s2 / cnt) / cnt, sv / cnt - 1, sqrt(sw - sv * sv / cnt) / cnt,
         f1 / cnt, sqrt(f2 - f1 * f1 / cnt) / cnt, pt, tr);
}
