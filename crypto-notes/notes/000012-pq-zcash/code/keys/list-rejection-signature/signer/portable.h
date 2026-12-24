// The kernels in C. kernels.py writes the same functions in Thumb-2 assembly; KERNELS lists, as bits, those that it supplies.
#ifndef KERNELS
#define KERNELS 0
#endif
#if !(KERNELS & 1)
static const u8 PASS[3][2] = {{0, D / 128 + 1}, {D / 128 + 1, 2}, {D / 128 + 3, 3}};
static void pass(i32 *a, const i32 *z, const i32 *t, int first, int n, int inv) {
  for (int b = 0; b < 1 << first; b++, t += (1 << n) - 1) for (int x = 0; x < n; x++) {
    int e = inv ? n - 1 - x : x, len = D >> (first + e + 1);
    for (int c = 0; c < 1 << e; c++) {
      i32 *p = a + ((b << e) + c) * 2 * len; i64 w = t[(1 << e) - 1 + c];
      if (inv) for (int j = 0; j < len; j++) { i32 v = p[j] - p[j + len]; p[j] += p[j + len]; p[j + len] = MONT(w * v, z); }
      else for (int j = 0; j < len; j++) { i32 v = MONT(w * p[j + len], z); p[j + len] = p[j] - v; p[j] += v; }
    }
  }
}
void ntt(i32 *a, const i32 *z) { const i32 *t = z + 2; for (int i = 0; i < 3; i++) { pass(a, z, t, PASS[i][0], PASS[i][1], 0); t += ((1 << PASS[i][1]) - 1) << PASS[i][0]; } }
void intt(i32 *a, const i32 *z) { const i32 *t = z + 2; for (int i = 2; i >= 0; i--) { pass(a, z, t, PASS[i][0], PASS[i][1], 1); t += ((1 << PASS[i][1]) - 1) << PASS[i][0]; } }
#endif
#if !(KERNELS & 2)
void mac(i32 *o, const i32 *a, const i32 *y, const i32 *z) {
  for (int i = 0; i < D; i++) { i64 t = 0; for (int j = 0; j < L1; j++) t += (i64)a[i * L1 + j] * y[j * D + i]; o[i] = MONT(t, z); }
}
#endif
#if !(KERNELS & 4)
static u64 terms(const u8 *p, const u32 *t, u16 *mark, u32 epoch) {   // the sum of a query's table entries, and (high word) the bytes read
  const u8 *q = p + (D == 256) * 8; u32 lo = 0, hi = 0;
  for (int i = 0; i < K; i++) {
    u32 b; do b = *q++; while (mark[b & (D - 1)] == epoch);
    mark[b & (D - 1)] = epoch; u32 v = t[D == 128 ? b : 2 * b + (p[i / 32 * 4 + 3 - i % 32 / 8] >> (7 - i % 8) & 1)]; lo += v; hi += v >> 16;
  }
  STAT(repeats += q - p - (D == 256) * 8 - K);
  return (u16)lo | hi << 16 | (u64)(q - p) << 32;
}
void scan(struct pick *k, const u8 *p, u32 n, u32 end) {
  for (; n < end; n++, p += PART) {
    u64 v = terms(p, k->table, k->mark, ++k->epoch);
    if (v >> 32 > PART) { STAT(longs++); v = terms(extend(p, n, 128), k->table, k->mark, ++k->epoch); }
    if (v >> 32 > PART + MORE) v = terms(extend(p, n, 384), k->table, k->mark, ++k->epoch);
    k->sum = sat(k->sum, sat(PAIR[CELL((i32)(i16)v)], PAIR[CELL((i32)v >> 16)]));
    if (k->sum <= k->point) k->j++, k->before = k->sum;
  }
}
#endif
#if !(KERNELS & 8)
void product(u32 *m, const u32 *f, u32 n) {   // m is in [2^207, 2^208) after every 16 factors
  for (u32 i = 0; i < n; i++) {
    u32 z = __builtin_clz(f[i]), v = f[i] << z << 1; u64 c = (u64)m[0] * v >> 32; m[7] += 31 - z;
    for (int j = 0; j < 6; j++) { c += (u64)m[j + 1] * v + m[j]; m[j] = c; c >>= 32; }
    m[6] += c;
    if (i % 16 == 15) { z = 16 - __builtin_clz(m[6]); m[7] += z; for (int j = 0; j < 6; j++) m[j] = ((u64)m[j + 1] << 32 | m[j]) >> z; m[6] >>= z; }
  }
}
#endif
#if !(KERNELS & 16)
void draw1(i16 *y, u32 *r, const u32 *sign) {
  for (int i = 0; i < D; i++) {
    u32 v = r[i], x = v >= CDF[NB + 1 - (1 << NBLOG)] ? NB + 1 - (1 << NBLOG) : 0;
    for (int s = 1 << NBLOG >> 1; s; s >>= 1) x += v >= CDF[x + s] ? s : 0;
    r[i] = (CDF[x + 1] - CDF[x]) << !x;
    if (v >= CDF[NB]) x += v - CDF[NB];
    i32 m = (i32)(sign[i / 32] << i % 32) >> 31; y[i] = (x ^ m) - m;
  }
}
#endif
#if !(KERNELS & 32)
#define HI(a, b) (u32)((u64)(a) * (b) >> 32)
void draw2(i32 *u, u32 *r, u8 *w) {
  static const i8 order[8] = {-3, -2, -1, 4, 3, 2, 1, 0};
  for (int i = 0; i < D; i++) {
    u32 j = HI(u[i], JM), f[8], c[9], sum = 0, v = r[i], n = 0; i32 o;
    for (int a = 0; a < 8; a++) {
      i32 x = REP[REACH + j + order[a]] - u[i]; u64 e = (u64)((u32)x * x) * (16 * W2); u32 t = EXPT[(u32)e >> 23];
      t -= HI(t, HI((u32)e << 9, SLOPE)); sum += f[a] = (e >> 32) < 32 ? t >> (e >> 32) : 0;
    }
    u32 e = -sum, eps = e - TAIL - 16, lam = eps + HI(eps, e + HI(e, e));
    c[0] = 0; c[8] = -TAIL;
    for (int a = 0; a < 7; a++) { c[a + 1] = c[a] + f[a] + HI(f[a], lam) + 2; n += v >= c[a + 1]; }
    o = order[n]; r[i] = c[n + 1] - c[n];
    if (v >= -TAIL) { STAT(far++); v += TAIL; r[i] = v < 16 ? 8 : 1; o = v < 8 ? -4 : v < 16 ? 5 : v & 1 ? 6 + (v - 16) / 2 : -5 - (i32)(v - 16) / 2; }
    o += j; u[i] = REP[REACH + o] - u[i]; w[i] = o + (o >> 31 & J) - ((J - 1 - o) >> 31 & J);
  }
}
#endif
#if !(KERNELS & 64)
#define SPARSE(f, T) void f(u32 *o, const u8 *v, const u16 *off) { T t[D] = {0}; for (int a = 0; a < K; a++) for (int i = 0; i < D; i++) t[i] += ((const T *)(v + off[a]))[i]; copy(o, t, sizeof t); }
SPARSE(sparse8, i8) SPARSE(sparse16, i16) SPARSE(sparse32, i32)
#endif
#if !(KERNELS & 128)
void join(i32 *u, const i32 *o, const i32 *minus) { for (int a = 0; a < D; a++) u[a] = modq(mont((i64)o[a] * RQ + (i64)lift(o[a], u[a]) * P0Q, Q, QINV) + Q - minus[a]); }
void gather(i32 *g, const i32 *a, const i32 *b, const i32 *z) { for (int i = 0; i < D; i++) g[i] += MONT((i64)a[D - 1 - i] * b[i], z); }
void load16(i32 *o, const i16 *x) { for (int i = 0; i < D; i += 2) { u32 v = *(const u32 *)(x + i); o[i] = (i16)v; o[i + 1] = (i32)v >> 16; } }
void horner(u32 *o, u32 len, u32 m, u32 c) { for (u32 a = 0; a < len; a++) { u64 t = (u64)o[a] * m + c; o[a] = t; c = t >> 32; } }
void stream(u32 *o, const u32 *cv, u32 n) { static const u32 zero[16]; b3_short(o, cv, zero, n, B3_LF(64, B3_END | B3_ROOT | B3_WIDE)); }
#endif
