// Build with its digits kept (after chain and share in the box), and exact products of polynomials by floating point.
#include "../../private-batch-lookup/box/box.h"
#include "build.h"
typedef __int128 i128;
#define FOR(i, n) for (long i = 0; i < (long)(n); i++)
static Slice S;
static Par *PAR;
static Tab *T;
static int TH;
static u8 *DG, *SM, *XL; // XL[group of 8 panels][kappa][m][i][8]: the digits as Build makes them
static i64 (*RING)[9][N]; // dA0 dA1 dB0 dB1 S0 S1 rS rA rB
int lb_fault;
static int panel(int v) { return S.sparse ? S.first * 16 / (N / S.G) + v : v / S.per * (S.L / N) + S.first + v % S.per; }
void lb_open(const Slice *s, const u8 *rows, int th) {
  S = *s, TH = th;
  if (PAR && memcmp(PAR->seed, s->seed, 32)) free(PAR), PAR = 0;
  if (!PAR) PAR = par(s->seed);
  LP = s->sparse ? s->a - 11 : -1;
  if (S.held < S.R) S.held = S.R;
  T = tab(PAR, s->salt, 0, S.held, s->L, s->sparse ? 16 : N, s->G, s->k, s->seg, rows != 0);
  if (rows) FOR(r, S.held) tput(T, r, rows + r * s->L);
  T->R = S.R;
}
void lb_close(void) {
  if (T->T) free(T->T), free(T->B), free(T->A);
  if (T->c) free(T->pi), free(T->h), free(T->u);
  free(T->a);
  free(T);
  if (XL) free(XL), free(RING), XL = 0;
  trim();
}
void lb_code(const u32 **pos, const u8 **pw_) { *pos = T->pi, *pw_ = T->u; }
void lb_mask(int e, i64 *o) {
  static __thread vd *a;
  if (!a) a = al(64 * N);
  double t[N];
  if (e >= 10) uni(t, PAR->seed, 16 + S.seg, e - 10);
  double(*k)[2] = e < 5 ? PAR->k1[e] : e == 6 || e == 7 ? PAR->k2[e - 6] : PAR->ks[e & 1];
  if (e != 5) FOR(i, N) a[i] = S1(e >= 10 ? t[i] : k[i][0]);
  if (e != 5) intt(a);
  FOR(i, N) o[i] = e == 5 ? !i : a[i][0];
}
void lb_phi(const u32 *seed, i64 *phi) {
  xof(phi, 24 * N, seed, 7, 0, 0);
  FOR(i, 3 * N) phi[i] = (u64)phi[i] >> 24;
}
static inline i128 shl(i128 x, int k) { return (unsigned __int128)x << k; } // 2^k x, for either sign
static void autom(i64 *o, const i64 *a, int g) { FOR(i, N) { int e = i * g & 2 * N - 1; o[e & N - 1] = e & N ? -a[i] : a[i]; } }
static void limbs(u8 *o, long st, i128 x, int n) {
  FOR(l, n) { int b = (x + 128 & 255) - 128; o[l * st] = b + 128; x = x - b >> 8; }
  if (x) puts("a value does not fit its limbs"), exit(2);
}
static int clip(i64 x) { return x > 127 ? 127 : x < -128 ? -128 : x; }
static void three(u8 *o, i64 x, int hi, int mid) {
  int a = clip(x + (1 << hi - 1) >> hi); x -= shl(a, hi);
  int b = clip(x + (1 << mid - 1) >> mid); x -= shl(b, mid);
  o[0] = x + 128, o[1] = b + 128, o[2] = a + 128;
}
// packing of eight panels; the same steps as chain in box.h
static void pack(void *_, int grp) {
  static __thread vd *AG, *bf, *a, *d; static __thread i64 *H;
  if (!AG) AG = al(64L * N * GS), bf = al(64 * 8 * N), a = al(N * 64), d = al(TD * N * 64), H = al(8 * N * HS);
  int nb = S.np - 8 * grp < 8 ? S.np - 8 * grp : 8;
  u64 *X = (u64 *)XL + (size_t)grp * 7 * N * N;
  FOR(l, nb) {
    hint(T, panel(8 * grp + l), H);
    for (int u = 0; u < N; u += 8) {
      FOR(c, N) { vd x; FOR(z, 8) { int e = P5[u + z & 1023]; x[z] = H[(size_t)PS[u & 1024 ? e : 2 * N - e] * HS + c]; } a[c] = x; }
      ntt(a);
      FOR(w, N) { vd x = rd(a[w]); i64 *o = (i64 *)(AG + (size_t)w * GS + u) + l; FOR(z, 8) o[8 * z] = x[z]; }
    }
  }
  FOR(s, 2) {
    FOR(k, 7) memset(X + ((size_t)k * N + 1024 * s + (k < 5 ? 1023 : 0)) * N, 128, 8 * N);
    for (int l = 1023; l >= 0; l--) {
      if ((l & 7) == 7) FOR(w, N) { int g = LG[w]; const vd *r = AG + (size_t)w * GS + ((g ^ s << 10) & 1024); FOR(z, 8) bf[z * N + w] = r[g + l - 7 + z & 1023]; }
      const vd *ag = bf + (l & 7) * N;
      if (l == 1023) { memcpy(a, ag, 64 * N); continue; }
      intt(a);
      int g = s ? 2 * N - P5[l] : P5[l];
      u64 *o = X + (size_t)(1024 * s + l) * N;
      FOR(i, N) {
        vl y = rep(a[i], OF1), r = (1 << DR - 1) - (y & (1 << DR) - 1), h = r + 16 >> 5;
        h += h > 127;
        y >>= DR;
        FOR(k, TD) { vl x = y >> ZB * k & 255; d[k * N + i] = x - 128; _mm_storel_epi64((void *)(o + (size_t)k * N * N + i), _mm512_cvtepi64_epi8(x)); }
        _mm_storel_epi64((void *)(o + 5L * N * N + N + i), _mm512_cvtepi64_epi8(r - 32 * h + 128));
        _mm_storel_epi64((void *)(o + 6L * N * N + N + i), _mm512_cvtepi64_epi8(h + 128));
      }
      FOR(k, TD) ntt(d + k * N);
      FOR(w, N) { int z = PS[EX[w] * g & 2 * N - 1]; vd x = ag[w]; FOR(k, TD) x += mw(d[k * N + w], PAR->k1[k][z][0], PAR->k1[k][z][1]); a[w] = rd(x); }
    }
    FOR(l, nb) { Blk *B = T->B + panel(8 * grp + l); double *o = s ? B->a1 : B->a0; FOR(w, N) o[w] = rd(S1(a[w][l]))[0]; }
  }
}
static void turn(void *_, int z) { // XL -> dg, 64 values of m at a time
  int grp = z / (7 * 32), k = z / 32 % 7, m0 = z % 32 * 64;
  const u8 *X = XL + (((size_t)grp * 7 + k) * N + m0) * N * 8;
  static __thread u8 b[8][64][64];
  for (int i0 = 0; i0 < N; i0 += 64) {
    FOR(m, 64) FOR(i, 64) { u64 x = ((u64 *)X)[m * N + i0 + i]; FOR(l, 8) b[l][i][m] = x >> 8 * l; }
    FOR(l, 8) if (8 * grp + l < S.np) FOR(i, 64) memcpy(DG + ((((size_t)k << S.pn) + 8 * grp + l) * N + i0 + i) * N + m0, b[l][i], 64);
  }
}
static void digits(vd *a, vd *d, i64 *d0, i64 *r, u32 *z, i64 *rem) {
  intt(a);
  FOR(i, N) {
    i64 x = rep(a[i], OF2)[0], y = (x += lb_fault == 10 && z && x < 120LL << 36 ? Q : 0) >> D2;
    d[i] = S1(d0[i] = (y & 131071) - 65536), d[N + i] = S1(d0[N + i] = (y >> 17) - 65536);
    r[i] = (x & (1 << D2) - 1) - (1 << D2 - 1);
    if (z) z[i] = y >> 3, rem[i] = 16 * (2 * (y & 7) - 7);
  }
  ntt(d), ntt(d + N);
  FOR(i, 2 * N) d[i] = rd(d[i]);
}
// exact products: eight lanes, and two polynomials in each lane, as real and imaginary parts
typedef struct { vf re, im; } cx;
static double WR[N], WI[N], ZR[N], ZI[N];
IL cx turn_(vf u, vf v, int k) { double c = WR[k], e = WI[k]; return (cx){u * c - v * e, u * e + v * c}; }
static void fwd4(cx *a, int n) { // two levels at a time, output in bit-reversed order
  if (n == 2) { cx x = a[0], y = a[1]; a[0] = (cx){x.re + y.re, x.im + y.im}, a[1] = (cx){x.re - y.re, x.im - y.im}; return; }
  int q = n / 4, s = N / n;
  FOR(j, q) {
    cx x0 = a[j], x1 = a[j + q], x2 = a[j + 2 * q], x3 = a[j + 3 * q];
    vf ar = x0.re + x2.re, ai = x0.im + x2.im, br = x0.re - x2.re, bi = x0.im - x2.im;
    vf cr = x1.re + x3.re, ci = x1.im + x3.im, dr = x1.im - x3.im, di = x3.re - x1.re;
    a[j] = (cx){ar + cr, ai + ci}, a[j + q] = turn_(ar - cr, ai - ci, 2 * j * s);
    a[j + 2 * q] = turn_(br + dr, bi + di, j * s), a[j + 3 * q] = turn_(br - dr, bi - di, 3 * j * s);
  }
  FOR(k, 4) fwd4(a + k * q, q);
}
static void fwd(cx *a) { fwd4(a, N); }
static void inv(cx *a) {
  for (int h = 1, s = N / 2; h < N; h *= 2, s /= 2) for (int b = 0; b < N; b += 2 * h) FOR(j, h) {
    cx x = a[b + j], y = a[b + j + h]; double c = WR[j * s], e = WI[j * s]; vf u = y.re * c + y.im * e, v = y.im * c - y.re * e;
    a[b + j] = (cx){x.re + u, x.im + v}; a[b + j + h] = (cx){x.re - u, x.im - v}; }
}
static void both(cx *c, cx *n) { // transforms for X^n - 1 and X^n + 1 of the polynomials in c
  FOR(i, N) n[i] = (cx){c[i].re * ZR[i] - c[i].im * ZI[i], c[i].re * ZI[i] + c[i].im * ZR[i]};
  fwd(c), fwd(n);
}
typedef struct { i128 lo[N], hi[N]; } Wide;
static void back(cx *c, cx *n, int shift, Wide *o, int cnt) { // o[lane] += 2^shift (lo + X^n hi)
  inv(c), inv(n);
  FOR(i, N) {
    cx s = c[i], d = {n[i].re * ZR[i] + n[i].im * ZI[i], n[i].im * ZR[i] - n[i].re * ZI[i]};
    FOR(l, cnt) {
      i64 x = llrint((l < 8 ? s.re[l] : s.im[l - 8]) / N), y = llrint((l < 8 ? d.re[l] : d.im[l - 8]) / N);
      o[l].lo[i] += shl(x + y >> 1, shift), o[l].hi[i] += shl(x - y >> 1, shift);
    }
  }
}
static i64 cut(i64 *x, int b) { i64 p = (*x + (1LL << b - 1) & (1LL << b) - 1) - (1LL << b - 1); *x = *x - p >> b; return p; }
// o[l] += sign 2^shift in[l] key, in pieces of 18 bits
static void product(Wide *o, const i64 *const *in, int cnt, const i64 *key, int shift, int sign) {
  static __thread cx *b;
  if (!b) b = al(6 * sizeof(cx) * N);
  cx *kc = b, *kn = b + N, *c = b + 2 * N, *n = b + 3 * N, *p = b + 4 * N, *q = b + 5 * N;
  i64 any = 0;
  FOR(i, N) { i64 x = sign * key[i]; kc[i] = (cx){}; FOR(j, 4) kc[i].re[j] = cut(&x, 18); }
  both(kc, kn);
  FOR(u, 3) {
    any = 0;
    FOR(i, N) { c[i] = (cx){}; FOR(l, cnt) { i64 x = in[l][i], y; FOR(j, u + 1) y = cut(&x, u < 2 || j < 2 ? 18 : 40); if (x) any = 1; if (l < 8) c[i].re[l] = y; else c[i].im[l - 8] = y; } }
    both(c, n);
    FOR(j, 3) {
      FOR(i, N) { double x = kc[i].re[j], y = kc[i].im[j], z = kn[i].re[j], w = kn[i].im[j];
        p[i] = (cx){c[i].re * x - c[i].im * y, c[i].re * y + c[i].im * x}; q[i] = (cx){n[i].re * z - n[i].im * w, n[i].re * w + n[i].im * z}; }
      back(p, q, shift + 18 * (u + j), o, cnt);
    }
    if (!any) break;
  }
}
static void quotients(const Wide *x, u8 *o, long st) { // 7 limbs at o, 14 at o + 8
  FOR(i, N) {
    i128 z = x->lo[i] - x->hi[i];
    if (z % Q && !lb_fault) puts("an equation does not hold"), exit(2);
    limbs(o + i * st, 1, z / Q, 7), limbs(o + i * st + 8, 1, x->hi[i], 14);
  }
}
static void share_group(void *hv, int g) {
  vd *a = al(64 * N), *c = al(64 * N), *d = al(128 * N);
  i64 rem[N], key[N];
  for (int v = g * S.k; v < g * S.k + S.k && v < S.np; v++) {
    Blk *B = T->B + panel(v);
    i64(*o)[N] = RING[v];
    const Par *p = PAR;
    if (v % S.k) {
      FOR(w, N) c[w] = rd(DK(ks, w) + (lb_fault == 8) * 0x1p30), a[w] = S1(B->a0[w]) - c[w];
      digits(a, d, o[0], o[7], 0, 0);
      FOR(w, N) a[w] = rd(S1(B->a1[w]) + DK(k2, PS[2 * N - EX[w]]));
    } else FOR(w, N) c[w] = S1(B->a0[w]), a[w] = S1(B->a1[w]), o[0][w] = o[1][w] = o[7][w] = 0;
    digits(a, d, o[2], o[8], 0, 0);
    FOR(w, N) a[w] = rd(c[w] + DK(k2, w));
    digits(a, d, o[4], o[6], (u32 *)hv + g * N, rem);
    FOR(i, N) {
      u8 *s = SM + ((size_t)v * N + i) * 64;
      FOR(j, 6) three(s + 3 * j, o[j][i], 9, 2);
      FOR(j, 3) three(s + SM_RS + 3 * j, o[6 + j][i], 11, 4);
      s[SM_REM] = rem[i] + 128;
    }
    if (v % S.k) { // (c)
      Wide *x = al(sizeof *x);
      memset(x, 0, sizeof *x);
      FOR(j, 4) { const i64 *in = j < 2 ? RING[v - 1][4 + j] : o[j]; lb_mask(j < 2 ? 8 + j : 4 + j, key); product(x, &in, 1, key, 0, 1); }
      FOR(i, N) x->lo[i] -= shl(o[4][i], 19) + shl(o[5][i], 36) + o[6][i];
      quotients(x, SM + (size_t)v * N * 64 + SM_QQ, 64);
      free(x);
    }
  }
  free(a), free(c), free(d);
}
void lb_build(u8 *dg, u8 *sm, u32 *hint_) {
  FOR(i, N) WR[i] = cos(2 * M_PI * i / N), WI[i] = -sin(2 * M_PI * i / N), ZR[i] = cos(M_PI * i / N), ZI[i] = -sin(M_PI * i / N);
  int ng = (S.np + 7) / 8;
  DG = dg, SM = sm, XL = al(56L * N * N * ng), RING = al(72L * N * S.np);
  pfor(TH, ng, pack, 0);
  pfor(TH, ng * 7 * 32, turn, 0);
  pfor(TH, (S.np + S.k - 1) / S.k, share_group, hint_);
}
int lb_check_hints(const u32 *h) {
  int ok = 1;
  for (int v = 0; v < S.np; v += S.k) {
    int b = panel(v), e = S.np - v < S.k ? S.np - v : S.k;
    build(PAR, T, b, b + e, TH);
    FOR(i, N) ok &= T->B[b + e - 1].c[i] >> 3 == h[v / S.k * N + i];
    drop(T, b, b + e);
  }
  return ok;
}
#include "queries.c"
