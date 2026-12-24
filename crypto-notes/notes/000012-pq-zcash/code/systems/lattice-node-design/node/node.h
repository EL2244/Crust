// prover, decider, setup
#pragma once
#include "verifier.h"
#include "mask_kernels.h"
#include "poseidon_constants.h"
#ifndef LMV
#define LMV .2810
#endif
// modes: 0 public, 1 blind (A), 2 release (B)
int MD = 0, natt;
Rng RG;
const double SX = 154, S0 = 8750, OP2 = 4250, OPZ = 32, LM = LMV;
int16_t *c16[K], *cbuf, *y0c;
static bool top0(const F* x, int n) {
  u64 t = 0;
  for (int i = 0; i < n; i++) t |= x[i].l[3];
  return !(t >> 62);
}
u64 DEL = 0, MT;
Bld B;
F RC[320], MX[25], PV[224], PU[224], PH[16], RCZ[96], IS[2][5], IV, C5_96, VK, ITW[64], I64;
int8_t CH[2][NCE * 96];
void intt64(F* a) {
  for (int l = 1; l < 64; l *= 2) {
    int k = 32 / l;
    for (int s = 0; s < 64; s += 2 * l) {
      F z = ITW[k++];
      for (int j = s; j < s + l; j++) {
        F x = a[j], y = a[j + l];
        a[j] = x + y;
        a[j + l] = (x - y) * z;
      }
    }
  }
  for (int i = 0; i < 64; i++) a[i] *= I64;
}
static F pev(const F* s, int n, const F& x) {
  F a = F0;
  for (int i = n - 1; i >= 0; i--) a = a * x + s[i];
  return a;
}
static void eqF(const F* r, int n, F* o, F s = F1) {
  if (n > 6) {
    veq(o, r, n);
    if (s != F1) vscale(o, o, s, 1 << n);
    return;
  }
  o[0] = s;
  for (int b = 0; b < n; b++)
    for (int i = 0; i < 1 << b; i++) {
      o[i + (1 << b)] = o[i] * r[b];
      o[i] -= o[i + (1 << b)];
    }
}
static void pwF(const F& x, int n, F* o, F s = F1) {
  if (n >= 64 && n % 8 == 0) {
    vpow(o, x, n);
    if (s != F1) vscale(o, o, s, n);
    return;
  }
  o[0] = s;
  for (int i = 1; i < n; i++) o[i] = o[i - 1] * x;
}
static F pev2(const F* s, int n, const F& x) {
  if (n < 256) return pev(s, n, x);
  F t[128], a = F0;
  vpow(t, x, 128);
  F y = t[127] * x;
  for (int i = (n - 1) & ~127; i >= 0; i -= 128) a = a * y + vdot(s + i, t, std::min(128, n - i));
  return a;
}
void cells(int8_t* c, const F* e, int n);
bool digits(const int16_t* z, int8_t* a, int8_t* b,
            u64& nu);  // kernels.cpp: 32 centred bytes an element; byte digits and squared norm of z
#ifdef ZEROPAD
bool PADON = 0;
#else
bool PADON = 1;
#endif
bool NDF;
int PDM, npad;
unsigned char GK[32];
u64 PSD;
Rng PR_;  // PDM bit 0: fresh pads on own lanes; bit 1: on G1, G3 (and column 0 in P)
static bool z0(const F* a, int n) {
  u64 t = 0;
  for (int i = 0; i < 4 * n; i++) t |= a->l[i];
  return !t;
}
static void padl(F* x, const F* e, int es, const F* a) {
  F d0 = a[0], d1 = a[1], d2 = a[2], d3 = a[3];
  for (int i = 0; i < NR; i++) {
    x[2 * i] = e[i * es] + d0;
    d0 += d1;
    d1 += d2;
    d2 += d3;
  }
}
static F XP_[8192];
static const F* px(const F* e, int nc, const F* a) {
  if (z0(a, 8 * nc)) return e;
  for (int s = 0; s < 2 * nc; s++) padl(XP_ + 4096 * (s >> 1) + (s & 1), e + 4096 * (s >> 1) + (s & 1), 2, a + 4 * s);
  return XP_;
}
static void cG1(int8_t* c, const Obj& o) { cells(c, px(o.G1, 2, o.pad), 8192); }
static void cG3(int8_t* c, const Obj& o) { cells(c, px(o.G3, 1, o.pad + 16), 4096); }
// bit-exact tests: integer Gram of n<=7 columns; t/64<=k0, tr G^2/64<=k1, |G|<k2 (thousandths) on columns [j0,n)
static i64 GR_[49][64];
static void gramI(const int8_t* c, int n) {
  static int32_t *T = al<int32_t>(7 * NC / 2), *M = al<int32_t>(49 * 4096);
  int nb[7];
  for (int j = 0; j < n; j++) {
    const int8_t* x = c + j * NC;
    int& b = nb[j] = 16;
    while (b && z0((const F*)(x + 8192 * b - 8192), 256)) b--;
    for (int i = 0; i < 64 * b; i++)
      for (int u = 0; u < 64; u++)
        T[(j * 1024 + i) * 64 + u] = (uint16_t)(int16_t)x[128 * i + u] | (uint32_t)(int32_t)x[128 * i + 64 + u] << 16;
  }
  memset(M, 0, 4 * 7 * n * 4096);
  for (int i0 = 0; i0 < 1024; i0 += 64)
    for (int j = 0; j < n; j++)
      for (int l = j; l < n; l++)
        if (i0 < 64 * std::min(nb[j], nb[l]))
          for (int a = 0; a < 64; a += 4) {
            int32_t* m = M + (7 * j + l) * 4096 + 64 * a;
            __m512i x[16];
            for (int e = 0; e < 16; e++) x[e] = _mm512_load_si512(m + 16 * e);
            const int32_t *p = T + (j * 1024 + i0) * 64 + a, *q = T + (l * 1024 + i0) * 64;
            for (int i = 0; i < 64; i++, p += 64, q += 64) {
              __m512i y[4];
              for (int e = 0; e < 4; e++) y[e] = _mm512_load_si512(q + 16 * e);
              for (int e = 0; e < 4; e++) {
                __m512i b = _mm512_set1_epi32(p[e]);
                for (int g = 0; g < 4; g++) x[4 * e + g] = _mm512_dpwssd_epi32(x[4 * e + g], b, y[g]);
              }
            }
            for (int e = 0; e < 16; e++) _mm512_store_si512(m + 16 * e, x[e]);
          }
  for (int j = 0; j < n; j++)
    for (int l = j; l < n; l++) {
      i64* r = GR_[7 * j + l];
      memset(r, 0, 512);
      const int32_t* m = M + (7 * j + l) * 4096;
      for (int u = 0; u < 64; u++)
        for (int x = 0; x < 64; x++)
          if (u >= x) r[u - x] += m[64 * u + x];
          else r[u - x + 64] -= m[64 * u + x];
    }
}
static bool capI(int j0, int n, const int* k) {
  typedef __int128 Z;
  static i64 cs[128];
  if (!cs[0])
    for (int i = 0; i < 128; i++) cs[i] = llround(cos(M_PI * i / 64) * (1 << 30));
  const i64 U = 5461LL * NC;
  Z t = 0, f = 0;
  for (int j = j0; j < n; j++)
    for (int l = j; l < n; l++) {
      i64* r = GR_[7 * j + l];
      for (int s = 0; s < 64; s++) f += (Z)r[s] * r[s] * (j < l ? 2 : 1);
      if (j == l) t += r[0];
    }
  if (t * 1000 > (Z)k[0] * U || f * 1000 > (Z)k[1] * U * U) return 0;
  for (int w = 1; w < 64; w += 2) {
    i64 a[7][7], b[7][7];
    for (int j = j0; j < n; j++)
      for (int l = j; l < n; l++) {
        Z x = 0, y = 0;
        for (int s = 0; s < 64; s++) {
          x += (Z)GR_[7 * j + l][s] * cs[w * s & 127];
          y += (Z)GR_[7 * j + l][s] * cs[(w * s + 96) & 127];
        }
        a[j][l] = (j == l ? k[2] * U / 1000 : 0) - (i64)(x >> 30);
        b[j][l] = j == l ? 0 : -(i64)(y >> 30);
      }
    for (int p = j0; p < n; p++) {
      i64 d = a[p][p];
      if (d <= 0) return 0;
      for (int j = p + 1; j < n; j++)
        if ((Z)a[p][j] * a[p][j] + (Z)b[p][j] * b[p][j] > (Z)d * a[j][j]) return 0;
      for (int j = p + 1; j < n; j++)
        for (int l = j; l < n; l++) {
          a[j][l] -= ((Z)a[p][j] * a[p][l] + (Z)b[p][j] * b[p][l]) / d;
          if (l > j) b[j][l] -= ((Z)a[p][j] * b[p][l] - (Z)b[p][j] * a[p][l]) / d;
        }
    }
  }
  return 1;
}
int OI[3] = {4200, 5000, 1840}, SI[3] = {2050, 2200, 1800}, CI[3] = {3300, 20000, 6000};
const int NSM = 128;
static void spec2(const Col* c, int k, const double* wt, double* x, double cap);
static bool fpass(const int8_t* c, int n, const int* k) {
  const double U = 5.461 * .999 * NC;
  Col d[7];
  int m = 0;
  for (int j = 0; j < n; j++)
    if (!z0((const F*)(c + j * NC), 4096)) d[m++] = c + j * NC;
  if (!m) return 1;
  double x[4];
  spec2(d, m, 0, x, k[2] * U);
  return x[0] <= 64 * k[0] * U && x[1] <= 64 * k[1] * U * 5461. * NC && x[2] <= k[2] * U;
}  // float upper bounds .1% inside the caps imply the integer test
static bool capc(const int8_t* t, int n, const int* k) {
  if (fpass(t, n, k)) return 1;
  gramI(t, n);
  return capI(0, n, k);
}
static bool admo(const Obj& o) {
  static int8_t* t = al<int8_t>(5 * NC);
  u64 nu;
  if (!digits(o.z, t, t + NC, nu)) return 0;
  cG1(t + 2 * NC, o);
  cG3(t + 4 * NC, o);
  return capc(t, 5, OI);
}  // the five columns a parent inherits; slot-free, set-free
static bool adms(const F* s) {
  static int8_t* t = al<int8_t>(2 * NC);
  cells(t, s, 8192);
  return capc(t, 2, SI);
}  // a public set
static bool admc(const F* s) {
  static int8_t* t = al<int8_t>(NC);
  cells(t, s, 4096);
  gramI(t, 1);
  return capI(0, 1, CI);
}  // one named column, integers only (consensus)
static int nzw(const F* s) {
  int n = 0;
  for (int i = 0; i < 8192; i++) n += s[i] != F0;
  return n;
}
static void bitcol(int8_t* c, const u64* b) {
  for (int i = 0; i < NR; i++) _mm512_storeu_si512(c + 64 * i, _mm512_maskz_set1_epi8(b[i], 1));
}
static void prs(const F* w, const F* f, int st, int lo, int hi, F& c0, F& c2) {
  F a, b;
  if (st == 1) vpair(w + 2 * lo, f + 2 * lo, hi - lo, &a, &b, 0);
  else vrows(w + 2 * lo * st, f + 2 * lo * st, st, hi - lo, &a, &b);
  c0 += a;
  c2 += b;
}
static void fld(F* w, int st, int lo, int hi, const F& r) {
  if (st == 1) vfold(w + lo, w + 2 * lo, hi - lo, r);
  else vfoldrows(w + lo * st, w + 2 * lo * st, st, hi - lo, r);
}
static F dot(const F* a, const F* b, int n) { return vdot(a, b, n); }
// wiring polynomial M_t(x;i,s), x=(h,k) 8+7 bits. Blocks (t,h) with generic entries; permutation blocks are sc(pi) x
// base(k)
static std::vector<int> BT, BH, IT;
static F LT[96][96], *lE, *lE0, *lQ, *lL, *gb, *vJ[2], *eE, *eQ, *eL, *TE;
static int8_t *col[K], *gout;
struct Pl {
  std::vector<int> nn, pa, e1, e2;
  std::vector<F> pc;
};
static Pl PL[NID];
static F *PO = al<F>(2 * SBN + 4200) + 7, *PQ = al<F>(SBN + 8);
static __m512i *XZ = al<__m512i>(NXE), *GZ = al<__m512i>(2 * SBN + 4200);
static void plan() {
  static F vk;
  if (vk == VK) return;
  vk = VK;
  for (int id = 0; id < NID; id++) {
    const Stp& s = SR[id];
    Pl& p = PL[id];
    p = Pl();
    int w = w8(s), m = s.nd.size();
    std::vector<int> u(w + m + 1), x(w + m + 1);
    for (auto& n : s.nd)
      if (n.op < O_LV) u[n.a] = u[n.b] = 1;
    for (int i = 1; i <= m; i++) {
      auto& n = s.nd[i - 1];
      if (u[w + i] || n.op >= O_LV || n.op == O_DBL || n.op == O_M5) {
        u[w + i] = 1;
        p.nn.push_back(i);
      } else if (n.op >= O_CM) {
        x[w + i] = w + m + 1 + p.pa.size();
        p.pa.push_back(n.a);
        p.pc.push_back(s.cs[n.c]);
      }
    }
    auto o = s.o;
    std::sort(o.begin(), o.end());
    for (auto& e : o) {
      int k = e.second;
      if (k <= w || u[k] || s.nd[k - w - 1].op == O_CM) {
        p.e1.push_back(e.first);
        p.e1.push_back(x[k] ? x[k] : k);
      } else {
        auto& n = s.nd[k - w - 1];
        for (int y : {e.first, x[k] ? x[k] : n.a, n.b, n.op == O_SUB ? 255 : 0}) p.e2.push_back(y);
      }
    }
  }
}
static inline __m512i z8(const F& a) { return _mm512_cvtepu32_epi64(_mm256_loadu_si256((const __m256i*)&a)); }
static void zredN(F* o, __m512i* z, int n) {
  static const F k = fu(1 << 20) * F{{0, 0, 0, P3}};
  for (int i = 0; i < n; i++) {
    const i64* t = (const i64*)(z + i);
    F h, m;
    __int128 c = 0;
    for (int j = 0; j < 4; j++) {
      c += t[2 * j] + ((__int128)t[2 * j + 1] << 32);
      h.l[j] = c;
      c >>= 64;
    }
    i64 x = (i64)c * 4 + (h.l[3] >> 62);
    h.l[3] &= P3 - 1;
    __int128 d = (__int128)h.l[0] - (__int128)x * P0;
    m.l[0] = d;
    d = (d >> 64) + h.l[1] - (__int128)x * P1;
    m.l[1] = d;
    d = (d >> 64) + h.l[2];
    m.l[2] = d;
    m.l[3] = (d >> 64) + h.l[3];
    if (__builtin_expect(m.l[3] >> 62, 0)) {
      u64 y = x + (1 << 20);
      u128 e = (u128)y * P0;
      m.l[0] = e;
      e = (e >> 64) + (u128)y * P1;
      m.l[1] = e;
      m.l[2] = e >> 64;
      m.l[3] = 0;
      m = h - m - k;
    }
    o[i] = m;
    z[i] = _mm512_setzero_si512();
  }
}
static void rfwd(const F* er, const F* rv) {
  plan();
  F* o = PO;
  o[0] = F0;
  for (int id = 0; id < NID; id++) {
    const Stp& s = SR[id];
    const Pl& p = PL[id];
    int w = w8(s), k = p.pa.size();
    vscale(o + 1, er, rv[id], w);
    for (int i : p.nn) {
      const Nd& n = s.nd[i - 1];
      F& q = o[w + i];
      switch (n.op) {
        case O_LV: q = Lp[n.b][n.a] * Lk[n.b]; break;
        case O_MX: q = MXV[n.a]; break;
        case O_ADD: q = o[n.a] + o[n.b]; break;
        case O_SUB: q = o[n.a] - o[n.b]; break;
        case O_DBL: q = o[n.a] + o[n.a] + o[n.b]; break;
        case O_M5: {
          F t = o[n.a] + o[n.a];
          q = t + t + o[n.a] + o[n.b];
          break;
        }
        case O_CM: q = o[n.a] * s.cs[n.c]; break;
        default: q = o[n.a] * s.cs[n.c] + o[n.b];
      }
    }
    F* q = o + w + s.nd.size() + 1;
    for (int j = 0; j < k; j++) q[j] = o[p.pa[j]];
    vmul(q, q, p.pc.data(), k);
    for (const int *e = p.e1.data(), *f = e + p.e1.size(); e < f; e += 2)
      XZ[*e] = _mm512_add_epi64(XZ[*e], z8(o[e[1]]));
    for (const int *e = p.e2.data(), *f = e + p.e2.size(); e < f; e += 4) {
      __m512i a = _mm512_add_epi64(XZ[*e], z8(o[e[1]])), b = z8(o[e[2]]);
      XZ[*e] = _mm512_mask_sub_epi64(_mm512_add_epi64(a, b), e[3], a, b);
    }
  }
  zredN(B.xe, XZ, NXE);
}
static void rbwd() {
  plan();
  __m512i* g = GZ;
  const F* x = B.xe;
  for (int id = 0; id < NID; id++) {
    const Stp& s = SR[id];
    const Pl& p = PL[id];
    int w = w8(s), m = s.nd.size(), k = p.pa.size();
    if (p.e1.size() + p.e2.size() + 8 * p.nn.size() > 60000 || s.o.size() < 500) {
      sbwd(s, x, lV + id * NR);
      continue;
    }
    for (const int *e = p.e1.data(), *f = e + p.e1.size(); e < f; e += 2)
      g[e[1]] = _mm512_add_epi64(g[e[1]], z8(x[*e]));
    for (const int *e = p.e2.data(), *f = e + p.e2.size(); e < f; e += 4) {
      __m512i a = z8(x[*e]);
      g[e[1]] = _mm512_add_epi64(g[e[1]], a);
      __m512i b = g[e[2]];
      g[e[2]] = _mm512_mask_sub_epi64(_mm512_add_epi64(b, a), e[3], b, a);
    }
    zredN(PQ, g + w + m + 1, k);
    vmul(PQ, PQ, p.pc.data(), k);
    for (int j = 0; j < k; j++) g[p.pa[j]] = _mm512_add_epi64(g[p.pa[j]], z8(PQ[j]));
    for (int j = p.nn.size(); j--;) {
      int i = p.nn[j];
      const Nd& n = s.nd[i - 1];
      F y, t;
      zredN(&y, g + w + i, 1);
      if (n.op >= O_LV) {
        (n.op == O_LV ? lX[n.b * LS + n.a] : MXG[n.a]) += y;
        continue;
      }
      t = n.op >= O_CM ? y * s.cs[n.c] : n.op == O_DBL ? y + y : n.op == O_M5 ? y + y + y + y + y : y;
      g[n.a] = _mm512_add_epi64(g[n.a], z8(t));
      if (n.op != O_CM) g[n.b] = _mm512_add_epi64(g[n.b], z8(n.op == O_SUB ? -y : y));
    }
    zredN(lV + id * NR, g + 1, w);
    g[0] = _mm512_setzero_si512();
  }
}
static int NA[2];
struct Reg {
  F rv[NID + NXL], er[NR], rp[S + 8], sc[256], base[128], bD[128], *v, *G = 0;
#ifdef NOCAP
  void init(const F* r, const F& rho, F* o) {
    v = o;
    eqF(r, LN, er);
    pwF(rho, S, rp);
    pwF(rho, NID + NXL, rv, rp[S - 1] * rho);
    lanefwd(er, r, rv + NID);
    rfwd(er, rv);
    rp[S] = F0;
    for (int u = 61; u >= 0; u--) rp[S] = dbl(rp[S], rp[SE + u]);
    rp[S + 1] = dbl(rp[S - 1], rp[S - 2]);
    for (int s = 0; s < 16; s++) vscale(TE + s * NR, er, rp[s], NR);
    for (int i = QS; i < QR; i++) vscale(TE + 16 * NR + 64 * (i - 768), rp + SE, er[i], 64);
    B.fwd(v, [&](int i, int s) {
      return s < 16 ? TE[s * NR + i] : s >= SE && s < S ? TE[16 * NR + 64 * (i - 768) + s - SE] : er[i] * rp[s];
    });
    F lo[16], hi[128], z[8] = {};
    eqF(r, 4, lo);
    eqF(r + 4, 7, hi);
    for (int k = 0; k < 96; k++) base[k] = lo[(k & 31) >> 1] * rp[2 * (k >> 5) + (k & 1)];
    for (int k = 0; k < 256; k++) sc[k] = B.act[k] ? hi[k & 127] * rp[16 + 6 * (k >> 7)] : F0;
    ptrace(z, 0, [&](int k, const F& a) {
      bD[k] = a;
      return base[k];
    });
    if (!G) G = al<F>(1024 * 128);
    for (size_t i = 0; i < BT.size(); i++) {
      const int* x = &B.m[BT[i]][128 * BH[i]];
      F* g = G + 128 * i;
      for (int k = 0; k < 128; k++) g[k] = v[x[k]];
    }
  }
#else
  void init(const F* r, const F& rho, F* o) {
    v = o;
    eqF(r, LN, er);
    pwF(rho, S, rp);
    pwF(rho, NID + NXL, rv, rp[S - 1] * rho);
    lanefwd(er, r, rv + NID);
    rfwd(er, rv);
    rp[S] = F0;
    for (int u = 61; u >= 0; u--) rp[S] = dbl(rp[S], rp[SE + u]);
    rp[S + 1] = dbl(rp[S - 1], rp[S - 2]);
    for (int s = 0; s < 16; s++) vscale(TE + s * NR, er, rp[s], NR);
    for (int i = QS; i < QR; i++) vscale(TE + 16 * NR + 64 * (i - QS), rp + SE, er[i], 64);
    B.fwd(v, [&](int i, int s) {
      return s < 16 ? TE[s * NR + i] : s >= SE && s < S ? TE[16 * NR + 64 * (i - QS) + s - SE] : er[i] * rp[s];
    });
    F lo[16], hi[128], z[8] = {};
    eqF(r, 4, lo);
    eqF(r + 4, 7, hi);
    for (int k = 0; k < 96; k++) base[k] = lo[(k & 31) >> 1] * rp[2 * (k >> 5) + (k & 1)];
    for (int k = 0; k < 256; k++) sc[k] = B.act[k] ? hi[k & 127] * rp[16 + 6 * (k >> 7)] : F0;
    ptrace(z, 0, [&](int k, const F& a) {
      bD[k] = a;
      return base[k];
    });
    if (!G) G = al<F>(1024 * 128);
    for (size_t i = 0; i < BT.size(); i++) {
      const int* x = &B.m[BT[i]][128 * BH[i]];
      F* g = G + 128 * i;
      for (int k = 0; k < 128; k++) g[k] = v[x[k]];
    }
  }
#endif
  void chi(const F* w, const F& al, F* o) {
    static F wt[1024];
    F ap[7];
    pwF(al, 7, ap);
    int n = BT.size();
    for (int i = 0; i < n; i++) wt[i] = ap[BT[i]] * w[BH[i]];
    F a[12], b[12], cD[96];
    for (int q = 0; q < 12; q++) {
      Acc t, s;
      for (int i = 0; i < 64; i++) {
        int h = 4 * i + (q & 3), j = (i & 31) + 32 * (q >> 2) + 4 * (i & 32);
        if (B.act[h]) {
          t.mac(w[j], sc[h]);
          s.mac(w[j], v[B.po[h]]);
        }
      }
      a[q] = t.red();
      b[q] = s.red();
    }
    for (int k = 0; k < 96; k++) cD[k] = bD[k] + ap[3] * base[k];
    for (int k = 0; k < 128; k++) {
      Acc t;
      for (int q = 0; q < 3; q++) {
        t.mac(a[4 * q + (k >> 5)], cD[32 * q + (k & 31)]);
        t.mac(b[4 * q + (k >> 5)], RCZ[32 * q + (k & 31)]);
      }
      if ((k & 31) < 5)
        for (int i = 0; i < 64; i++)
          if (B.act[4 * i + (k >> 5)]) {
            int j = (i & 31) + 4 * (i & 32);
            t.mac(w[j], v[B.m[0][128 * j + k]]);
          }
      o[k] = t.red();
      if (k % 32 == 0) {
        Acc u;
        for (int h = 0; h < 256; h++) u.mac(w[h], v[B.m[6][128 * h + k]]);
        o[k] += ap[6] * u.red();
      }
    }
    for (int i = 0; i < n; i += 32) {
      const F* x[32];
      int m = std::min(32, n - i);
      for (int s = 0; s < m; s++) x[s] = G + 128 * (i + s);
      vlin(o, x, wt + i, m, 128, 1, 1);
    }
  }
  void clo(const F* w, F o[7][256]) {
    F a[12], b[12], c[12];
    for (int q = 0; q < 12; q++) {
      const F* x = w + 32 * (q & 3);
      int y = 8 * (q & 12);
      a[q] = dot(x, bD + y, 32);
      b[q] = dot(x, RCZ + y, 32);
      c[q] = dot(x, base + y, 32);
    }
    memset(o, 0, 32 * 7 * 256);
    for (size_t i = 0; i < BT.size(); i++) o[BT[i]][BH[i]] = dot(w, G + 128 * i, 128);
    for (int h = 0; h < 256; h++) {
      Acc u;
      for (int k = 0; k < 128; k += 32) u.mac(w[k], v[B.m[6][128 * h + k]]);
      o[6][h] = u.red();
      int q = h >> 5 & 3;
      if (q < 3) {
        Acc t, y;
        for (int i = 0; i < 4; i++) {
          int j = (h & 128) + 4 * (h & 31) + i;
          if (!B.act[j]) continue;
          t.mac(sc[j], a[4 * q + i]);
          t.mac(b[4 * q + i], v[B.po[j]]);
          y.mac(sc[j], c[4 * q + i]);
          if (!q)
            for (int k = 32 * i; k < 32 * i + 5; k++) t.mac(w[k], v[B.m[0][128 * h + k]]);
        }
        o[0][h] = t.red();
        o[3][h] = y.red();
      }
    }
  }
};
#ifdef NOCAP
static void lam(const F* rx, const F& al) {
  F lo[128], hi[256], ap[7], g[128], bG[128], sh = F0;
  eqF(rx, 7, lo);
  eqF(rx + 7, 8, hi);
  pwF(al, 7, ap);
  memset(lQ, 0, 32 * 256 * 64);
  memset(lL, 0, 64 * NR);
#else
static void lam(const F* rx, const F& al) {
  F lo[128], hi[256], ap[7], g[128], bG[128], sh = F0;
  eqF(rx, 7, lo);
  eqF(rx + 7, 8, hi);
  pwF(al, 7, ap);
  memset(lQ, 0, 32 * (QR - QS + 2) * 64);
  memset(lL, 0, 64 * NR);
#endif
  for (size_t i = 0; i < BT.size(); i++) {
    const int* x = &B.m[BT[i]][128 * BH[i]];
    for (int k = 0; k < 128; k++) __builtin_prefetch(gb + x[128 + k]);
    vscale(g, lo, ap[BT[i]] * hi[BH[i]], 128);
    for (int k = 0; k < 128; k++)
      if (x[k]) gb[x[k]] += g[k];
  }
  for (int x = 0; x < 32 * B.NG; x += 32) gb[B.m[6][x]] += ap[6] * hi[x >> 7] * lo[x & 127];
  {
    F k5[32], kq[4], y[8];
    eqF(rx, 5, k5);
    eqF(rx + 12, 2, kq);
    for (int k = 0; k < 96; k++) lo[k] = k5[k & 31] * kq[k >> 5];
    memcpy(y, rx + 5, 224);
    y[7] = rx[14];
    eqF(y, 8, hi);
  }
  for (int k = 0; k < 96; k++) {
    int a = (k + 1) & ~7, b = k < 15 ? 24 : k < 76 ? 88 : 96;
    bG[k] = (k > 90 ? F0 : dot(LT[k] + a, lo + a, b - a)) + ap[3] * lo[k];
  }
  sh = dot(lo, RCZ, 96);
  for (int h = 0; h < 256; h++)
    if (B.act[h]) {
      gb[B.po[h]] += sh * hi[h];
      for (int k = 0; k < 5; k++) gb[B.m[0][prow(h >> 7, h & 127, k)]] += hi[h] * lo[k];
      vscale(g, bG, hi[h], 96);
      F* e = lE0 + 16 * (h & 127) * SE + 16 + 6 * (h >> 7);
      for (int k = 0; k < 48; k++) memcpy(e + (k & 15) * SE + 2 * (k >> 4), g + 2 * k, 64);
    }
  B.bwd(gb, lE0, lQ, lL);
  memset(lX, 0, 32 * NXL * LS);
  memset(MXG, 0, 32 * nmx);
  rbwd();
  for (auto& m : MC) m.bw(MXG + m.o, lX);
}
static void pre2(const F* u, F* t) {
  prehash(u, 256, 0, t);
  prehash(u + 256, 256, 1024, t + 64);
}
#ifdef NOCAP
static void q8() {
  memcpy(lQ + 192, lQ, 32 * 64);
  memset(lQ, 0, 32 * 192);
  memset(lQ + 256, 0, 32 * 256);
}
#else
static void q8(F* q = lQ) { memset(q + 64, 0, 32 * 192); }
static int nqp(int b) { return b < 9 ? ((QR - QS - 1) >> (b + 1)) + 1 : NR >> (b + 1); }
#endif
static inline F& XE(int e) { return B.E[(e >> 1) * SE + 12 + (e & 1)]; }
static int top(const F* s, int n) {
  while (--n && s[n] == F0);
  return n;
}
static F opn(int i, const F& x) {
  const F* s = ST_[OPC[i] / 2] + 4096 * (i & 1);
  return x == F0 ? s[0] : pev2(s, top(s, 4096) + 1, x);
}
const int16_t* ZFREE[2];
static F BG1[8192];
struct Patch {
  int j, i, u;
  F d;
};
std::vector<Patch> PT;  // field-valued corrections of single cells (values that overflow 16 bits)
#ifdef NOCAP
i64 (*grind)(const int8_t*);
const int NGR = 64;
int bestno;
static int best(Sp<F> s0, const F* T) {
  F x[12];
  pk3(T, x);
  s0.ab(x, 8);
  i64 b = 0;
  for (int n = 0; n < NGR; n++) {
    Sp<F> s = s0;
    x[11] = fu(n);
    s.ab(x + 8, 4);
    s.sq();
    int8_t c[480];
    u64 t;
    for (int i = 0; i < 5; i++) cdig(s.sq(), c + 96 * i, t);
    for (auto& v : c) v -= 2;
    i64 m = grind(c);
    if (!n || m < b) b = m, bestno = n;
  }
  return bestno;
}
#else
i64 (*grind)(const int8_t*);
const int NGR = 64;
int bestno;
static int best(Sp<F> s0, const F* T) {
  F x[12];
  pk3(T, x);
  s0.ab(x, 8);
  i64 mr[64];
  for (int n = 0; n < NGR; n++) {
    Sp<F> s = s0;
    x[11] = fu(n);
    s.ab(x + 8, 4);
    s.sq();
    int8_t c[480];
    u64 t;
    for (int i = 0; i < 5; i++) cdig(s.sq(), c + 96 * i, t);
    for (auto& v : c) v -= 2;
    mr[n] = grind(c);
  }
  for (u64 k = 0; ~k; k |= 1ULL << bestno) {
    bestno = -1;
    for (int n = 0; n < NGR; n++)
      if (!(k >> n & 1) && (bestno < 0 || mr[n] < mr[bestno])) bestno = n;
    if (bestno < 0) break;
    Sp<F> s = s0;
    x[11] = fu(bestno);
    s.ab(x + 8, 4);
    s.sq();
    int8_t c[NCE * 96];
    u64 t;
    for (int i = 0; i < NCE; i++) cdig(s.sq(), c + 96 * i, t);
    for (auto& v : c) v -= 2;
    if (cfil(c)) return bestno;
  }
  return bestno = 0;
}  // least merit among the nonces that pass the coin cap
#endif
bool force = 0;
int lastno;
static void pcom(F* U, int j0, int j1) {
  for (auto& p : PT)
    if (p.j >= j0 && p.j < j1)
      for (int o = 0; o < 4; o++) {
        F a[64];
        for (int u = 0; u < 64; u++) {
          F x = KA[(o * NR + p.i) * 64 + u] * p.d;
          if (u + p.u < 64) a[u + p.u] = x;
          else a[u + p.u - 64] = -x;
        }
        ntt64(a);
        for (int u = 0; u < 64; u++) U[256 * p.j + 64 * o + u] += a[u];
      }
}
static bool nz(const void* p, int n) {
  const __m512i* x = (const __m512i*)p;
  for (n /= 64; n--; x++) {
    __m512i y = _mm512_loadu_si512(x);
    if (_mm512_test_epi64_mask(y, y)) return 1;
  }
  return 0;
}
static void evZ(const Col* c, int k, const F* w, F* V) {
  for (int j = 0; j < k; j++)
    if (nz(c[j], NC)) evalV(c + j, 1, w, V + 64 * j);
    else memset(V + 64 * j, 0, 2048);
}
static F CK[7];
static F ctag(const Obj& o) {
  if (CK[0] == F0) {
    FILE* f = fopen("/dev/urandom", "r");
    if (!f || fread(CK, 32, 7, f) != 7) abort();
    fclose(f);
    for (auto& x : CK) x.l[3] &= P3 - 1;
    CK[6].l[0] |= 1;
  }
  F s = CK[0] + CK[1] * fu(o.hu) + chkU(o.Uy) + CK[2] * chkU(o.T);
  for (int i = 0; i < 3; i++) s += CK[3 + i] * chkU(o.UG + 256 * i);
  return s;
}  // tag of the cache under keys of this process
// last move: V, mu, beta, stage 3, coins, fold
static F UY2[512];
int8_t CB[64 * K];
u64 QB[NR];
const int ZL = 32640;
static int32_t* zA = al<int32_t>(NC);
static inline void masked(const F* e, int stride, int16_t* c) {  // a masked column that reads e[0], e[stride], ...
  sampE(RG, e, stride, SX, c);
#ifdef HOOKS
  Masked l = {e, stride};
  HOOK_AT(AT_CARRIES, c, &l);
#endif
}
static const char* finish(Sp<F>& sp, const F* r, Obj& o) {
  if (MD == 2) PT.clear();
  static F er[NR], T[64], U[256], Ub[256];
  static int32_t* z = al<int32_t>(NC);
  eqF(r, LN, er);
  const F* sg = o.G1 + SG;
  if (MD == 2) {
    evalV16(c16, jP, er, o.G3);
    evalV((Col*)col + jP, 4, er, o.G3 + 64 * jP);
    evalV16(c16 + jS, 4, er, o.G3 + 64 * jS);
    evalV((Col*)col + jS + 4, 5, er, o.G3 + 64 * (jS + 4));
  } else evZ((Col*)col, K, er, o.G3);
  for (auto& p : PT) o.G3[64 * p.j + p.u] += er[p.i] * p.d;
  memcpy(o.G3 + 64 * K, lE, 32 * SE);
  for (int u = 0; u < 64; u++) {
    F& x = lL[u > 61];
    o.G3[64 * K + SE + u] = lQ[u] + x;
    x += x;
  }
  for (int i = 0; i < NID; i++) o.G3[64 * K + S + i] = dot(er, lV + i * NR, (SR[i].nw + 7) & ~7);
  for (int l = 0; l < NXL; l++) o.G3[64 * K + S + NID + l] = dot(er, lX + l * LS, NR);
  rowsB(er, o.G3 + 64 * K + SM);
  HOOK_AT(AT_G3, o.G3, &o);
  auto coin = [&](Sp<F> s, int8_t* c) {
    s.abT(T, &o.nonce);
    s.sq();
    bool ok = 1;
    u64 t;
    for (int x = 0; x < NCE; x++) ok &= cdig(s.sq() + sg[33 + x], c + 96 * x, t);
    for (int i = 0; i < NCE * 96; i++) c[i] -= 2;
    HOOK_AT(AT_C, c, &o);
    return ok;
  };
  auto out = [&]() {
    u64 nu = 0;
    int lo = 0, hi = 0;
    for (int i = 0; i < NC; i++) {
      z[i] += y0c[i];
      nu += (i64)z[i] * z[i];
      lo = std::min(lo, z[i]);
      hi = std::max(hi, z[i]);
      o.z[i] = z[i];
    }
    return lo >= -32768 && hi < 32640 && nu <= BZ2;
  };
  if (MD == 1) {
    int8_t c[NCE * 96];
    o.nonce = F0;
    memcpy(y0c, cbuf, 2 * NC);
    memcpy(o.G3 + O0, UY2, 8192);
    evalV16(&y0c, 1, er, o.G3 + O0 + 256);
    o.G3[4094] = RG.f();
    o.G3[4095] = RG.f();
    HOOK_AT(AT_FREE, o.G3 + 4094, 0);
    int16_t* g[2] = {o.gm + 4 * NC, o.gm + 5 * NC};
    for (int j = 0; j < 2; j++) masked(o.G3 + j, 2, g[j]);
    commit16(g, 2, o.UX + 1024);
    prehash(o.UX + 1024, 256, 1024, T);
    memcpy(o.T + 192, T, 2048);
    prehash(o.UX + 1280, 256, 1024, o.Tx + 192);
    sp.abT(o.Tx + 192);
#ifdef NOCAP
    if (!top0(o.UX, 1536) || !coin(sp, c)) return "restart";
    fold((Col*)col, K, c, z);
    out();
    u64 nu = 0;
    o.np = 0;
    for (int i = 0; i < NC; i++) {
      nu += (i64)z[i] * z[i];
      if (abs(z[i]) >= ZL) {
        if (o.np == NPC) return "A overflow";
        o.pi[o.np] = i;
        o.pz[o.np++] = z[i];
        o.z[i] = 0;
      }
    }
    return nu <= BZ2 ? 0 : "A overflow";
  }
#else
    if (!top0(o.UX, 1536) || !coin(sp, c) || !cfil(c)) return "restart";
    fold((Col*)col, K, c, z);
    out();
    u64 nu = 0;
    o.np = 0;
    for (int i = 0; i < NC; i++) {
      nu += (i64)z[i] * z[i];
      if (abs(z[i]) >= ZL) {
        if (o.np == NPC) return "A overflow";
        o.pi[o.np] = i;
        o.pz[o.np++] = z[i];
        o.z[i] = 0;
      }
    }
    return nu <= BZ2 ? 0 : "A overflow";
  }
#endif
  if (MD == 2) {
    int8_t c[NCE * 96], cp[K * 64], cq[K * 64];
    int id[K], nm = 0, np = 0;
    Col pc[K];
    const int16_t* mc[K];
    o.nonce = F0;
    double gw[6], g2 = 0;
    for (int t = 0; t < 6; t++) g2 += pow(256., t);
    for (int t = 0; t < 6; t++) gw[t] = pow(16., t) / g2;
    for (int j = 0; j < K; j++)
      if (c16[j]) {
        mc[nm] = c16[j];
        id[nm++] = j;
      } else pc[np++] = col[j];
    for (natt = 1; natt <= 64; natt++) {
      if (natt < 3) {
        memcpy(y0c, cbuf + (15 + natt) * NC, 2 * NC);
        memcpy(o.G3 + O0, UY2 + 256 * (natt - 1), 8192);
      } else {
        sampG(RG, S0, y0c, NC);
        commit16(&y0c, 1, o.G3 + O0);
      }
      evalV16(&y0c, 1, er, o.G3 + O0 + 256);
      std::vector<std::pair<int, int>> ov;
      {
        int16_t* s = natt < 3 ? cbuf + (15 + natt) * NC : y0c;
        for (auto& x : mk_ov)
          if (x.first >= s && x.first < s + NC) {
            int i = x.first - s;
            ov.push_back({i, x.second});
            PT.push_back({0, i >> 6, i & 63, fi(x.second)});
            o.G3[O0 + 256 + (i & 63)] += er[i >> 6] * fi(x.second);
          }
        pcom(o.G3 + O0, 0, 1);
        PT.clear();
        if (natt > 1) mk_ov.clear();
      }
      Col g = gout;
      if (natt == 1) {
        cells(gout, o.G3, 4096);
        commit(&g, 1, U);
        memset(gout, 0, 32 * O0);
      } else {
        if (natt == 2) {
          commit(&g, 1, Ub);
          for (int i = 0; i < 256; i++) Ub[i] = U[i] - Ub[i];
        }
        cells(gout + 32 * O0, o.G3 + O0, 320);
        commit(&g, 1, U);
        for (int i = 0; i < 256; i++) U[i] += Ub[i];
      }
      HOOK_AT(AT_H3, U, &o);
      prehash(U, 256, 1024, T);
#ifdef NOCAP
      if (!top0(U, 256) || !coin(sp, c) || opn2(c, id, nm, 0) > OP2 || opn2(c, jZ, 6, gw) > OPZ * OPZ / g2) continue;
#else
      if (!top0(U, 256) || !coin(sp, c) || !cfil(c) || opn2(c, id, nm, 0) > OP2 || opn2(c, jZ, 6, gw) > OPZ * OPZ / g2)
        continue;
#endif
      i64 cg[64];
      for (int u = 0; u < 64; u++) {
        cg[u] = 0;
        for (int t = 0; t < 6; t++) cg[u] += (i64)c[64 * jZ[t] + u] * (1 << 4 * t);
      }
      mk_padd = 0;
      for (auto& x : ov)
        for (int u = 0; u < 64; u++) {
          int l = (x.first & 63) - u;
          mk_padd += (__int128)(cg[u] * x.second) * (l < 0 ? -zA[x.first - u + 64] : zA[x.first - u]);
        }
      if (!keepx(RG, y0c, zA, cg, (i64)g2, S0, LM, 0)) continue;
      memcpy(CB, c, 64 * K);
      nm = np = 0;
      for (int j = 0; j < K; j++) memcpy(c16[j] ? cq + 64 * nm++ : cp + 64 * np++, c + 64 * j, 64);
      fold(pc, np, cp, z);
      fold16(mc, nm, cq, z);
      for (auto& x : ov) z[x.first] += x.second;
      memcpy(o.UG + 512, U, 8192);
      memcpy(o.T + 192, T, 2048);
      o.hu = 3;
      o.fy = ctag(o);
      return out() ? 0 : "restart";
    }
    return "restart";
  }
  if (PDM & 2) {
    for (int i = 0; i < NC; i++) y0c[i] = (int8_t)*RG.get(1);
    commit16(&y0c, 1, o.G3 + O0);
    evalV16(&y0c, 1, er, o.G3 + O0 + 256);
  }
  cG3(gout, o);
  Col g = gout;
  commit(&g, 1, U);
  prehash(U, 256, 1024, T);
#ifdef NOCAP
  int n0 = grind ? best(sp, T) : 0;
  for (int no = n0; no < 1 << 20; no++) {
    Sp<F> s = sp;
    o.nonce = fu(no);
    s.abT(T, &o.nonce);
    s.sq();
    int8_t c[NCE * 96];
    bool ok = 1;
    u64 t;
    for (int x = 0; x < NCE; x++) ok &= cdig(s.sq() + sg[33 + x], c + 96 * x, t);
    for (auto& x : c) x -= 2;
    HOOK_AT(AT_C, c, &o);
    if (!ok) continue;
#else
  int n0 = grind ? best(sp, T) : 0;
  for (int no = n0; no < 1 << 20; no++) {
    Sp<F> s = sp;
    o.nonce = fu(no);
    s.abT(T, &o.nonce);
    s.sq();
    int8_t c[NCE * 96];
    bool ok = 1;
    u64 t;
    for (int x = 0; x < NCE; x++) ok &= cdig(s.sq() + sg[33 + x], c + 96 * x, t);
    for (auto& x : c) x -= 2;
    HOOK_AT(AT_C, c, &o);
    ok &= cfil(c);
    if (!ok) continue;
#endif
    fold((Col*)col, K, c, z);
    if (PDM & 2)
      for (int i = 0; i < NC; i++) z[i] += y0c[i];
    if (PT.size()) {
      std::vector<F> d(NC, F0);
      for (auto& p : PT)
        for (int u = 0; u < 64; u++) {
          F x = fi(c[64 * p.j + u]) * p.d;
          if (u + p.u < 64) d[64 * p.i + u + p.u] += x;
          else d[64 * p.i + u + p.u - 64] -= x;
        }
      for (auto& p : PT)
        for (int u = 0; u < 64; u++) {
          F& x = d[64 * p.i + u];
          F y = (x + fu(1 << 20)) * raw(1);
          if (y.l[1] | y.l[2] | y.l[3] | y.l[0] >> 21) ok = 0;
          else z[64 * p.i + u] += (int)y.l[0] - (1 << 20);
          x = F0;
        }
    }
    u64 nu = 0;
    int lo = 0, hi = 0;
    for (int i = 0; i < NC; i++) {
      nu += (i64)z[i] * z[i];
      lo = std::min(lo, z[i]);
      hi = std::max(hi, z[i]);
      o.z[i] = z[i];
    }
    ok &= lo >= -32768 && hi < 32640;
    HOOK_AT(AT_SHORT, &ok, &nu);
    lastno = no;
    if (ok && nu <= BZ2) {
      memcpy(o.UG + 512, U, 8192);
      memcpy(o.T + 192, T, 2048);
      o.hu = 3;
      o.fy = ctag(o);
      memcpy(CB, c, 64 * K);
      return 0;
    }
    if (PDM || no >= n0 + 255) break;
  }
  return "stall";
}
static Obj* DUM;
static struct {
  bool ok;
  F UG[768], T[256], tB[NR], ms[32];
  Reg rg;
} DC;  // constants of the base object
const double UN = 5461. * NC;
void gram32(const Col*, int, double*, double*);
double toplam(const double*, const double*, int, double);
static i64 sq8(const int8_t* c, int n) {
  i64 t = 0;
  for (int i = 0; i < n;) {
    __m512i a = _mm512_setzero_si512();
    for (int e = i + 4096; i < e; i += 32) {
      __m512i x = _mm512_cvtepi8_epi16(_mm256_loadu_si256((const __m256i*)(c + i)));
      a = _mm512_dpwssd_epi32(a, x, x);
    }
    t += _mm512_reduce_add_epi32(a);
  }
  return t;
}
static void spec2(const Col* c, int k, const double* wt, double* x, double cap) {
  static double re[32 * 1024], im[32 * 1024];
  gram32(c, k, re, im);
  double w[1024], f = 0, l = cap * .9998;
  i64 t = 0;
  for (int j = 0; j < k; j++) t += sq8(c[j], NC);
  for (int i = 0; i < k * k; i++) w[i] = wt ? sqrt(wt[i / k] * wt[i % k]) : 1;
  for (int e = 0; e < 32; e++) {
    double *R = re + 1024 * e, *Q = im + 1024 * e, g = 0;
    for (int i = 0; i < k; i++) {
      double s = 0;
      for (int j = i * k; j < i * k + k; j++) {
        R[j] *= w[j];
        Q[j] *= w[j];
        double q = R[j] * R[j] + Q[j] * Q[j];
        f += 2 * q;
        s += sqrt(q);
      }
      g = std::max(g, s);
    }
    if (g > l) l = std::max(l, std::min(g, toplam(R, Q, k, l)));
  }
  x[0] = 64. * t;
  x[1] = f * 1.0002;
  x[2] = l * 1.0001;
  x[3] = 0;
}
double AJ[4], AJM;
static bool joint() {
  Col c[24];
  for (int j = 0; j < 24; j++) c[j] = col[j < 18 ? j : jS + j - 18];
  spec2(c, 24, 0, AJ, 4. * UN);
  double t = AJ[0] / UN + .14, f = sqrt(AJ[1]) / UN + .1, l = AJ[2] / UN + .07, b = 1e99;
  for (int i = 1; i < 200; i++) {
    double s = i / (400 * l), u = 2 * s * l;
    b = std::min(b, (140 * M_LN2 + 2 * s * s * f * f * (-log(1 - u) - u) / (u * u)) / s);
  }
  AJ[3] = sqrt((t + b) * 2 * UN) + 6 * sqrt(NC);
  AJM = std::max(AJM, AJ[3] * AJ[3] / BZ2);
  return AJ[3] * AJ[3] <= BZ2;
}  // spectral test on all byte columns as one block
#define REJ(c, s) \
  if ((c) && !force) return s
static const char* prove(Obj* ch[2], const int fl[2], const App& p, Obj& o) {
  static F U[K * 256], T[128], sa[8200];
  static int16_t* zz = al<int16_t>(2 * NC);
  static u64 Pb[5][NR], Yb[NR];
  static F T4[128];
  o.hu = o.pk = 0;
  int hu[2];
  for (int I = 0; I < 2; I++) hu[I] = fl[I] && ch[I]->hu && ch[I]->fy == ctag(*ch[I]) ? ch[I]->hu : 0;
  if (MD < 2) MM.reset();
  MM.nat = MD == 1;
  int lu = MD == 2 ? 0 : LUSE[(unsigned)p.ty % NID];
  static F aP[4 * SE];
  const bool mB = MD == 2, fr = p.s2 && !fl[1];
  const F* st[3] = {ch[0]->set, fr ? p.s2 : ch[1]->set, o.set};
  if (p.lo)
    for (int I = 0; I < 2; I++) {
      static F x[2][8192];
      memcpy(x[I], p.lo + 4096 * I, 1 << 17);
      memcpy(x[I] + 4096, st[I] + (p.sw >> I & 1 ? 0 : 4096), 1 << 17);
      st[I] = x[I];
    }
  for (int I = 0; I < 2; I++)
    if (p.ul >> I & 1) st[I] = DUM->set;
  auto fc = [&](int j) { return (fr && j > 1) || (p.lo && !(j & 1)); };
  if (mB) PT.clear();
  F f[2] = {fu(fl[0]), fu(fl[1])}, c256 = fu(256);
  HOOK_AT(AT_FLAGS, f, 0);
  u64 nu[2] = {0, 0};
  static F mk[NR];
  static i64 mki[NR];
  static bool dirty;
  if (dirty || mB) memset(B.E, 0, 32 * NR * SE);
  dirty = mB;
#ifdef STOCK
  bool fast = !force && !DEL && PT.empty(),
       dm[2] = {fast && DC.ok && ch[0] == DUM, (fast || mB) && DC.ok && ch[1] == DUM};
  VSK = fast;
  const bool kc = !mB && p.ty == KID && !fl[0] && !fl[1];
  if (kc && MD) return "Kec is not released";
  for (int I = 0; I < 2; I++) ZFREE[I] = kc ? ZF + I * NC : 0;
  const int16_t* zf[2] = {fl[0] || mB ? 0 : ZFREE[0], fl[1] || mB ? 0 : ZFREE[1]};
  ZFREE[0] = ZFREE[1] = 0;
  auto com = [&](int* id, int n0) {
    int n = 0;
    for (int j = 0; j < n0; j++)
      if (nz(col[id[j]], NC)) id[n++] = id[j];
      else memset(U + 256 * id[j], 0, 8192);
    Col c[K];
    static F u[K * 256];
    for (int j = 0; j < n; j++) c[j] = col[id[j]];
    commit(c, n, u);
    for (int j = 0; j < n; j++) memcpy(U + 256 * id[j], u + 256 * j, 8192);
  };
#else
  bool fast = !force && !DEL && PT.empty(),
       dm[2] = {fast && DC.ok && ch[0] == DUM, (fast || mB) && DC.ok && ch[1] == DUM};
  VSK = fast;
  const int16_t* zf[2] = {fl[0] || mB ? 0 : ZFREE[0], fl[1] || mB ? 0 : ZFREE[1]};
  auto com = [&](int* id, int n0) {
    int n = 0;
    for (int j = 0; j < n0; j++)
      if (nz(col[id[j]], NC)) id[n++] = id[j];
      else memset(U + 256 * id[j], 0, 8192);
    Col c[K];
    static F u[K * 256];
    for (int j = 0; j < n; j++) c[j] = col[id[j]];
    commit(c, n, u);
    for (int j = 0; j < n; j++) memcpy(U + 256 * id[j], u + 256 * j, 8192);
  };
#endif
  if (mB) {
    Obj& A = *ch[0];
    int32_t* z32 = zA;
    memcpy(o.set, A.set, sizeof o.set);
    o.deg = A.deg;
    memset(aP, 0, sizeof aP);
    HOOK_AT(AT_PADS, aP, 0);
    cells(col[jS + 4], o.set, 8192);
    memcpy(U + 256 * (jS + 4), A.G1 + 256 * (jS + 4), 32 * 768);
#ifdef HOOKS  // an honest prover takes these commitments from its child; a forger computes them, here and below
    int own[2] = {jS + 4, jS + 5};
    if (force) com(own, 2);
#endif
    memcpy(zz, A.z, 2 * NC);
    memset(zz + NC, 0, 2 * NC);
    for (int i = 0; i < NC; i++) {
      z32[i] = zz[i];
      nu[0] += zz[i] * zz[i];
    }
    for (int k = 0; k < A.np; k++) {
      z32[A.pi[k]] = A.pz[k];
      nu[0] += (i64)A.pz[k] * A.pz[k];
      PT.push_back({0, A.pi[k] >> 6, A.pi[k] & 63, fi(A.pz[k])});
    }
    memcpy(Pb[0], A.UX, 16384);
    memcpy(Pb[1], A.Uy, 8192);
    memcpy(Pb[1] + 1024, A.UX + 1024, 8192);
    memcpy(Pb[2], A.UX + 512, 16384);
    memset(Pb[3], 0, 8192);
    memcpy(Pb[3] + 1024, A.UX + 1280, 8192);
    HOOK_AT(AT_BITS, &A, Pb[0]);
    memset(Pb[4], 0, 8 * NR);
    memset(T4, 0, 4096);
    HOOK_AT(AT_NORM, nu, 0);
    circuit((const Obj**)ch, f, p, VK, nu, T4, 1, 1);
    for (int t = 0; t < 3; t++)
      for (int c = 0; c <= C_N; c++) REJ(B.nfail[t][c], "child check");
    for (int i = 0; i < 3; i++) XE(X_S + (i < 2 ? M_CNT + i : M_NAME)) = OUT0[i];
    for (int i = 0; i < 48; i++) XE(1024 + X_S + i) = i < 32 ? DC.ms[i] : A.hd()[i - 32];
    memset(B.xe, 0, 32 * NXE);
    for (int i = 0; i < 128; i++) XE(2048 + i) = T4[i];
    HOOK_AT(AT_WIRES, B.E, 0);
    F* E = B.E;
    for (int s = 0; s < 6; s++) E[2047 * SE + s] = s < 4 ? A.G1[4094 + (s & 1) + 2048 * (s & 2)] : A.G3[4090 + s];
    for (int i = 0; i < 7; i++) XE(B.up[i]) = RG.f();
    for (int i = 0; i < 90; i++) E[(1984 + 4 * (i / 6) + i % 6 / 2) * SE + LA + (i & 1)] = RG.f();
    for (int s : {12, 13, 16, 17, 18, 19}) E[2047 * SE + s] = RG.f();
    for (int s : {14, LA, LA + 1})
      for (int b = 0; b < 12; b++) E[(2047 ^ (1 << b >> 1)) * SE + s] = RG.f();
    for (int i = 0; i < NR; i++) {
      u64 x, m = (1ULL << YM) + (1ULL << 35);
      do x = RG.u() >> (63 - YM);
      while (x >= m);
      mki[i] = x - m / 2;
      mk[i] = fi(mki[i]);
    }
    mk[2047] = RG.f();
    HOOK_AT(AT_MASKS, mk, mki);
    B.fwd(B.v, [&](int i, int s) {
      return s < SE  ? E[i * SE + s]
             : s < S ? (B.Q[i] >> (s - SE) & 1 ? F1 : F0)
                     : fu(s == S ? B.Q[i] & (~0ULL >> 2) : B.Q[i] >> 62);
    });
    for (int h = 0; h < 128; h++)
      if (B.act[128 + h])
        for (int k = 0; k < 96; k++) {
          int x = prow(1, h, k);
          B.tD[x] = k < 5 ? B.v[B.m[0][x]] : B.v[B.po[128 + h]] == F0 ? F0 : RCZ[k] * B.v[B.po[128 + h]];
        }
    memset(B.tC + HF, 0, 32 * PR);
    memset(c16, 0, sizeof c16);
    int16_t* q[18];
    int id[16], n = 0;
    for (int t = 0; t < 6; t++) {
      id[n] = jZ[t];
      q[n] = c16[jZ[t]] = cbuf + n * NC;
      n++;
    }
    sampZ(RG, z32, SX, q);
    HOOK_AT(AT_DIGITS, q, z32);
    for (int s = 0; s < 22; s++)
      if (s < 6) {
        c16[cB[s]] = A.gm + s * NC;
        memcpy(U + 256 * cB[s], A.UX + 256 * s, 8192);
      } else if (cB[s] >= 0) {
        id[n] = cB[s];
        q[n] = c16[cB[s]] = cbuf + n * NC;
        masked(E + s, SE, q[n++]);
      }
    id[n] = jM;
    q[n] = c16[jM] = cbuf + n * NC;
    masked(mk, 1, q[n++]);
    static F u[18 * 256], u8[6 * 256];
    mk_ov.clear();
    for (int j = 0; j < 2; j++) sampG(RG, S0, q[16 + j] = cbuf + (16 + j) * NC, NC);
    for (int j = 0; j < 4; j++) bitcol(col[jP + j], Pb[j]);
    bitcol(col[jN], Pb[4]);
    bitcol(col[jQ], B.Q);
    memcpy(QB, B.Q, 8 * NR);
    LANY &= ~16;
    Col c8[6] = {col[jP], col[jP + 1], col[jP + 2], col[jP + 3], col[jQ], col[jN]};
    commitM(c8, LANY & 16 ? 6 : 5, u8, q + 1, 17, u + 256);
    LANY |= 16;
    memset(U + 256 * jN, 0, 8192);
    memcpy(U + 256 * jP, u8, 32 * 1024);
    memcpy(U + 256 * jQ, u8 + 1024, 8192);
    memcpy(UY2, u + 16 * 256, 16384);
    for (int i = 0; i < 256; i++) u[i] = XE(i);
    for (int t = 1; t < 6; t++) vaxpy(u, u, u + 256 * t, -fu(1 << 4 * t), 256);
#ifdef HOOKS
    if (force) commit16(q, 1, u);
#endif
    for (int j = 0; j < 16; j++) memcpy(U + 256 * id[j], u + 256 * j, 8192);
  } else {
    {
      const Obj *x = p.d1 ? DUM : ch[0], *y = p.d2 ? DUM : ch[1];
      int d = x->deg + y->deg, n = 64;
      REJ(d > 8191, "set full");
      while (n <= d) n *= 2;
      memset(o.set, 0, sizeof o.set);
      if (y->deg && x->deg) vpmul(o.set, x->set, y->set, n);
      else memcpy(o.set, (x->deg ? x : y)->set, 32 * (d + 1));
      if (p.os) {
        memcpy(o.set, p.os, sizeof o.set);
        d = top(o.set, 8192);
      }
      HOOK_AT(AT_SET, &o, &d);
      o.deg = d;
      if (MD == 1 && (nzw(o.set) >= NSM / 2 || nzw(st[0]) + nzw(st[1]) + nzw(o.set) > NSM)) {
        REJ(fl[1] || fr || p.lo || memcmp(st[0], o.set, 1 << 18), "not admissible: shape");
        REJ(!adms(o.set), "set refused");
      }
      if (PDM & 1) PR_.seed(GK, PSD);
      for (int i = 0; i < 4 * SE; i++) aP[i] = i < 48 ? ch[i / 24]->pad[i % 24] : PDM & 1 ? PR_.f() : F0;
      HOOK_AT(AT_PADS, aP, 0);
      for (int I = 0; I < 2; I++) cells(col[jS + 2 * I], st[I], 8192);
      memcpy(ST_, st, 24);
      for (int i = 0; i < 12; i++) OW[i] = opn(i, F0);
      cells(col[jS + 4], o.set, 8192);
    }
    for (int I = 0; I < 2; I++)
      if (dm[I] && !zf[I]) {
        memset(zz + I * NC, 0, 2 * NC);
        memset(col[2 * I], 0, 2 * NC);
        memset(col[jG + 3 * I], 0, 3 * NC);
      } else {
        memcpy(zz + I * NC, zf[I] ? zf[I] : ch[I]->z, 2 * NC);
        bool ok = digits(zz + I * NC, col[2 * I], col[2 * I + 1], nu[I]);
        REJ(!ok || nu[I] > BZ2, "child norm");
        cG1(col[jG + 3 * I], *ch[I]);
        cG3(col[jG + 3 * I + 2], *ch[I]);
      }
    if (fast) {
      int id[12], n = 0;
      for (int I = 0; I < 2; I++)
        if (dm[I]) memcpy(U + 256 * (jG + 3 * I), DC.UG, 32 * 768);
        else
          for (int j = 0; j < 3; j++)
            if (hu[I] >> j / 2 & 1) memcpy(U + 256 * (jG + 3 * I + j), ch[I]->UG + 256 * j, 8192);
            else id[n++] = jG + 3 * I + j;
      for (int j = 0; j < 2; j++) id[n++] = jS + 4 + j;
      for (int j = 0; j < 4; j++)
        if (fc(j)) id[n++] = jS + j;
      commit_defer = !NDF;
      com(id, n);
      commit_defer = 0;
      {
        for (int j = 0; j < 4; j++)
          if (!fc(j))
            memcpy(U + 256 * (jS + j),
                   (p.ul >> j / 2 & 1 || !fl[j / 2] ? BG1 : ch[j / 2]->G1) + 256 * (jS + 4 + ((j ^ p.sw >> j / 2) & 1)),
                   8192);
      }
    } else {
      Col c[16];
      static F u[16 * 256];
      for (int j = 0; j < 10; j++) c[j] = col[j];
      for (int j = 0; j < 6; j++) c[10 + j] = col[jS + j];
      commit(c, 16, u);
      memcpy(U, u, 32 * 2560);
      memcpy(U + 256 * jS, u + 2560, 32 * 256 * 6);
      pcom(U, 0, 10);
    }
    for (int I = 0; I < 2; I++) {
      F* g = ch[I]->UG;
      memcpy(g, U + 256 * (jG + 3 * I), 32 * 768);
      HOOK_AT(AT_STAGE, ch[I], U);
      if (!fast) {
        pre2(g, ch[I]->T);
        prehash(ch[I]->Uy, 256, 0, ch[I]->T + 128);
        prehash(g + 512, 256, 1024, ch[I]->T + 192);
      }
      memcpy(Pb[2 * I], g, 32 * 512);
      memcpy(Pb[2 * I + 1], ch[I]->Uy, 32 * 256);
      memcpy(Pb[2 * I + 1] + 1024, g + 512, 32 * 256);
      HOOK_AT(AT_BITS, ch[I], Pb[2 * I]);
      if (!fl[I]) {
        memset(ch[I]->T, 0, 8192);
        for (int j = 2 * I; j < 2 * I + 2; j++)
          if (lu >> j & 1) memcpy(Pb[j], PF[j], 8 * NR);
          else memset(Pb[j], 0, 8 * NR);
      } else
        for (int j = 2 * I; j < 2 * I + 2; j++)
          if (lu >> j & 1) memcpy(PF[j], Pb[j], 8 * NR);
    }
    {
      nmw(Pb[4], U + 256 * (jS + 4));
      HOOK_AT(AT_NAME, Pb[4], 0);
      if (!fast) pre2((F*)Pb[4], T4);
      HOOK_AT(AT_NAMEPRE, T4, 0);
      if (lu & 16) {
        if (lu & 64) memset(Pb[4], 0, 8 * NR);
        else memcpy(Pb[4], PF[4], 8 * NR);
        memset(T4, 0, 4096);
      }
    }
    if (fast) {
      if (dm[0] || dm[1]) memcpy(DUM->T, DC.T, 8192);
      for (int h = 0; h < 2; h++) {
        const F* e[5];
        F* t[5];
        int cn[5] = {256, 256, 256, 256, 256}, r0[5], m = 0;
        for (int j = 0; j < 5; j++)
          if (j == 4 ? !(lu & 16) : fl[j / 2] && !(hu[j / 2] >> (j & h) & 1)) {
            e[m] = (F*)Pb[j] + 256 * h;
            t[m] = (j < 4 ? ch[j / 2]->T + 128 * (j & 1) : T4) + 64 * h;
            r0[m++] = 1024 * h;
          }
        if (m) prehashN(m, e, cn, r0, t);
      }
    }
    HOOK_AT(AT_NORM, nu, 0);
    circuit((const Obj**)ch, f, p, VK, nu, T4);
    for (int t = 0; t < 3; t++)
      for (int c = 0; c <= C_N; c++)
        if (B.nfail[t][c] && fast && t < 2 && hu[t]) {
          ch[t]->hu = 0;
          return prove(ch, fl, p, o);
        } else if (B.nfail[t][c] && fast && !NDF) {
          NDF = 1;
          const char* e = prove(ch, fl, p, o);
          NDF = 0;
          return e;
        } else REJ(B.nfail[t][c], t < 2 ? "child check" : "step check");
    if (fast) {
      Col c[16];
      F y[16];
      for (int j = 0; j < 10; j++) c[j] = col[j];
      for (int j = 0; j < 6; j++) c[10 + j] = col[jS + j];
      chkcols(c, 16, y);
      if (!NDF)
        for (int j = 4; j < 16; j++)
          if ((j > 9 || !hu[j > 6]) && y[j] != chkU(U + 256 * (j < 10 ? j : jS + j - 10))) {
            NDF = 1;
            const char* e = prove(ch, fl, p, o);
            NDF = 0;
            return e;
          }
      for (int j = 4; j < 10; j++)
        if (hu[j > 6] && y[j] != chkU(U + 256 * j)) {
          ch[j > 6]->hu = 0;
          return prove(ch, fl, p, o);
        } else REJ(y[j] != chkU(U + 256 * j), "rounding");
      for (int I = 0; I < 2; I++) {
        for (int i = 0; i < 256; i++) U[512 * I + i] = XE(1024 * I + i);
        REJ(!zf[I] && y[2 * I] + c256 * y[2 * I + 1] != chkU(U + 512 * I), "child Az");
      }
      for (int j = 0; j < 6; j++) {
        bool cn = 1;
        for (int i = 0; i < 256; i++) cn &= U[256 * (jS + j) + i] + F0 == U[256 * (jS + j) + i];
        REJ(!cn || y[10 + j] != chkU(U + 256 * (jS + j)), "child set");
      }
    } else
      for (int I = 0; I < 2; I++) {
        if (on(C_REC) && fl[I])
          for (int i = 0; i < 256; i++)
            REJ(XE(1024 * I + i) != U[512 * I + i] + c256 * U[512 * I + 256 + i], "child Az");
        if (on(C_SLINK) && fl[I] && !fc(2 * I) && !(p.ul >> I & 1))
          REJ(memcmp(U + 256 * (jS + 2 * I), ch[I]->G1 + 256 * (jS + 4), 32 * 512), "child set");
      }
#ifdef NOCAP
    if (lu & 32) {
      memcpy(B.Q, PF[5], 4096);
      memcpy(B.Q + 1024, PF[5] + 1024, 8192);
    }
#else
    if (lu & 32) {
      memcpy(B.Q + QR, PF[5] + QR, 8 * (512 - QR));
      memcpy(B.Q + 1024, PF[5] + 1024, 8192);
    }
#endif
    HOOK_AT(AT_WIRES, B.E, 0);
    for (int i = 0; i < NR; i++) {
      int8_t t[64 * NW];
      cells(t, B.E + i * SE + 12, 2 * NW);
      for (int j = 0; j < NW; j++) memcpy(col[jW + j] + 64 * i, t + 64 * j, 64);
    }
    if (PDM & 1)
      for (int j = 0; j < NW; j++) {
        for (int s = 0; s < 2; s++) padl(XP_ + s, B.E + 12 + 2 * j + s, SE, aP + 48 + 8 * j + 4 * s);
        cells(col[jW + j], XP_, 4096);
      }
    if (MD == 1) {
      bool k = joint();
      REJ(!k, "repad");
    }
    for (int j = 0; j < 4; j++) bitcol(col[jP + j], Pb[j]);
    bitcol(col[jN], Pb[4]);
    bitcol(col[jQ], B.Q);
    {
      int id[K], n = 0;
      for (int j = jW; j < jY; j++)
        if (j >= jP && j < jS && dm[(j - jP) / 2] && !(lu >> (j - jP) & 1)) memset(U + 256 * j, 0, 8192);
        else if (j < jS || j >= jN) id[n++] = j;
      if (fast) {
        id[n++] = 1;
        id[n++] = 3;
        for (int I = 0; I < 2; I++)
          if (zf[I]) id[n++] = 2 * I;
      }
      com(id, n);
      if (fast)
        for (int I = 0; I < 2; I++)
          if (!zf[I]) vaxpy(U + 512 * I, U + 512 * I, U + 512 * I + 256, -c256, 256);
      pcom(U, 10, jY);
    }
  }
  memset(o.G1, 0, sizeof o.G1);
  memset(o.G3, 0, sizeof o.G3);
  memcpy(o.G1, U, 32 * MO);
  F* ms[2] = {o.G1 + MO, o.G1 + MO + 64};
  for (int J = 0; J < 2; J++)
    for (int i = 0; i < 64; i++)
      if (i >> 1 != 24) ms[J][i] = XE(1024 * J + X_S + i);
  if (!mB) o.G1[TO + (unsigned)p.ty % NID] = F1;
  F* sg = o.G1 + SG;
  memcpy(o.G1 + RL, o.G1 + RZ, 320);
  memset(o.G1 + RZ, 0, 320);
  memcpy(o.G1 + PA, aP, sizeof aP);
  for (auto& x : o.pad) x = !MD && PDM & 2 ? RG.f() : F0;
  for (int i = 0; i < 2; i++) {
    o.G1[4094 + i] = MD == 1 ? RG.f() : F0;
    o.G1[8190 + i] = MD == 1 ? RG.f() : F0;
  }
  if (MD)
    for (int i = 0; i < NSG; i++) sg[i] = RG.f();
  HOOK_AT(AT_G1, o.G1, &o);
  auto cn = [&](Sp<F>& s, int i) {
    F x = s.sq() + sg[i];
    HOOK_AT(AT_CHALLENGE, &x, &i);
    return x;
  };
  Sp<F> sp(MD == 1 ? F1 : F0);
  if (MD == 1) {
    if (!o.gm) o.gm = al<int16_t>(6 * NC);
    int16_t* g[5];
    g[4] = cbuf;
    sampG(RG, 6, cbuf, NC);
    HOOK_AT(AT_COLUMN0, cbuf, 0);
    for (int s = 0; s < 4; s++) masked(o.G1 + (s & 1) + 2048 * (s & 2), 2, g[s] = o.gm + s * NC);
    commit16(g, 5, o.UX);
    memcpy(UY2, o.UX + 1024, 8192);
    for (int h = 0; h < 2; h++) {
      const F* e[2] = {o.UX + 256 * h, o.UX + 512 + 256 * h};
      F* t[2] = {o.T + 64 * h, o.Tx + 64 * h};
      int cn[2] = {256, 256}, r0[2] = {1024 * h, 1024 * h};
      prehashN(2, e, cn, r0, t);
    }
    memset(o.Tx + 128, 0, 2048);
    HOOK_AT(AT_DIGEST, &o, 0);
    sp.abT(o.T);
    sp.abT(o.T + 64);
    sp.abT(o.Tx);
    sp.abT(o.Tx + 64);
  } else {
    F u[512];
    cG1(gout, o);
    HOOK_AT(AT_MESSAGE, gout, &o);
    Col c[2] = {gout, gout + NC};
    commit(c, 2, u);
    pre2(u, T);
    HOOK_AT(AT_H1, T, 0);
    sp.abT(T);
    sp.abT(T + 64);
    if (mB && !top0(u, 512)) return "restart";
    memcpy(o.UG, u, 16384);
    memcpy(o.T, T, 4096);
  }
  F h[NZ];
  for (auto& x : h) x = sp.sq();
  HOOK_AT(AT_ZWORDS, h, 0);
  if (!top0(h, NZ) && (MD || !force)) return MD ? "restart" : "repad";
  u64 ze[3 * DD];
  zbits(h, ze);
  {
    i64 y[NR + 8];
    if (mB) {
      static int16_t* z2 = al<int16_t>(2 * NC);
      for (int i = 0; i < 1024; i++) memcpy(z2 + 256 * i, zz + 128 * i, 256);
      shortness(z2, ze, y);
      for (int k = 0; k < ch[0]->np; k++) {
        int q = ch[0]->pi[k];
        for (int i = 0; i < DD; i++)
          for (int j = 0; j < DD; j++)
            if (ze[i] >> (q >> 7 & 31) & ze[j] >> (32 + (q >> 12)) & 1) y[4 * i + 9 * j + (q & 127)] += ch[0]->pz[k];
      }
      bool ok = 1;
      for (int j = 0; j < NR - 1; j++) {
        y[j] += mki[j];
        ok &= y[j] >> (YM - 1) == y[j] >> 63;
      }
      if (!ok) return "restart";
    } else shortness(zz, ze, y);
    HOOK_AT(AT_Y, y, 0);
    for (int j = 0; j < NR; j++) Yb[j] = y[j] & ((1ULL << (mB ? YM : YB)) - 1);
    bitcol(col[jY], Yb);
    if (MD == 1) {
      sampG(RG, 8, y0c, 28 * NR);
      HOOK_AT(AT_IDLE, y0c, 0);
      for (int i = 0; i < NR; i++)
        for (int u = 0; u < 28; u++) col[jY][64 * i + YB + u] = y0c[28 * i + u];
    }
    Col c = col[jY];
    commit(&c, 1, U + 256 * jY);
    pcom(U, jY, K);
    memcpy(o.Uy, U + 256 * jY, 32 * 256);
    prehash(o.Uy, 256, 0, T);
    memcpy(o.T + 128, T, 2048);
    if (!top0(o.Uy, 256) && (MD || !force)) return MD ? "restart" : "repad";
  }
  HOOK_AT(AT_DIGEST, &o, T);
  sp.abT(T);
  F eta = cn(sp, 0), tau = cn(sp, 1), ga = cn(sp, 2);
  static Reg rg0[2];
  Reg* rq[2];
  for (int J = 0; J < 2; J++)
    if (dm[J]) rq[J] = rg0;
    else (rq[J] = rg0 + J)->init(ms[J] + M_R, ms[J][M_RHO], vJ[J]);
  F *eJ[2] = {rq[0]->er, rq[1]->er}, *rp[2] = {rq[0]->rp, rq[1]->rp};
  F* sc = o.sc;
  static F ep[8192];
  pwF(eta, 8192, ep);
  for (int i = 0; i < 4; i++) {
    if (!mB)
      for (int j = 0; j < NR; j++) sa[j] = st[i / 2][2 * j + (i & 1)];
    sc[28 + i] = mB ? F0 : dot(sa, ep, NR);
  }
  for (int i = 0; i < 3; i++)
    for (int c = 0; c < 2; c++) sc[21 + 4 * c + i] = mB && i < 2 ? F0 : dot(st[i] + 4096 * c, ep, 4096);
  HOOK_AT(AT_SETVAL, sc, 0);
  {
    F a[15], b[15], s = F0;
    apprel(ms[0], sc, F1, eta, ep[4096], on(C_TAU) ? tau : F1, a, b);
    for (int i = 0; i < 15; i++) s += a[i] * b[i];
    REJ((on(C_APP) && s != F0) || (on(C_ONE) && ms[0][kpos(C_O0)] * (sc[23] - F1) != F0), "set relation");
  }
  sc[24] = B.E[2047 * SE + LA] + B.E[2047 * SE + LA + 1];
  for (int i = 0; i < NR; i++) sc[24] += B.E[i * SE + 14];
  // gate sumcheck
  static F tA[NX], tB[NX], tC[NX], t4[NX], t5[NX], wt[NX / 2], t6[NX / 32], lw[3][256], lf[3][256], hw[3][256],
      mt[2][7][256];
  F *tD = B.tD, rx[LX], cl = F0, tq = tau, ti = inv(tau), s1 = F1, s2 = ga, s6 = F1, Ts = F0;
  int nS[2] = {B.NS0, B.NS - HF}, nA[2] = {(B.N10 - PR + 127) & ~127, (B.N1 - HF - PR + 127) & ~127};
  int lo[8], hi[8], g0[2], g1[2] = {32 * B.log[0], 32 * B.NG};
  for (int j = 0; j < 8; j++)
    if ((j & 3) == 3) lo[j] = dm[j / 4] ? B.lo1[j / 4] & 3968 : 0, hi[j] = nA[j / 4];
    else {
      auto z = [&](int x) { return !nz(tD + 4096 * j + x, 4096) && !nz(B.tC + 4096 * j + x, 4096); };
      int &a = lo[j] = 0, &b = hi[j] = (NA[j / 4] + 127) & ~127;
      while (a < b && z(a)) a += 128;
      while (a < b && z(b - 128)) b -= 128;
    }
  for (int h = 0; h < 2; h++) g0[h] = HF * h + 32 * dm[h] * B.log[h];
  auto cz = [&](int h) {
    return 128 * (h & 31) >= lo[h >> 5] && 128 * (h & 31) < hi[h >> 5];
  };
  pwF(sqr(tau), NX / 2, wt);
  for (int h = 0; h < 2; h++) {
    for (int q = 4 * h; q < 4 * h + 3; q++)
      memcpy(tC + 4096 * q + lo[q], B.tC + 4096 * q + lo[q], 32 * (hi[q] - lo[q]));
    for (int x = HF * h + PR + lo[4 * h + 3]; x < HF * h + PR + nA[h]; x++) {
      tA[x] = B.v[B.m[1][x]];
      tB[x] = B.v[B.m[2][x]];
      tC[x] = B.v[B.m[3][x]];
    }
  }
  for (int h = 0; h < 2; h++)
    for (int x = g0[h]; x < g1[h]; x++) {
      t4[x] = B.v[B.m[4][x]];
      t5[x] = B.v[B.m[5][x]];
    }
  Acc s_;
  for (int x = 0; x < NX / 32; x++) {
    t6[x] = B.v[B.m[6][32 * x]];
    if (!(mB && x & 512)) s_.mac(wt[16 * x], t6[x]);
    if (32 * x >= g0[x >> 9] && 32 * x < g1[x >> 9]) vscale(t4 + 32 * x, t4 + 32 * x, wt[16 * x], 32);
  }
  F sum6 = s_.red(), pv = F0, hf = inv(fu(2));
  if (mB) memset(wt + 8192, 0, 32 * 8192);
  pwF(tau, 128, lw[2], -F1);
  for (int i = 0; i < 256; i++) hw[2][i] = wt[64 * i];
  {
    const F* x[32];
    F kk[32];
    int m = 0;
    memset(lf[2], 0, 32 * 128);
    for (int h = 0; h < (mB ? 128 : 256); h++) {
      if (cz(h)) {
        x[m] = tC + 128 * h;
        kk[m++] = hw[2][h];
      }
      if (m == 32 || (m && (h & 127) == 127)) {
        vlin(lf[2], x, kk, m, 128, 1, 1);
        m = 0;
      }
    }
    for (int h = 0; h < 2 - mB; h++) {
      int s = HF * h + PR + lo[4 * h + 3], n = nA[h] - lo[4 * h + 3];
      vmul(tA, tA + s, tB + s, n);
      const F* y[2] = {tA, tA + 1};
      F k[2] = {F1, tau};
      vlin(tB, y, k, 2, n / 2, 2, 0);
      Ts += dot(tB, wt + s / 2, n / 2);
    }
  }
  for (int J = 0; J < 2; J++)
    if (dm[J]) {
      memset(lw[J], 0, 8192);
      memset(lf[J], 0, 8192);
      memset(mt[J], 0, sizeof mt[0]);
    } else {
      F gm = on(C_REG1) ? fpow(ga, 2 + J) * ms[J][M_F] : F0;
      eqF(ms[J] + M_RX, 7, lw[J], gm);
      eqF(ms[J] + M_RX + 7, 8, hw[J]);
      rq[J]->chi(hw[J], ms[J][M_AL], lf[J]);
      cl += gm * ms[J][M_V];
      REJ(dot(lw[J], lf[J], 128) != gm * ms[J][M_V], "child wiring claim");
    }
  for (int b = 0; b < LX; b++) {
    int np = NX >> (b + 1), hG = ((32 * B.NG - 1) >> (b + 1)) + 1, nh = b < 12 ? 2 : 1, lD[2] = {0, np / 2},
        hD[2] = {np, 0}, lA[2] = {0, 0}, hA[2] = {np, 0};
    if (b < 12)
      for (int h = 0; h < 2; h++) {
        hD[h] = lD[h] + ((nS[h] - 1) >> (b + 1)) + 1;
        lA[h] = lD[h] + 3 * np / 8;
        hA[h] = lA[h] + ((nA[h] - 1) >> (b + 1)) + 1;
        lA[h] += lo[4 * h + 3] >> (b + 1);
      }
    F c[7], q[6], y[3];
    if (b == 12)
      for (int i = 0; i < 8; i++)
        if ((i & 3) == 3) tD[i] = F0;
        else {
          tA[i] = tB[i] = F0;
          if (lo[i] == hi[i]) tD[i] = F0;
        }
    if (b == 7) {
      F el[128];
      eqF(rx, 7, el);
      for (int J = 0; J < 3; J++) vscale(lw[J], hw[J], F(lw[J][0]), 256);
      for (int h = 0; h < 256; h++) lf[2][h] = cz(h) ? dot(el, tC + 128 * h, 128) : F0;
      for (int J = 0; J < 2; J++)
        if (!dm[J]) {
          rq[J]->clo(el, mt[J]);
          memcpy(lf[J], mt[J][6], 32 * 256);
          for (int k = 5; k >= 0; k--) vaxpy(lf[J], mt[J][k], lf[J], ms[J][M_AL], 256);
        }
    }
    if (b > 11) vsbox(tD, wt, np, q);
    else {
      memset(q, 0, 192);
      for (int j = 0; j < (mB ? 3 : 7); j++)
        if (j != 3 && lo[j] < hi[j]) {
          F u[6];
          int s = lo[j] >> (b + 1);
          vsbox(tD + j * np / 4 + 2 * s, wt + j * np / 8 + s, ((hi[j] - 1) >> (b + 1)) + 1 - s, u);
          for (int i = 0; i < 6; i++) q[i] += u[i];
        }
    }
    vpair(tA + 2 * lA[0], tB + 2 * lA[0], hA[0] - lA[0], y, y + 2, wt + lA[0]);
    if (nh > 1 && !mB) {
      F u[6];
      vpair(tA + 2 * lA[1], tB + 2 * lA[1], hA[1] - lA[1], u, u + 1, wt + lA[1]);
      y[0] += u[0];
      y[2] += u[1];
    }
    y[1] = (Ts - y[0]) * ti - y[0] - y[2];
    F k = tq - F1;
    if (mB && b == 14) {
      k = -F1;
      y[1] = tA[1] * tB[1] - y[0] - y[2];
    }
    for (int i = 0; i < 3; i++) q[i] += y[i];
    for (int i = 0; i < 7; i++) c[i] = s1 * ((i < 6 ? q[i] : F0) + (i ? k * q[i - 1] : F0));
    if (b < 5) {
      F g4 = -s6 * sum6, g2 = F0;
      for (int h = 0; h < 2 - mB; h++)
        if (g0[h] < g1[h]) prs(t4, t5, 1, g0[h] >> (b + 1), g1[h] >> (b + 1), g4, g2);
      c[0] += ga * g4;
      c[2] += ga * g2;
    } else {
      Acc g[3];
      for (int i = 0; i < hG; i++) {
        F v = wt[i], u = v * t4[2 * i], d = v * t4[2 * i + 1], n = -v;
        g[0].mac(u, t5[2 * i]);
        g[0].mac(n, t6[2 * i]);
        g[1].mac(d, t5[2 * i + 1]);
        g[1].mac(n, t6[2 * i + 1]);
        g[2].mac(d - u, t5[2 * i + 1] - t5[2 * i]);
      }
      F a0 = g[0].red(), a2 = g[2].red(), a1 = g[1].red() - a0 - a2;
      c[0] += s2 * a0;
      c[2] += s2 * (a2 + k * a1);
      c[3] += s2 * k * a2;
    }
    int nl = b < 7 ? 64 >> b : np;
    for (int J = 0; J < 3; J++) prs(lw[J], lf[J], 1, 0, nl, c[0], c[2]);
    F gm[7], p2 = fu(np);
    gm[0] = F0;
    for (int i = 0; i < 6; i++) {
      gm[i + 1] = on(C_FIN1) ? B.E[(1984 + 4 * b + i / 2) * SE + LA + (i & 1)] : F0;
      gm[0] -= gm[i + 1];
      c[i + 1] += p2 * gm[i + 1];
    }
    gm[0] = gm[0] * hf + pv;
    c[0] += p2 * gm[0];
    F m[7];
    m[0] = c[0];
    c[1] = cl - c[0] - c[0];
    for (int i = 2; i < 7; i++) {
      m[i - 1] = c[i];
      c[1] -= c[i];
    }
    memcpy(o.m1[b], m, 192);
    m[6] = b < 11 ? sc[21 + b] : F0;
    sp.ab(m, 7);
    F r = rx[b] = cn(sp, 3 + b);
    pv = pev(gm, 7, r);
    cl = pev(c, 7, r);
    Ts = pev(y, 3, r);
    F L = F1 + r * k;
    s1 *= L;
    tq = sqr(tq);
    ti = sqr(ti);
    for (int h = 0; h < nh; h++) {
      if (b > 11) fld(tD, 1, 0, np, r);
      else
        for (int j = 4 * h; j < 4 * h + 3; j++)
          if (lo[j] < hi[j]) {
            int s = lo[j] >> (b + 1), e = j * np / 8 + ((hi[j] - 1) >> (b + 1)) + 1;
            fld(tD, 1, j * np / 8 + s, e, r);
            tD[e] = F0;
            if (s) tD[j * np / 8 + s - 1] = F0;
          }
      fld(tA, 1, lA[h], hA[h], r);
      fld(tB, 1, lA[h], hA[h], r);
      tA[hA[h]] = tB[hA[h]] = F0;
      if (b < 12) tA[lA[h] - 1] = tB[lA[h] - 1] = F0;
    }
    if (b < 5) {
      for (int h = 0; h < 2; h++)
        if (g0[h] < g1[h])
          for (F* t : {t4, t5}) fld(t, 1, g0[h] >> (b + 1), g1[h] >> (b + 1), r);
      if (b == 4)
        for (int x = 0; x <= 1024; x++)
          if (32 * x < g0[x >> 9 & 1] || 32 * x >= g1[x >> 9 & 1]) t4[x] = t5[x] = F0;
    } else {
      fld(t4, 1, 0, hG, r);
      fld(t5, 1, 0, hG, r);
      t4[hG] = t5[hG] = F0;
    }
    for (int J = 0; J < 3; J++) {
      fld(lw[J], 1, 0, nl, r);
      fld(lf[J], 1, 0, nl, r);
    }
    for (int i = 1; i < np / 2; i++) wt[i] = wt[2 * i];
    if (b < 5) {
      s6 *= F1 - r;
      if (b == 4) {
        F g[NX / 32];
        vscale(t6, t6, s6, NX / 32);
        pwF(ti, NX / 32, g);
        vmul(t4, t4, g, NX / 32);
      }
    } else {
      s2 *= L;
      fld(t6, 1, 0, np, r);
    }
  }
  sc[0] = tD[0];
  sc[1] = tA[0];
  sc[2] = tB[0];
  sc[3] = lf[2][0];
  sc[4] = t4[0];
  sc[5] = t5[0];
  sc[6] = t6[0];
  memset(tD, 0, 32 * B.NS);
  {
    F eh[256];
    eqF(rx + 7, 8, eh);
    for (int J = 0; J < 2; J++)
      for (int k = 0; k < 7; k++) sc[7 + 7 * J + k] = ms[J][M_F] == F0 ? F0 : dot(eh, mt[J][k], 256);
  }
  HOOK_AT(AT_M, sc, 0);
  sp.ab(sc, 21);
  F al = cn(sp, 18), g = cn(sp, 19), t2 = cn(sp, 20), gp[20];
  pwF(g, 20, gp);
  if (mB) gp[13] = gp[14] = gp[7] = gp[8] = F0;
  for (int i = 1; i < 5; i++) gp[i] *= ms[~i & 1][M_F];
  lam(rx, al);
  // row sumcheck tables
  const int NP = 21;
  static F tw[NP][NR], tf[NP][NR], t0[NR], t1[NR], Z[192];
  F g5 = gp[5];
  auto Zr = [&](int c, const F& x) { return on(c) ? x : F0; };
  zeval(ze, eta, Z);
  HOOK_AT(AT_ZETA, Z, 0);
  auto pz = [&](int J, const F* v, F* t) {
    lanes16(zz + J * NC, v, t);
    for (auto& p : PT)
      if (p.j >> 1 == J) t[p.i] += v[p.u] * (p.j & 1 ? c256 * p.d : p.d);
  };
  auto pb = [&](int j, const u64* b, const F* v, F* t) {
    lanesb(b, v, t);
    for (auto& p : PT)
      if (p.j == j) t[p.i] += v[p.u] * p.d;
  };
  static F bw[2][NR], bJ[2][NR];
  {
    const F* w[4] = {ep, ep};
    F* o[4] = {bw[0], bw[1]};
    int lo[4] = {0, 32, 0, 0}, hi[4] = {32, 64, 64, 64}, n = 2;
    for (int J = 0; J < 2; J++)
      if (!dm[J]) {
        w[n] = rp[J];
        o[n++] = bJ[J];
      }
    lanesBN(n, w, lo, hi, o);
  }
  for (int J = 0; J < 2; J++)
    if (!dm[J] || zf[J]) {
      memcpy(tw[J], eJ[J], 32 * NR);
      const F* t0 = bJ[J];
      REJ(on(C_REGB) && ms[J][M_F] != F0 && dot(t0, eJ[J], NR) != ms[J][M_VB], "child key claim");
      pz(J, ep, t1);
      if (!force && on(C_EVAL) && fl[J]) {
        F v = F0;
        for (int u = 0; u < 64; u++) v += ep[u] * XE(1024 * J + X_V + u);
        REJ(dot(t1, eJ[J], NR) != v, "child eval");
      }
#ifdef NOCAP
      F k1 = Zr(C_REG2, gp[1 + J]), k2 = Zr(C_REGB, gp[3 + J]), k3 = Zr(C_EVAL, -g5 * ep[1024 * J + X_V] * ms[J][M_F]);
      F kr[S + 8];
      vscale(kr, rp[J], k1, S + 8);
      if (!dm[J]) {
        const F* a[64] = {t0, t1};
        F k[2] = {k2, k3};
        vlin(tf[J], a, k, 2, NR, 1, 0);
        a[0] = lL;
        a[1] = lL + 1;
        vlin(tf[J], a, kr + S, 2, QS, 2, 1);
        for (int s = 0; s < SE; s++) a[s] = lE0 + s;
        vlin(tf[J], a, kr, SE, NR, SE, 1);
        for (int s = 0; s < 64; s++) a[s] = lQ + 64 * (QS - 768) + s;
        vlin(tf[J] + QS, a, kr + SE, 64, QR - QS, 64, 1);
        for (int s = 0; s < NXL; s++) {
          a[s] = lX + s * LS;
          kr[s] = rq[J]->rv[NID + s] * k1;
        }
        vlin(tf[J], a, kr, NXL, NR, 1, 1);
        for (int x = 0; x < NSW; x += 256) {
          int n = 0;
          for (int s = 0; s < NID; s++)
            if (SR[s].nw > x) {
              a[n] = lV + s * NR + x;
              kr[n++] = rq[J]->rv[s] * k1;
            }
          vlin(tf[J] + x, a, kr, n, std::min(256, NSW - x), 1, 1);
        }
      }
#else
      F k1 = Zr(C_REG2, gp[1 + J]), k2 = Zr(C_REGB, gp[3 + J]), k3 = Zr(C_EVAL, -g5 * ep[1024 * J + X_V] * ms[J][M_F]);
      F kr[S + 8];
      vscale(kr, rp[J], k1, S + 8);
      if (!dm[J]) {
        const F* a[64] = {t0, t1};
        F k[2] = {k2, k3};
        vlin(tf[J], a, k, 2, NR, 1, 0);
        a[0] = lL;
        a[1] = lL + 1;
        vlin(tf[J], a, kr + S, 2, QL, 2, 1);
        for (int s = 0; s < SE; s++) a[s] = lE0 + s;
        vlin(tf[J], a, kr, SE, NR, SE, 1);
        for (int s = 0; s < 64; s++) a[s] = lQ + s;
        vlin(tf[J] + QS, a, kr + SE, 64, QR - QS, 64, 1);
        for (int s = 0; s < NXL; s++) {
          a[s] = lX + s * LS;
          kr[s] = rq[J]->rv[NID + s] * k1;
        }
        vlin(tf[J], a, kr, NXL, NR, 1, 1);
        for (int x = 0; x < NSW; x += 256) {
          int n = 0;
          for (int s = 0; s < NID; s++)
            if (SR[s].nw > x) {
              a[n] = lV + s * NR + x;
              kr[n++] = rq[J]->rv[s] * k1;
            }
          vlin(tf[J] + x, a, kr, n, std::min(256, NSW - x), 1, 1);
        }
      }
#endif
      memcpy(tf[2 + J], t1, 32 * NR);
      F zl[128];
      for (int i = 0; i < 128; i++) zl[i] = ep[64 * (i & 3)] * Z[i >> 2];
      for (int i = 0; i < 16; i++) vscale(tw[2 + J] + 128 * i, zl, Zr(C_PROJ, -gp[6] * Z[32 + 16 * J + i]), 128);
      if (mB && !J) {
        for (int i = 0; i < 64; i++) zl[i] = ep[64 * (i & 1)] * Z[i >> 1];
        for (int i = 0; i < 32; i++) vscale(tw[2] + 64 * i, zl, Zr(C_PROJ, -gp[6] * Z[32 + i]), 64);
      }
    }
#ifdef STOCK
  F la[3] = {ms[0][M_F], ms[0][M_MB] + (F1 - ms[0][M_MB]) * ms[1][M_F], F1 - ms[0][M_MB]};
  for (int i = 0; i < NID; i++)
    if (LUSE[i] & 16) la[2] -= o.G1[TO + i];
  static F xw[NXL][NR], xf[NXL][NR];
  int nx = 0;
  if (!mB)
    for (int l = 0; l < NXL; l++)
      if (LN_[l].id < NID && o.G1[TO + LN_[l].id] != F0) {
        vscale(xw[nx], lX + l * LS, o.G1[TO + LN_[l].id], NR);
        if (l == K0)
          kectab(
              xf + nx, [&](int c, const F* w, F* y) { pb(lcol(c), c < 5 ? Pb[c] : B.Q, w, y); }, tf[2], tf[3], ep,
              o.G1[HO + 1]);
        if (kcu(l)) nx++;
        else pb(lcol(LN_[l].col), LN_[l].col < 5 ? Pb[LN_[l].col] : B.Q, LN_[l].w, xf[nx++]);
      }
#else
  F la[3] = {ms[0][M_F], ms[0][M_MB] + (F1 - ms[0][M_MB]) * ms[1][M_F], F1 - ms[0][M_MB]};
  for (int i = 0; i < NID; i++)
    if (LUSE[i] & 16) la[2] -= o.G1[TO + i];
  static F xw[NXL][NR], xf[NXL][NR];
  int nx = 0;
  if (!mB)
    for (int l = 0; l < NXL; l++)
      if (LN_[l].id < NID && o.G1[TO + LN_[l].id] != F0) {
        vscale(xw[nx], lX + l * LS, o.G1[TO + LN_[l].id], NR);
        pb(lcol(LN_[l].col), LN_[l].col < 5 ? Pb[LN_[l].col] : B.Q, LN_[l].w, xf[nx++]);
      }
#endif
  F w2[64], wh[2][64], wy[64];
  for (int u = 0; u < 64; u++) {
    w2[u] = raw(1ULL << u);
    int yb = mB ? YM : YB;
    wy[u] = u < yb ? Zr(C_PROJ, gp[6] * fi(u < yb - 1 ? 1LL << u : -(1LL << u))) : F0;
    wh[u >> 5][u] = ep[u & 31];
    wh[1 - (u >> 5)][u] = F0;
  }
  memcpy(tw[4], ep, 32 * NR);
  pb(jY, Yb, wy, tf[4]);
  if (!mB && on(C_UV)) {
    const F* a[4] = {st[0], st[0] + 1, st[1], st[1] + 1};
    vlin(tf[4], a, gp + 16, 4, NR, 2, 1);
  }
  {
    F s[4];
    pwF(fpow(fu(2), 64), 4, s, g5);
    for (int q = 0; q < 4; q++) vscale(t0 + 256 * q, ep, s[q], 256);
    for (int i = 0; i < NR; i++) tw[5][i] = t0[256 * (i & 3) + ((i & 1023) >> 2)];
    memset(tf[5], 0, 32 * NR);
    memset(tf[6], 0, 32 * NR);
    F k0[5] = {Zr(C_PLINK, ep[2048]), Zr(C_YLINK, -ep[256]), Zr(C_PLINK, ep[4096]), Zr(C_YLINK, -ep[1280]),
               Zr(C_NLINK, ep[5632])},
      k1[5] = {Zr(C_PLINK, ep[2304]), Zr(C_PLINK, ep[2816]), Zr(C_PLINK, ep[4352]), Zr(C_PLINK, ep[4864]),
               Zr(C_NLINK, ep[5888])};
    for (int j = 0; j < 5; j++) {
      if (la[j / 2] == F0) continue;
      k0[j] *= la[j / 2];
      k1[j] *= la[j / 2];
      for (int i = 0; i < NR; i++) t0[i] = raw(Pb[j][i]);
      for (auto& p : PT)
        if (p.j == (j < 4 ? jP + j : jN)) t0[p.i] += w2[p.u] * p.d;
      vaxpy(tf[5], tf[5], t0, k0[j], NR);
      vaxpy(tf[6], tf[6], t0, k1[j], NR);
    }
    memcpy(tw[6] + 1024, tw[5] + 1024, 32 * 1024);
    memset(tw[6], 0, 32 * 1024);
    memset(tw[5] + 1024, 0, 32 * 1024);
  }
  static F bf[2][2][NR];
  F kb = Zr(C_PRE, -g5 * ep[X_T]), kt[2] = {F1, ep[64]};
  for (int x = 0; x < 2; x++) {
    for (int y = 0; y < 2; y++) {
      if (la[0] != F0) pb(jP + y, Pb[y], wh[x], t0);
      if (la[0] != F1) vscale(t0, t0, la[0], NR);
      if (la[1] != F0) pb(jP + 2 + y, Pb[2 + y], wh[x], t1);
      vaxpy(bf[x][y], t0, t1, ep[1024] * la[1], NR);
    }
    if (la[2] != F0) pb(jN, Pb[4], wh[x], t0);
    const F* a[3] = {bf[x][0], bf[x][1], t0};
    F k[3] = {kb, kb * ep[128], Zr(C_NPRE, -g5 * ep[2560] * la[2])};
    vlin(t1, a, k, 2 + (la[2] != F0), NR, 1, 0);
    memcpy(bf[x][1], t1, 32 * NR);
  }
  kb = F1;
#ifdef NOCAP
  {
    F sm[11], k = Zr(C_CANON, g5 * ep[2688]);
    for (int i = 0; i < 11; i++) sm[i] = fu(i);
    for (int i = 0; i < NR; i++) {
      int n = 0;
      for (int j = 0; j < 5; j++)
        if (la[j / 2] == F1) n += __builtin_popcountll(Pb[j][i] >> 62);
      tw[9][i] = (i & 3) == 3 ? k : F0;
      tf[9][i] = sm[n];
      if (force)
        for (int j = 0; j < 5; j++)
          if (la[j / 2] != F1) tf[9][i] += la[j / 2] * sm[__builtin_popcountll(Pb[j][i] >> 62)];
      eL[2 * i] = raw(B.Q[i] & (~0ULL >> 2));
      eL[2 * i + 1] = raw(B.Q[i] >> 62);
    }
    vscale(eL, eL, R2, lu & 32 ? 2 * NR : 2 * QR);
#else
  {
    F sm[11], k = Zr(C_CANON, g5 * ep[2688]);
    for (int i = 0; i < 11; i++) sm[i] = fu(i);
    for (int i = 0; i < NR; i++) {
      int n = 0;
      for (int j = 0; j < 5; j++)
        if (la[j / 2] == F1) n += __builtin_popcountll(Pb[j][i] >> 62);
      tw[9][i] = (i & 3) == 3 ? k : F0;
      tf[9][i] = sm[n];
      if (force)
        for (int j = 0; j < 5; j++)
          if (la[j / 2] != F1) tf[9][i] += la[j / 2] * sm[__builtin_popcountll(Pb[j][i] >> 62)];
      eL[2 * i] = raw(B.Q[i] & (~0ULL >> 2));
      eL[2 * i + 1] = raw(B.Q[i] >> 62);
    }
    vscale(eL, eL, R2, 2 * NR);
#endif
    for (auto& p : PT) {
      if (p.u > 61 && ((p.j >= jP && p.j < jS) || p.j == jN)) tf[9][p.i] += p.d * la[p.j < jS ? (p.j - jP) / 2 : 2];
      if (p.j == jQ) eL[2 * p.i + (p.u > 61)] += fu(1ULL << (p.u % 62)) * p.d;
    }
  }
  for (int l = 0; l < 2; l++) {
    int n = l ? 14 : 7;
    memset(tw[n], 0, 32 * NR);
    pb(jQ, B.Q, wh[l], tf[n]);
    for (int J = 0; J < 2; J++) {
      F x = fpow(ms[J][M_ETA], l ? 9 : 4), k = Zr(C_Z, -g5 * ep[1024 * J + X_Z + 32 * l]);
      for (int j = 0; j < DD; j++) {
        tw[n][zrow(J, j)] = k;
        k *= x;
      }
    }
  }
  memset(tw[8], 0, 32 * NR);
  for (int i = 0; i < NR; i++) {
    int e = 2 * i & 1023, c = e < X_Y           ? C_REC
                              : e < X_V         ? C_YLINK
                              : e < X_Z         ? C_EVAL
                              : e < X_Z + 64    ? C_Z
                              : e < X_O + 16    ? C_OPEN
                              : e < X_T         ? C_N
                              : e < X_S         ? C_PRE
                              : e < X_S + 32    ? C_MSG
                              : e == X_S + M_NU ? C_NORM
                                                : C_N;
    if (i < 1024 && on(c)) tw[8][i] = g5 * ep[2 * i];
    if (i >> 6 == 16 && on(C_NPRE)) tw[8][i] = g5 * ep[512 + 2 * i];
  }
  {
    const F* a[2] = {B.E + 12, B.E + 13};
    vlin(tf[8], a, ep, 2, NR, SE, 0);
  }
  bool qm = 0;
  int np2 = 15;
  {
    memset(tw[13], 0, 32 * NR);
    for (int i = 0; i < 256; i++) tw[13][1280 + i] = Zr(C_SLINK, g5 * ep[3072 + 2 * i]);
    if (!mB) vscale(tw[13] + 1280, tw[13] + 1280, F1 - ms[0][kpos(F_L)], 128);
    {
      const F *x = ch[0]->G1 + 4096, *y = ch[1]->G1 + 4096, *a[4] = {x, x + 1, y, y + 1};
      for (int I = 0; I < 2; I++) REJ(p.ul >> I & 1 && ms[0][kpos(I ? U_1 : U_0)] != F1, "linked set");
      F k0 = (mB ? F1 : F1 - ms[0][kpos(U_0)]) * ms[0][M_F], k1 = ms[1][M_F] * (F1 - ms[0][kpos(U_1)]),
        k[4] = {k0, k0 * eta, k1 * ep[2048], k1 * ep[2049]};
      vlin(tf[13], a, k, mB ? 2 : 4, NR, 2, 0);
      for (int i = 0; i < 4; i++) k[i] *= ms[0][kpos(Q_M0 + i / 2)];
      qm = !mB && (k[0] != F0 || k[2] != F0);
      if (qm) {
        memset(tw[20], 0, 32 * NR);
        for (int i = 0; i < 256; i++)
          tw[20][1280 + i] = Zr(C_SLINK, i < 128 ? g5 * ep[3072 + 2 * i] : -g5 * ep[3072 + 2 * i]);
        vlin(tf[20], a, k, 4, NR, 2, 0);
      }
    }
    auto op = [&](int n, const F& x, int ns, const F* k, const int* cc) {
      F c[6][2];
      for (int s = 0; s < ns; s++) {
        c[s][0] = k[s];
        c[s][1] = k[s] * x;
      }
      pwF(sqr(x), NR, tw[n]);
      const F* a[12];
      for (int s = 0; s < 2 * ns; s++) a[s] = st[cc[s / 2] / 2] + (s & 1) + 4096 * (s >> 1 & 1);
      vlin(tf[n], a, c[0], 2 * ns, NR, 2, 0);
    };
    F ka[12], ky[6];
    for (int i = 0; i < 12; i++) {
      ka[i] = Zr(C_OPEN, -g5 * ep[X_O + i]);
      ky[i / 2] = Zr(C_SETY, gp[7 + 6 * (i / 2 & 1) + i / 4]);
    }
    if (mB) {
      memset(tw[10], 0, 64 * NR);
      memset(tf[10], 0, 64 * NR);
    } else {
      op(10, ms[0][M_A], 6, ka, OPC);
      op(11, ms[0][M_M], 4, ka + 6, OPC + 6);
      op(19, ms[0][M_B], 2, ka + 10, OPC + 10);
    }
    op(12, eta, mB ? 2 : 6, ky + 4 * mB, OPC + 4 * mB);
  }
  F g12 = Zr(C_RM, gp[12]), r2 = g12;
  {
    memset(tw[15], 0, 64 * NR);
    for (int b = 0; b < LX; b++) {
      F x = F1;
      for (int i = 0; i < 6; i++) {
        x *= rx[b];
        tw[15 + (i & 1)][1984 + 4 * b + i / 2] = Zr(C_FIN1, gp[11] * (x - hf));
      }
    }
    tw[15][2047] = g12;
    for (int i = 0; i < NR; i++) {
      tf[15][i] = B.E[i * SE + LA];
      tf[16][i] = B.E[i * SE + LA + 1];
      tf[17][i] = B.E[i * SE + 14];
      tw[17][i] = g12;
    }
    np2 = 20;
    if (!mB) {
      memset(tw[18], 0, 32 * NR);
      for (int i = 0; i < NID; i++)
        if (o.G1[TO + i] != F0) vaxpy(tw[18], tw[18], lV + i * NR, o.G1[TO + i], NR);
      for (int i = 0; i < NR; i++) tf[18][i] = B.E[i * SE + 15];
    } else {
      vscale(tw[18], ep, Zr(C_PROJ, -gp[6]), NR);
      tw[18][2047] = F0;
      memcpy(tf[18], mk, 32 * NR);
      np2 = 19;
    }
  }
  if (qm) np2 = 21;
  static SqSC sq;
  static BoolSC bs;
  F k2[2] = {Zr(C_NORM, -g5 * ep[960 + M_NU]), Zr(C_NORM, -g5 * ep[1984 + M_NU])}, ka[NB];
  for (int j = 0; j < NB; j++) ka[j] = Zr(C_BOOL, gp[10] * ep[128 * j]);
  const u64* bb[7] = {Pb[0], Pb[1], Pb[2], Pb[3], Pb[4]};
  bb[NB - 2] = B.Q;
  bb[NB - 1] = Yb;
  HOOK_AT(AT_TABLES, tw, tf);
  sq.init(zz, k2);
  bs.init(bb, NB, ka, ep, t2);
  // patched lanes: exact correction terms
  struct Cr {
    std::vector<F> a, b, w;
  };
  std::vector<Cr> cr;
  for (auto& p : PT) {
    int jb = p.j >= jP && p.j < jS ? p.j - jP : p.j >= jN ? 4 + p.j - jN : -1;
    if (p.j > 3 && jb < 0) continue;
    Cr c;
    c.a.assign(NR, F0);
    c.b.resize(NR);
    c.w.resize(NR);
    F d = p.j < 4 && p.j & 1 ? c256 * p.d : p.d;
    c.a[p.i] = d;
    for (int i = 0; i < NR; i++)
      c.b[i] = jb < 0 ? fi(2 * zz[(p.j >> 1) * NC + 64 * i + p.u]) : fi(2 * (int)(bb[jb][i] >> p.u & 1) - 1);
    for (auto& s : PT)
      if (s.u == p.u && (jb < 0 ? s.j >> 1 == p.j >> 1 : s.j == p.j)) c.b[s.i] += s.j < 4 && s.j & 1 ? c256 * s.d : s.d;
    if (jb < 0) c.w.assign(NR, k2[p.j >> 1]);
    else pwF(t2, NR, c.w.data(), ka[jb] * ep[2 * p.u]);
    cr.push_back(c);
  }
  if (la[2] != F0) {
    Cr c;
    c.a.assign(NR, F0);
    c.b.resize(NR);
    c.w.resize(NR);
    F k[64], x = Zr(C_CANON, g5 * ep[2688] * la[2]), y = Zr(C_NLINK, g5 * hf * la[2]);
    k[0] = -x;
    for (int i = 1; i < 64; i++) k[i] = k[i - 1] + x;
    vscale(t0, ep + 5632, y, 512);
    for (int i = 0; i < NR; i++) {
      if ((i & 3) == 3) c.a[i] = F1;
      c.b[i] = Pb[4][i] >> 62 & 1 ? F1 : F0;
      c.w[i] = k[62 - __builtin_popcountll(Pb[4][i] << 2)] - t0[i >> 2];
    }
    for (auto& p : PT)
      if (p.j == jN) {
        if (p.u == 62) c.b[p.i] += p.d;
        else if (p.u < 62) c.w[p.i] -= x * p.d;
      }
    cr.push_back(c);
  }
  F r[LN];
#ifdef NOCAP
  for (int i = 0; i < 256 * 64; i++) eQ[i] = B.Q[768 + (i >> 6)] >> (i & 63) & 1 ? F1 : F0;
  for (auto& p : PT)
    if (p.j == jQ && p.i >> 8 == 3) eQ[64 * (p.i - 768) + p.u] += p.d;
  for (int b = 0; b < LN; b++) {
    int np = NR >> (b + 1), nq = b < 8 ? np / 8 : np;
    F c[4], q[3];
    bs.round(c);
    sq.round(q);
    c[0] += q[0];
    c[2] += q[2];
    prs(b ? lE : lE0, b ? eE : B.E, SE, 0, np, c[0], c[2]);
    prs(lL, eL, 2, b < 8 ? np / 4 : 0, b < 8 ? np / 2 : np, c[0], c[2]);
    for (int n = 0; n < np2; n++)
      if (n > 3 || !dm[n & 1] || (n > 1 && zf[n & 1])) prs(tw[n], tf[n], 1, 0, np, c[0], c[2]);
    for (int n = 0; n < nx; n++) prs(xw[n], xf[n], 1, 0, np, c[0], c[2]);
    if (b == 8) {
      F e8[256];
      eqF(r, 8, e8);
      q8();
      memcpy(eQ + 192, eQ, 32 * 64);
      memset(eQ, 0, 32 * 192);
      memset(eQ + 256, 0, 32 * 256);
      for (int i = 0; i < (lu & 32 ? NR : 768); i++)
        if (i >> 8 != 3)
          for (u64 m = B.Q[i]; m; m &= m - 1) eQ[64 * (i >> 8) + __builtin_ctzll(m)] += e8[i & 255];
      for (auto& p : PT)
        if (p.j == jQ && p.i >> 8 != 3) eQ[64 * (p.i >> 8) + p.u] += e8[p.i & 255] * p.d;
    }
    prs(lQ, eQ, 64, 0, nq, c[0], c[2]);
#else
  for (int i = 0; i < ((fast || mB) && !(lu & 32) ? QR - QS + 2 : 512) * 64; i++)
    eQ[i] = B.Q[QS + (i >> 6)] >> (i & 63) & 1 ? F1 : F0;
  for (auto& p : PT)
    if (p.j == jQ && p.i >> 9 == 0) eQ[64 * (p.i - QS) + p.u] += p.d;
  for (int b = 0; b < LN; b++) {
    int np = NR >> (b + 1), nq = nqp(b);
    F c[4], q[3];
    bs.round(c);
    sq.round(q);
    c[0] += q[0];
    c[2] += q[2];
    prs(b ? lE : lE0, b ? eE : B.E, SE, 0, np, c[0], c[2]);
    prs(lL, eL, 2, b < 8 ? np / 4 : 0, b < 8 ? np / 2 : np, c[0], c[2]);
    for (int n = 0; n < np2; n++)
      if (n > 3 || !dm[n & 1] || (n > 1 && zf[n & 1])) prs(tw[n], tf[n], 1, 0, np, c[0], c[2]);
    for (int n = 0; n < nx; n++) prs(xw[n], xf[n], 1, 0, np, c[0], c[2]);
    if (b == 9) {
      F e8[512];
      eqF(r, 9, e8);
      q8();
      q8(eQ);
      for (int i = 0; i < NR; i++)
        if (i >> 9 != 0)
          for (u64 m = B.Q[i]; m; m &= m - 1) eQ[64 * (i >> 9) + __builtin_ctzll(m)] += e8[i & 511];
      for (auto& p : PT)
        if (p.j == jQ && p.i >> 9 != 0) eQ[64 * (p.i >> 9) + p.u] += e8[p.i & 511] * p.d;
    }
    prs(lQ, eQ, 64, 0, nq, c[0], c[2]);
#endif
    for (int x = 0; x < 2; x++) {
      if (b < LN - 1)
        for (int y = 0; y < 2; y++) {
          F v0 = F0, v2 = F0;
          prs(bw[x], bf[x][1], 1, y * np / 2, (y + 1) * np / 2, v0, v2);
          c[0] += kb * kt[y] * v0;
          c[2] += kb * kt[y] * v2;
        }
      else {
        F *u = bw[x], *v = bf[x][1], p0 = u[0] * v[0], p2 = (u[1] - u[0]) * (v[1] - v[0]), p1 = u[1] * v[1] - p0 - p2,
          d = kt[1] - kt[0];
        c[0] += kb * kt[0] * p0;
        c[2] += kb * (kt[0] * p2 + d * p1);
        c[3] += kb * d * p2;
      }
    }
    for (auto& x : cr)
      for (int i = 0; i < np; i++) {
        F *u = &x.a[2 * i], *v = &x.b[2 * i], *y = &x.w[2 * i];
        if (u[0] == F0 && u[1] == F0) continue;
        F p0 = u[0] * v[0], p2 = (u[1] - u[0]) * (v[1] - v[0]), p1 = u[1] * v[1] - p0 - p2, d = y[1] - y[0];
        c[0] += y[0] * p0;
        c[2] += y[0] * p2 + d * p1;
        c[3] += d * p2;
      }
    c[2] += r2 * tf[16][2 * np - 2];
    c[3] += r2 * (tf[16][2 * np - 1] - tf[16][2 * np - 2]);
    F* m = o.m2[b];
    m[0] = c[0];
    m[1] = c[2];
    m[2] = c[3];
    sp.ab(m, 3);
    F x = r[b] = cn(sp, 21 + b);
    r2 *= sqr(x);
    for (int n = 0; n < nx; n++) {
      fld(xw[n], 1, 0, np, x);
      fld(xf[n], 1, 0, np, x);
    }
    bs.bind(x);
    sq.bind(x);
    vfoldrows(lE, b ? lE : lE0, SE, np, x);
    vfoldrows(eE, b ? eE : B.E, SE, np, x);
    for (int n = 0; n < np2; n++)
      if (n > 3 || !dm[n & 1] || (n > 1 && zf[n & 1])) {
        fld(tw[n], 1, 0, np, x);
        fld(tf[n], 1, 0, np, x);
      }
#ifdef NOCAP
    fld(lQ, 64, 0, nq, x);
    fld(eQ, 64, 0, nq, x);
    if (fast && b < 8 && !(lu & 32)) {
      fld(lL, 2, np / 4, np / 2, x);
      fld(eL, 2, np / 4, np / 2, x);
      if (b == 7)
        for (int i = 8; i < 16; i++) lL[i] = eL[i] = F0;
    } else {
      fld(lL, 2, 0, np, x);
      fld(eL, 2, 0, np, x);
    }
#else
    fld(lQ, 64, 0, nq, x);
    memset(lQ + 64 * nq, 0, 2048);
    if (b < 9 && ((!fast && !mB) || lu & 32)) nq = np / 4;
    fld(eQ, 64, 0, nq, x);
    memset(eQ + 64 * nq, 0, 2048);
    if (fast && b < 8 && !(lu & 32)) {
      fld(lL, 2, np / 4, np / 2, x);
      fld(eL, 2, np / 4, np / 2, x);
      if (b == 7) {
        for (int i = 0; i < 16; i++)
          if (i >> 2 != 1) lL[i] = eL[i] = F0;
        F e8[256];
        eqF(r, 8, e8);
        for (int i = QS; i < QR; i++)
          for (int h = 0; h < 2; h++)
            eL[2 * (i >> 8) + h] += e8[i & 255] * fu(h ? B.Q[i] >> 62 : B.Q[i] & (~0ULL >> 2));
      }
    } else {
      fld(lL, 2, 0, np, x);
      fld(eL, 2, 0, np, x);
    }
#endif
    for (int y = 0; y < 2; y++) {
      fld(bw[y], 1, 0, np, x);
      fld(bf[y][1], 1, 0, np, x);
    }
    for (auto& y : cr) {
      fld(y.a.data(), 1, 0, np, x);
      fld(y.b.data(), 1, 0, np, x);
      fld(y.w.data(), 1, 0, np, x);
    }
  }
  return finish(sp, r, o);
}
// full native check of one object (terminal decider)
static const char* decide(Obj& o) {
  MM.reset();
  MM.nat = 0;
  static F U[7 * 256], V[128], t[128], hw[256], lw[128];
  static Reg rg;
  F* er = rg.er;
  u64 nu;
  if (!digits(o.z, col[0], col[1], nu) || nu > BZ2) return "norm";
  cG1(col[2], o);
  cG3(col[4], o);
  cells(col[5], o.set, 8192);
  int hu = o.hu && o.fy == ctag(o) ? 2 + o.hu / 2 : 0;
  memcpy(U + 512, o.UG, 8192 * hu);
  commit_defer = 1;
  commit((Col*)col + 2 + hu, 3 - hu, U + 512 + 256 * hu);
  commit_defer = 0;
  F y[7];
  chkcols((Col*)col, 7, y);
  for (int j = 2; j < 5; j++)
    if (y[j] != chkU(U + 256 * j)) hu = 0, commit((Col*)col + j, 1, U + 256 * j);
  memcpy(o.UG, U + 512, 32 * 768);
  {
    const F* e[4] = {U + 512, U + 768, o.Uy, U + 1024};
    F* t[4] = {o.T, o.T + 64, o.T + 128, o.T + 192};
    int cn[4] = {256, 256, 256, 256}, r0[4] = {0, 1024, 0, 1024};
    int s = hu ? hu + 1 : 0;
    if (s < 4) prehashN(4 - s, e + s, cn, r0 + s, t + s);
    o.hu = 3;
    o.fy = ctag(o);
  }
  const Obj* c[2] = {&o, &o};
  F f[2] = {F1, F1}, c256 = fu(256);
  App p = {};
  u64 n2[2] = {0, 0};
  HOOK_AT(AT_DECIDE, &o, 0);
  circuit(c, f, p, VK, n2, 0, 0);
  memset(B.tD, 0, 16 * NX);
  static char s[32];
  for (int i = 0; i <= C_N; i++)
    if (B.nfail[0][i]) {
      sprintf(s, "check %d", i);
      return s;
    }
  for (int i = 0; i < 256; i++) U[i] = XE(i);
  if (y[0] + c256 * y[1] != chkU(U)) return "Az";
  for (int j = 0; j < 2; j++) {
    const F* h = o.G1 + 256 * (jS + 4 + j);
    for (int i = 0; i < 256; i++)
      if (h[i] + F0 != h[i]) return "set";
    if (y[5 + j] != chkU(h)) return "set";
  }
  F m[31];
  for (int i = 0; i < 31; i++) m[i] = XE(X_S + i);
  rg.init(m, m[M_RHO], vJ[0]);
  evalV((Col*)col, 2, er, V);
  for (int u = 0; u < 64; u++)
    if (XE(X_V + u) != V[u] + c256 * V[64 + u]) return "eval";
  rowsB(er, V);
  if (dot(V, rg.rp, 64) != m[M_VB]) return "key claim";
  eqF(m + M_RX, 7, lw);
  eqF(m + M_RX + 7, 8, hw);
  rg.chi(hw, m[M_AL], t);
  return dot(t, lw, 128) != m[M_V] ? "wiring claim" : 0;
}
#ifdef NOCAP
static void shape() {
  laneinit();
  DC.ok = 0;
  memset(lE0, 0, 32 * NR * SE);
  {
    char s[400];
    int l =
        sprintf(s, "pq poseidon t5 8+56 p=%016llx0000000000000000%016llx%016llx keys=%s,%s %d %d %d %d %d %llx %llx %d",
                P3, P1, P0, TAGA, TAGB, LN, K, NW, DD, KAP, DEL, BZ2, YM);
    l += sprintf(s + l, " pad %d %d %d", OI[0], OI[1], OI[2]);
    l += sprintf(s + l, " st %d %d %d %d %d %d", ST1, NID, NK, PKS, NP1, (int)sizeof DUM->sc);
    SHA256((unsigned char*)s, l, (unsigned char*)IV.l);
    IV.l[3] &= P3 - 1;
    for (int i = 0; i < 2; i++) {
      unsigned char t[48];
      memcpy(t, i ? "pq-node-blinding" : "pq-node-standard", 16);
      memcpy(t + 16, &IV, 32);
      trinit(t, IS[i]);
    }
  }
  memset(DUM, 0, sizeof *DUM);
  memset(B.E, 0, 32 * NR * SE);
  B.rec = 1;
  const Obj* c[2] = {DUM, DUM};
  F f[2] = {F0, F0};
  App p = {};
  u64 nu[2] = {0, 0};
  LANY |= 16;
  for (int& x : LUSE)
    if (x & 64) x &= ~80;
  circuit(c, f, p, F0, nu, DUM->T);
  B.rec = 1;
  circuit(c, f, p, F0, nu, DUM->T);
#else
static void shape() {
  laneinit();
  DC.ok = 0;
  memset(lE0, 0, 32 * NR * SE);
  {
    char s[400];
    int l =
        sprintf(s, "pq poseidon t5 8+56 p=%016llx0000000000000000%016llx%016llx keys=%s,%s %d %d %d %d %d %llx %llx %d",
                P3, P1, P0, TAGA, TAGB, LN, K, NW, DD, KAP, DEL, BZ2, YM);
    l += sprintf(s + l, " pad %d %d %d", OI[0], OI[1], OI[2]);
    l += sprintf(s + l, " st %d %d %d %d %d %d", ST1, NID, NK, PKS, NP1, (int)sizeof DUM->sc);
    l += sprintf(s + l, " lc %d %d", CCAP, QR);
    SHA256((unsigned char*)s, l, (unsigned char*)IV.l);
    IV.l[3] &= P3 - 1;
    for (int i = 0; i < 2; i++) {
      unsigned char t[48];
      memcpy(t, i ? "pq-node-blinding" : "pq-node-standard", 16);
      memcpy(t + 16, &IV, 32);
      trinit(t, IS[i]);
    }
  }
  memset(DUM, 0, sizeof *DUM);
  memset(B.E, 0, 32 * NR * SE);
  B.rec = 1;
  const Obj* c[2] = {DUM, DUM};
  F f[2] = {F0, F0};
  App p = {};
  u64 nu[2] = {0, 0};
  LANY |= 16;
  for (int& x : LUSE)
    if (x & 64) x &= ~80;
  circuit(c, f, p, F0, nu, DUM->T);
  B.rec = 1;
  circuit(c, f, p, F0, nu, DUM->T);
#endif
  BT.clear();
  BH.clear();
  for (int t = 1; t < 6; t++)
    for (int h = 0; h < 256; h++) {
      int any = 0;
      for (int k = 0; k < 128; k++) any |= B.m[t][128 * h + k];
      if (!any) continue;
      BT.push_back(t);
      BH.push_back(h);
    }
  IT.resize(128 * BT.size());
  for (int k = 0; k < 128; k++)
    for (size_t i = 0; i < BT.size(); i++) IT[k * BT.size() + i] = B.m[BT[i]][128 * BH[i] + k];
  SHA256_CTX h;
  SHA256_Init(&h);
  SHA256_Update(&h, B.nd.data(), 16 * B.NN);
  SHA256_Update(&h, B.cs.data(), 32 * B.cs.size());
  SHA256_Update(&h, B.m, sizeof B.m);
  SHA256_Update(&h, LT, sizeof LT);
  lanehash(h);
  for (auto& s : SR) {
    size_t n[4] = {s.nd.size(), s.cs.size(), s.o.size(), (size_t)s.nw};
    SHA256_Update(&h, n, 32);
    SHA256_Update(&h, s.nd.data(), 16 * n[0]);
    SHA256_Update(&h, s.cs.data(), 32 * n[1]);
    SHA256_Update(&h, s.o.data(), 8 * n[2]);
  }
  SHA256_Update(&h, RC, sizeof RC);
  SHA256_Update(&h, RCZ, sizeof RCZ);
  SHA256_Update(&h, B.act, sizeof B.act);
  SHA256_Update(&h, B.po, sizeof B.po);
  SHA256_Update(&h, KA, 32 * 4 * NC);
  SHA256_Update(&h, KB, 32 * NC);
  SHA256_Final((unsigned char*)VK.l, &h);
  VK.l[3] &= P3 - 1;
  // base object: true claims about zero columns and the empty set; its transcript does not verify and its flag is 0
  Obj& o = *DUM;
  memset(col[0], 0, (size_t)K * NC);
  {
    o.set[0] = F1;
    cells(col[jS + 4], o.set, 8192);
    commit((Col*)col + jS + 4, 2, BG1 + 256 * (jS + 4));
  }
  if (B.ns[0] > 84 || B.r14[0] > 3968) {
    puts("idle cells overlap");
    exit(1);
  }
  memset(B.tD, 0, 32 * NX);
  memset(B.tC, 0, 32 * NX);
  MM.clear();
  MM.on = 1;
  for (int h = 0; h < 256; h++)
    if (B.act[h]) NA[h >> 7] = 32 * (h & 127) + 32;
  DC.ok = 1;
}
static void posinit() {
  auto L = [](F* o, const u64(*x)[4], int n) {
    for (int i = 0; i < n; i++) {
      memcpy(o + i, x[i], 32);
      o[i] *= R2;
    }
  };
  F tv[7], z[5] = {};
  L(RC, RC_, 320);
  L(MX, MX_, 25);
  L(PV, PV_, 224);
  L(PU, PW_, 224);
  L(PH, PH_, 16);
  L(tv, TV_, 7);
  ptraceD(z, 1, [](int k, const F& a) {
    RCZ[k] = a;
    return F0;
  });
  for (int k = 0; k < 96; k++) {
    F y[5] = {};
    ptraceD(y, 0, [&](int j, const F& a) {
      LT[k][j] = a;
      return j == k ? F1 : F0;
    });
  }
  p5init(MX, RCZ);
  bool ok = 1;
  for (int i = 0; i < 5; i++) z[i] = fu(i);
  perm(z);
  ok &= !memcmp(z, tv, 160);
  unsigned char t[48];
  for (int i = 0; i < 48; i++) t[i] = i + 1;
  trinit(t, IS[0]);
  Sp<F> s(F0);
  F a = F0, x[64];
  int n = 0;
  auto R = [&](int p, int q) {
    for (int i = 0; i < p; i++) x[i] = fu(++n);
    s.ab(x, p > 63 ? 32 : p);
    if (p > 63) s.ab(x + 32, 32);
    while (q--) a = a + a + a + s.sq();
  };
  R(64, 35);
  R(32, 3);
  for (int i = 0; i < 15; i++) R(i < 4 ? 7 : 6, 1);
  R(21, 3);
  for (int i = 0; i < 11; i++) R(3, 1);
  R(33, 22);
  ok &= a == tv[5];
  Sp<F> c(F0, tagF("pq-self-test/4\0\0"));
  for (int i = 0; i < 4; i++) x[i] = fu(i + 1);
  c.ab(x, 4);
  if (!ok || c.sq() != tv[6]) {
    puts("poseidon self-test failed");
    exit(1);
  }
}
static void setup() {
  keygen();
  chkinit();
  posinit();
  C5_96 = fpow(fu(5), 96);
  {
    F x = {{P0, P1, 0, P3}};
    int8_t d[96];
    MT = ~0ULL;
    u64 t;
    cdig(x, d, t);
    MT = t;
  }
  for (int i = 1; i < 64; i++) ITW[i] = inv(TW[i]);
  I64 = inv(fu(64));
#ifdef NOCAP
  lE = al<F>(NR * SE);
  lE0 = al<F>(NR * SE);
  eE = al<F>(NR * SE);
  lQ = al<F>(256 * 64);
  eQ = al<F>(256 * 64);
  lL = al<F>(2 * NR);
  eL = al<F>(2 * NR);
  TE = al<F>(24 * NR);
  gb = al<F>(1 << 18);
  vJ[0] = al<F>(1 << 18);
  vJ[1] = al<F>(1 << 18);
  col[0] = al<int8_t>((size_t)K * NC);
  for (int j = 1; j < K; j++) col[j] = col[0] + (size_t)j * NC;
  gout = al<int8_t>(2 * NC);
  cbuf = al<int16_t>(18 * NC);
  y0c = al<int16_t>(NC);
  DUM = al<Obj>(1);
  shape();
}
#else
  lE = al<F>(NR * SE);
  lE0 = al<F>(NR * SE);
  eE = al<F>(NR * SE);
  lQ = al<F>(514 * 64);
  eQ = al<F>(514 * 64);
  lL = al<F>(2 * NR);
  eL = al<F>(2 * NR);
  TE = al<F>(32 * NR);
  gb = al<F>(1 << 18);
  vJ[0] = al<F>(1 << 18);
  vJ[1] = al<F>(1 << 18);
  col[0] = al<int8_t>((size_t)K * NC);
  for (int j = 1; j < K; j++) col[j] = col[0] + (size_t)j * NC;
  gout = al<int8_t>(2 * NC);
  cbuf = al<int16_t>(18 * NC);
  y0c = al<int16_t>(NC);
  DUM = al<Obj>(1);
  shape();
}
#endif
