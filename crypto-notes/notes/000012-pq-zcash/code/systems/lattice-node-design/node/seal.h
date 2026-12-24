// terminal seal: the decider of one object, proved under one hash tree over a 64-bit field. Depends on the node only
// through the recorded circuit.
#pragma once
#include "wire.h"
#include "small_field.h"
#include <cstddef>
struct SealP {
  int D0 = 19, D1 = 18, D2 = 18, k1 = 4, k2 = 3, g = 20, k0 = 5, lam = 128;
  double slack = 1.005;
} SP;
struct Pub {
  F hdr[16], cnt;
  const F* set = 0;
};  // set: 8192 coefficients
const int PD = 144, NL = 52, YB_ = 27, NSC = (offsetof(Obj, z) - offsetof(Obj, m1)) / 32, NM = 8192 - MO,
          ND = sizeof(Obj::T) / 2048;
static_assert(ND == 4, "equal key halves need one handle a digest");  // ND digests, one handle each
static struct {
  int nn, np, lp, R[7], nr, nV, nB;
  std::vector<signed char> dg;
  std::vector<int> df, pa, pb, cs, pu;
  struct Rw {
    int x, g, p;
  };
  std::vector<Rw> rw;
  F *AH, *g;
  Obj* o;
} Z;
#define RT(r, body)                                                       \
  {                                                                       \
    int n_ = r.g ? 32 : 1;                                                \
    const int *A_ = &B.m[r.g ? 4 : 1][r.x], *B_ = &B.m[r.g ? 5 : 2][r.x]; \
    for (int i_ = 0; i_ < n_; i_++) {                                     \
      int a = A_[i_], b = B_[i_];                                         \
      if (a && b) { body }                                                \
    }                                                                     \
  }
#define RC_(r) B.m[r.g ? 6 : 3][r.x]
static void run0(const Obj& o) {
  const Obj* c[2] = {&o, &o};
  F f[2] = {F1, F1};
  App p = {};
  u64 n2[2] = {0, 0};
  circuit(c, f, p, VK, n2, 0, 0);
  memset(B.tD, 0, 16 * NX);
}
static void sealsetup(bool prover = 1) {
  if (!Z.o) {
    Z.o = al<Obj>(1);
    Z.g = al<F>(1 << 18);
    if (prover) {
      ginit(DMX);
      Z.AH = al<F>(4 * NC);
    }
  }
  if (prover) {
    memcpy(Z.AH, KA, 32 * 4 * NC);
    for (int i = 0; i < 4 * NR; i++) ntt64(Z.AH + 64 * i);
  }
  memset(Z.o, 0, sizeof(Obj));
  run0(*Z.o);
  int nn = Z.nn = B.nn, m3 = 0;
  Z.dg.assign(nn, 0);
  Z.df.assign(nn, -1);
  Z.rw.clear();
  Z.pa.clear();
  Z.pb.clear();
  Z.cs.clear();
  Z.pu.clear();
  const Nd* d = B.nd.data();
  auto el = [&](const Nd& n) { return (n.b >> 1 & 1) * 4096 + 2 * n.a + (n.b & 1); };
  for (int g = 0; g < 2; g++)
    for (int x = 0; x < NX; x += g ? 32 : 1) {
      decltype(Z.rw)::value_type r = {x, g, 0};
      int c = RC_(r), mx = 0, all = c;
      for (int i = 0; i < (g ? 32 : 1); i++)
        all = std::max(all, std::max(B.m[g ? 4 : 1][x + i], B.m[g ? 5 : 2][x + i]));
      RT(r, mx = std::max(mx, std::max(a, b));) if (!all || all >= nn) continue;
      if (mx && c > mx && d[c].op == O_VAR && (d[c].c || (d[c].b >= 12 && d[c].b < 16 && el(d[c]) >= 2112)) &&
          Z.df[c] < 0)
        Z.df[c] = Z.rw.size();
      Z.rw.push_back(r);
    }
  for (int i = 1; i < nn; i++) {
    const Nd& n = d[i];
    int q = 0;
    if (n.op == O_VAR) {
      int e = el(n);
      if (n.b < 4) q = e < MO;
      else if (n.b < 6) {
        q = 1;
        m3 = std::max(m3, n.a);
      } else if (n.b >> 1 == 6 && e < X_Z) q = 1;
      else if (Z.df[i] >= 0) {
        auto& r = Z.rw[Z.df[i]];
        RT(r, q = std::max(q, Z.dg[a] + Z.dg[b]);)
      }
      if (n.b >> 1 == 6 && e == X_S + M_V) Z.nV = i;
      if (n.b >> 1 == 6 && e == X_S + M_VB) Z.nB = i;
    } else q = std::max(Z.dg[n.a], n.op == O_CM || n.op == O_CA ? (signed char)0 : Z.dg[n.b]);
    Z.dg[i] = q;
  }
  for (int x = 0; x < NX; x++)
    if (B.m[0][x] && B.m[0][x] < nn && Z.dg[B.m[0][x]]) {
      puts("seal: hidden hash input");
      exit(1);
    }
  for (size_t k = 0; k < Z.rw.size(); k++) {
    auto& r = Z.rw[k];
    int c = RC_(r), q = Z.dg[c];
    r.p = Z.pa.size();
    RT(
        r, q |= Z.dg[a] | Z.dg[b]; if (Z.dg[a] && Z.dg[b]) {
          if (Z.dg[a] + Z.dg[b] > 2) {
            puts("seal: degree>2");
            exit(1);
          }
          Z.pa.push_back(a);
          Z.pb.push_back(b);
        })
    if (!q) Z.pu.push_back(k);
    else if (Z.df[c] != (int)k) Z.cs.push_back(k);
  }
  {
    std::vector<int> u(nn, 0);
    for (int i = 1; i < nn; i++)
      if (d[i].op != O_VAR) u[d[i].a] += 2, u[d[i].b] += 2;
    for (auto& r : Z.rw) { RT(r, u[a] += 2; u[b] += 2;) u[RC_(r)]++; }
    for (int i = 1; i < nn; i++)
      if (d[i].op == O_VAR && d[i].b >> 1 == 6 && el(d[i]) < 256 && u[i] != 1 && !DEL) {
        puts("seal: U* slot not alone");
        exit(1);
      }
  }
  Z.np = Z.pa.size();
  for (Z.lp = 3; 1 << Z.lp < Z.np;) Z.lp++;
  int rw[6] = {NR, NR, (MO - 4096) / 2, (m3 + 2) & ~1, NR, NR};
  Z.R[0] = 0;
  for (int c = 0; c < 6; c++) Z.R[c + 1] = Z.R[c] + rw[c];
  Z.nr = (Z.R[6] + 127) & ~127;
}
// transposed pass: public wires are constants, defined wires are substituted, products of two hidden wires are
// collected
static F aG[3][4096], aX[X_Z], cf[2048], cc;
static inline void rap(const decltype(Z.rw)::value_type& r, const F& w) {
  int p = r.p;
  F *g = Z.g, *v = B.v;
  RT(r, if (!Z.dg[a]) g[b] += w * v[a]; else if (!Z.dg[b]) g[a] += w * v[b]; else cf[p++] += w;)
}
static void back() {
  F *g = Z.g, *v = B.v;
  const Nd* d = B.nd.data();
  const F* c = B.cs.data();
  Acc k;
  for (int i = Z.nn - 1; i > 0; i--) {
    F x = g[i];
    if (x == F0) continue;
    g[i] = F0;
    if (!Z.dg[i]) {
      k.mac(x, v[i]);
      continue;
    }
    const Nd& n = d[i];
    switch (n.op) {
      case O_VAR:
        if (Z.df[i] >= 0) rap(Z.rw[Z.df[i]], x);
        else if (n.b < 6) aG[n.b >> 1][2 * n.a + (n.b & 1)] += x;
        else aX[2 * n.a + (n.b & 1)] += x;
        break;
      case O_ADD:
        g[n.a] += x;
        g[n.b] += x;
        break;
      case O_SUB:
        g[n.a] += x;
        g[n.b] -= x;
        break;
      case O_DBL:
        g[n.a] += x + x;
        g[n.b] += x;
        break;
      case O_M5: {
        F t = x + x;
        g[n.a] += t + t + x;
        g[n.b] += x;
        break;
      }
      case O_CM: g[n.a] += x * c[n.c]; break;
      case O_CMA:
        g[n.a] += x * c[n.c];
        g[n.b] += x;
        break;
      case O_CA:
        k.mac(x, c[n.c]);
        g[n.a] += x;
        break;
    }
  }
  g[0] = F0;
  cc += k.red();
}
struct Ch {
  By b;
  size_t p = 0;
  bool P, bad = 0;
  unsigned char s[32] = {};
  void ab(const void* x, size_t n) {
    SHA256_CTX h;
    SHA256_Init(&h);
    SHA256_Update(&h, s, 32);
    SHA256_Update(&h, &n, 8);
    SHA256_Update(&h, x, n);
    SHA256_Final(s, &h);
  }
  void rw(void* x, size_t n) {
    if (P) b.insert(b.end(), (unsigned char*)x, (unsigned char*)x + n);
    else if (p + n > b.size()) {
      bad = 1;
      memset(x, 0, n);
    } else {
      memcpy(x, &b[p], n);
      p += n;
    }
  }
  void io(void* x, size_t n) {
    rw(x, n);
    ab(x, n);
  }
  void f(F* x, int n) {
    io(x, 32 * n);
    if (!canon(x, n)) {
      bad = 1;
      memset(x, 0, 32 * n);
    }
  }
  void ck(u64* x, int n) {
    for (int i = 0; i < n; i++)
      if (x[i] >= GQ) bad = 1, x[i] = 0;
  }
  void e(X* x, int n) {
    io(x, 24 * n);
    ck(&x->a, 3 * n);
  }
  F cF() {
    ab("f", 1);
    F a;
    memcpy(&a, s, 32);
    a.l[3] &= P3 - 1;
    return a;
  }
  X cX() {
    for (;;) {
      ab("x", 1);
      X a;
      memcpy(&a, s, 24);
      if (a.a < GQ && a.b < GQ && a.c < GQ) return a;
    }
  }
};
static F rnd2(Ch& h, F* c, F& cl) {
  h.f(c, 2);
  F r = h.cF();
  cl = c[0] + r * (cl - c[0] - c[0] - c[1] + r * c[1]);
  return r;
}
static X rndX(Ch& h, X* w, X* g, int n, X& cl, X* w2 = 0) {
  X c[2] = {X0, X0};
  if (h.P)
    for (int i = 0; i < n; i += 2) {
      c[0] = c[0] + w[i] * g[i];
      c[1] = c[1] + (w[i + 1] - w[i]) * (g[i + 1] - g[i]);
    }
  h.e(c, 2);
  X r = h.cX();
  cl = c[0] + r * (cl - c[0] - c[0] - c[1] + r * c[1]);
  if (w)
    for (int i = 0; i < n; i += 2) {
      w[i / 2] = w[i] + r * (w[i + 1] - w[i]);
      if (h.P) g[i / 2] = g[i] + r * (g[i + 1] - g[i]);
    }
  return r;
}
static void eqX(const X* r, int n, X* o) {
  o[0] = X1;
  for (int b = 0; b < n; b++)
    for (int i = 0; i < 1 << b; i++) {
      o[i + (1 << b)] = o[i] * r[b];
      o[i] = o[i] - o[i + (1 << b)];
    }
}
static void limbs(const F* a, int n, int16_t* o, size_t st) {
  const u64 O[4] = {0x0842108421084210ULL, 0x1084210842108421ULL, 0x2108421084210842ULL,
                    0x4210842108421084ULL};  // a = sum 32^l o_l, o_l in [-16,15], o_51 in {0,1}; 8|n
  for (int i = 0; i < n; i += 8) {
    u64 t[5][8] = {};
    for (int e = 0; e < 8; e++) {
      unsigned char c = 0;
      for (int q = 0; q < 4; q++) c = _addcarry_u64(c, a[i + e].l[q], O[q], &t[q][e]);
    }
    VI v[5];
    memcpy(v, t, 320);
#pragma GCC unroll 52
    for (int l = 0; l < NL; l++) {
      int p = 5 * l, s = p & 63;
      VI x = _mm512_srli_epi64(v[p >> 6], s);
      if (s > 59) x = _mm512_or_si512(x, _mm512_slli_epi64(v[(p >> 6) + 1], 64 - s));
      x = _mm512_and_si512(x, SV(31));
      if (l < 51) x = _mm512_sub_epi64(x, SV(16));
      _mm_storeu_si128((__m128i*)(o + l * st + i), _mm512_cvtepi64_epi16(x));
    }
  }
}
static void wB(const F* b, const F& eta, const F& k, const F* ep, F* w) {
  w[0] = vdot(b, ep, 32);
  for (int u = 0; u < 31; u++) w[u + 1] = eta * w[u] - k * b[31 - u];
}  // eta-functional of b(X)X^u mod X^32+1
static int nq(int n, int D) { return ceil((SP.lam - SP.g) / -log2(SP.slack * sqrt(n / pow(2, D)))); }
static void tab8(const X* v, VI* t, int st = 1) {
  for (int q = 0; q < PD / 8; q++) {
    VI* s = t + 256 * q;
    s[0] = SV(0);
    for (int e = 0; e < 8; e++) {
      VI x = _mm512_cvtepu32_epi64(_mm256_maskz_loadu_epi32(63, v + (8 * q + e) * st));
      for (int i = 0; i < 1 << e; i++) s[(1 << e) + i] = _mm512_add_epi64(s[i], x);
    }
  }
}
static inline X lk(const VI* t, const unsigned char* p) {
  VI s = t[p[0]], u = t[256 + p[1]];
  for (int q = 2; q < PD / 8; q += 2) {
    s = _mm512_add_epi64(s, t[256 * q + p[q]]);
    u = _mm512_add_epi64(u, t[256 * q + 256 + p[q + 1]]);
  }
  u64 a[8];
  _mm512_storeu_si512(a, _mm512_add_epi64(s, u));
  X r = {gr(a[0] + ((u128)a[1] << 32)), gr(a[2] + ((u128)a[3] << 32)), gr(a[4] + ((u128)a[5] << 32))};
  return p[PD / 8] & 1 ? X0 - r : r;
}
#define NO(c, s) \
  if (!h.P && (c)) return s
static void setcells(int8_t* c, const F* s, const Obj&) { cells(c, s, 8192); }
static const char* spub(const Obj& o, const Pub& p) {
  if (o.G1[MO + M_MB] != F1) return "not a release";
  if (p.set) {
    if (!setok(o, p.set)) return "set not monic";
  }
  for (int i = MO; i < 8192; i++)
    if (!((i < MO + 46 && i != MO + M_HDR && i != MO + M_NAME) || (i >= MO + 64 && i < HO + 16) ||
          (i >= TO && i < TO + NID) || (i >= SG && i < SG + NSG) || (i >= RL && i < RL + 10) ||
          (i >= PA && i < PS && o.G1[MO + M_MB] == F0) ||
          (i < SG && (((i - MO) & 63) >= 50 || (i - MO) >> 1 == 23) && o.G1[MO + M_MB] == F0)) &&
        o.G1[i] != F0)
      return "unused";
  return shp(o.G1 + MO, o.sc, o.nonce, 0);
}
static const char* sealrun(Ch& h, const Obj* oo, const Pub& pb) {
  if (!pb.set) return "set";
  const bool P = h.P;
  const int nr = Z.nr, *R = Z.R, H = 64 >> SP.k0;
  Obj& o = *Z.o;
  static int16_t *x = al<int16_t>(6 * NC + 8192), *xp = al<int16_t>(6 * NC + 8192), *cm_ = al<int16_t>(PD * 12416);
  static u64* M = al<u64>(6 * NC + 8192);
  static int8_t* c8 = al<int8_t>(8 * NC);
  static Tree tr[3];
  F hh[128], *ms = o.G1 + MO;
  u64 nu[2] = {0, 0};
  Dg rt[3];
  {
    int q[12] = {
        SP.D0, SP.D1, SP.D2, SP.k1, SP.k2, SP.g, SP.lam, (int)(SP.slack * 1e4), PD, NL, YB_, 2 * SP.k0 + !!pb.set};
    h.ab(q, 48);
    h.ab(&VK, 32);
    h.ab(&IV, 32);
    h.ab(&pb, 544);
    NO(!canon(pb.hdr, 17), "pub");
    if (pb.set) {
      NO(!canon(pb.set, 8192), "set");
      h.ab(pb.set, 32 * 8192);
    }
  }
  if (P) {
    o = *oo;
    F U[768];
    cells(c8, o.G1, 8192);
    cells(c8 + 2 * NC, o.G3, 4096);
    Col c[3] = {c8, c8 + NC, c8 + 2 * NC};
    commit(c, 3, U);
    prehash(U, 256, 0, o.T);
    prehash(U + 256, 256, 1024, o.T + 64);
    prehash(o.Uy, 256, 0, o.T + 64 * ND - 128);
    prehash(U + 512, 256, 1024, o.T + 64 * ND - 64);
    for (int i = 0; i < 32 * ND; i++) hh[i] = o.T[i / 32 * 64 + i % 32] - o.T[i / 32 * 64 + 32 + i % 32];
    static u64 b[NR];
    bitcol(c8 + 3 * NC, (u64*)U);
    memcpy(b, o.Uy, 8192);
    memcpy(b + 1024, U + 512, 8192);
    bitcol(c8 + 4 * NC, b);
    memset(x, 0, 128 * nr);
    memcpy(x, o.z, 2 * NC);
    for (int k = 1; k < 6; k++)
      for (int i = 0; i < 64 * (R[k + 1] - R[k]); i++) x[64 * R[k] + i] = c8[(k - 1) * NC + i];
    HOOK_AT(SEAL_CELLS, x, c8);
    for (int i = 0; i < 64 * nr; i++) {
      M[i] = gi(x[i]);
      xp[(i & ~127) + 2 * (i & 63) + (i >> 6 & 1)] = x[i];
      if (i < 64 * R[4]) nu[i >= NC] += (i64)x[i] * x[i];
    }
    tr[0].build(M, nr * H, 8 / H, SP.D0);
    rt[0] = tr[0].t[1];
  } else memset(&o, 0, offsetof(Obj, z));
  {
    unsigned char bm[NM / 8] = {};
    F t[NM];
    int n = 0, fx[19] = {M_ONE, M_VK, M_CNT};
    F fv[19] = {F1, VK, pb.cnt};
    for (int i = 0; i < 16; i++) fx[3 + i] = 96 + i, fv[3 + i] = pb.hdr[i];
    if (P) {
      for (int i = 0; i < 19; i++) ms[fx[i]] = F0;
      for (int i = 0; i < NM; i++)
        if (ms[i] != F0) bm[i / 8] |= 1 << i % 8, t[n++] = ms[i];
    }
    h.io(bm, NM / 8);
    n = 0;
    for (auto q : bm) n += __builtin_popcount(q);
    h.f(t, n);
    n = 0;
    for (int i = 0; i < NM; i++)
      if (bm[i / 8] >> i % 8 & 1) h.bad |= (ms[i] = t[n++]) == F0;
    for (int i = 0; i < 19; i++) {
      h.bad |= ms[fx[i]] != F0;
      ms[fx[i]] = fv[i];
    }
  }
  {
    unsigned char q[352 * ND];
    const F of = {{0, 1 << 16, 0, 0}};
    for (int i = 0; i < 32 * ND; i++) {
      F a = hh[i] + of;
      memcpy(q + 11 * i, &a, 11);
    }
    h.io(q, 352 * ND);
    for (int i = 0; i < 32 * ND; i++) {
      F a = F0;
      memcpy(&a, q + 11 * i, 11);
      hh[i] = a - of;
    }
  }
  h.f(o.m1[0], NSC);
  if (P) HOOK_AT(SEAL_NORM, nu, 0);
  h.io(nu, 16);
  h.io(rt, 32);
  NO(nu[0] > BZ2 || nu[1] > 3ULL << 31, "norm");
  for (int i = 0; i < 64 * ND; i++) o.T[i] = i & 32 ? F0 : hh[i / 64 * 32 + i % 32];
  if (!P)
    if (const char* e = spub(o, pb)) return e;
  run0(o);
  F m[31];
  for (int i = 0; i < 31; i++) m[i] = XE(X_S + i);
  static F er[NR], eo[NR], t1[NR];
  F V[192];
  if (!P) {
    for (int k : Z.pu) {
      auto& r = Z.rw[k];
      Acc s;
      RT(r, s.mac(B.v[a], B.v[b]);) if (s.red() != B.v[RC_(r)]) return "public row";
    }
  }
  if (P) eqF(m, LN, er);
  else {
    static Reg rg;
    F t[128], lw[128], hw[256];
    rg.init(m, m[M_RHO], vJ[0]);
    memcpy(er, rg.er, 32 * NR);
    rowsB(er, V);
    B.v[Z.nB] = dot(V, rg.rp, 64);
    eqF(m + M_RX, 7, lw);
    eqF(m + M_RX + 7, 8, hw);
    rg.chi(hw, m[M_AL], t);
    B.v[Z.nV] = dot(t, lw, 128);
  }
  // two-layer binary projection
  static unsigned char* pi = al<unsigned char>(19 * (12416 + 64 * PD) + 1024);
  static i64 Y1[(PD + NL) * 64];
  unsigned char* p2 = pi + 19 * nr;
  int y[PD];
  {
    unsigned char s0[32], no = 0;
    memcpy(s0, h.s, 32);
    size_t l = h.b.size();
    for (;; no++) {
      h.io(&no, 1);
      prg(h.s, pi, 19 * (nr + 64 * PD));
      if (!P) break;
      for (int i = 0; i < nr; i++) {
        const unsigned char* q = pi + 19 * i;
        int s = 1 - 2 * (q[18] & 1);
        for (int k = 0; k < PD; k++) cm_[k * nr + i] = (q[k >> 3] >> (k & 7) & 1) * s;
      }
      imat(cm_, PD, xp, nr, Y1);
      VI a[PD / 8];
      for (auto& v : a) v = SV(0);
      for (int j = 0; j < 64 * PD; j++) {
        const unsigned char* q = p2 + 19 * j;
        VI v = SV(q[18] & 1 ? -Y1[j] : Y1[j]);
        for (int k = 0; k < PD / 8; k++) a[k] = _mm512_mask_add_epi64(a[k], q[k], a[k], v);
      }
      bool ok = 1;
      for (int k = 0; k < PD; k++) {
        i64 v = ((i64*)a)[k];
        ok &= llabs(v) <= 1 << YB_;
        y[k] = v;
      }
      if (ok || no == 255) break;
      memcpy(h.s, s0, 32);
      h.b.resize(l);
    }
    if (P) HOOK_AT(SEAL_PROJECTION, y, 0);
    h.io(y, 4 * PD);
    for (int k = 0; k < PD; k++) NO(llabs(y[k]) > 1 << YB_, "projection");
  }
  // hidden rows -> one linear form and one sum of products
  memset(aG, 0, sizeof aG);
  memset(aX, 0, sizeof aX);
  memset(cf, 0, sizeof cf);
  cc = F0;
  {
    F be = h.cF(), w = be;
    for (int k : Z.cs) {
      auto& r = Z.rw[k];
      rap(r, w);
      Z.g[RC_(r)] -= w;
      w *= be;
    }
  }
  back();
  F Q = F0, cl, ab[2], sg[17];
  {
    static F a[2048], b[2048];
    int n = 1 << Z.lp;
    if (P) {
      for (int k = 0; k < n; k++) {
        a[k] = k < Z.np ? cf[k] * B.v[Z.pa[k]] : F0;
        b[k] = k < Z.np ? B.v[Z.pb[k]] : F0;
      }
      Q = dot(a, b, n);
    }
    h.f(&Q, 1);
    cl = Q;
    for (int i = 0; i < Z.lp; i++) {
      F c[2];
      n /= 2;
      if (P) vpair(a, b, n, c, c + 1, 0);
      sg[i] = rnd2(h, c, cl);
      if (P) {
        vfold(a, a, n, sg[i]);
        vfold(b, b, n, sg[i]);
      }
    }
    ab[0] = a[0];
    ab[1] = b[0];
    h.f(ab, 2);
    NO(ab[0] * ab[1] != cl, "products");
    F la = h.cF();
    eqF(sg, Z.lp, a, la);
    for (int k = 0; k < Z.np; k++) {
      Z.g[Z.pa[k]] += a[k] * cf[k];
      Z.g[Z.pb[k]] += a[k] * la;
    }
    back();
    cl = la * (ab[0] + la * ab[1]) - cc - Q;
  }
  F ga = h.cF(), eta = h.cF(), gp[16], ep[33], *ph = aX;
  pwF(ga, 16, gp);
  for (int i = 0; i < 2; i++) aG[0][4094 + i] += gp[14 + i];
  F gd[4] = {gp[6], gp[13], gp[7], gp[8]};
  pwF(eta, 33, ep);
  for (int i = 4; i < 6; i++) gp[i] = pb.set ? gp[i] : F0;
  for (int i = 0; i < 4; i++) cl += gd[i] * dot(hh + 32 * i, ep, 32);
  static F wd[2][512];
  for (int s = 0; s < 256; s++) {
    wd[0][s] = -gp[1] * ph[s];
    wd[0][256 + s] = -gp[2] * ph[s];
    wd[1][s] = aX[X_Y + s];
    wd[1][256 + s] = -gp[3] * ph[s];
    if (pb.set)
      for (int j = 0; j < 2; j++) aG[(jS + 4 + j) / 16][256 * ((jS + 4 + j) % 16) + s] -= gp[4 + j] * ph[s];
  }
  int8_t* cp = c8 + 5 * NC;
  {
    memset(cp, 0, NC);
    cells(cp + 32 * (MO - 4096), ms, NM);
    u64 s = 0;
    for (int i = 32 * (MO - 4096); i < NC; i++) s += cp[i] * cp[i];
    cl += gp[11] * fu(nu[0]) + gp[12] * fu(nu[1] + s);
  }
  if (pb.set) setcells(c8 + 6 * NC, pb.set, o);
  F p8[32], p2w[256], k32 = ep[32] + F1, kp[6] = {gp[11], gp[12], gp[12], gp[12], gp[10], gp[10]}, ev[6];
  pwF(fu(256), 32, p8, raw(1));
  pwF(fu(2), 256, p2w, raw(1));
  static F *TX, *TT, *sm;
  int i0 = 0;
  if (P) {
    if (!TX) {
      TX = al<F>(7 * NC);
      TT = al<F>(8 * NC);
      sm = al<F>(65536) + 32768;
      for (int i = -32768; i < 32768; i++) sm[i] = fi(i);
    }
    F *WA = TT + 6 * NC, *WB = TT + 7 * NC, t[64];
    for (int i = 0; i < NR; i++) {
      F* w = WA + 64 * i;
      vmul(w, Z.AH + 64 * i, ph, 64);
      for (int q = 1; q < 4; q++) {
        vmul(t, Z.AH + 64 * (q * NR + i), ph + 64 * q, 64);
        for (int u = 0; u < 64; u++) w[u] += t[u];
      }
      ntt64T(w);
      for (int q = 0; q < 2; q++) wB(KB + 64 * i + 32 * q, eta, k32, ep, WB + 64 * i + 32 * q);
    }
    {  // lane rounds from a 64x64 table and two pairs
      static F G[64][64];
      static i64 A[128 * 64];
      F *XA = TX + 6 * NC, *XB = TX + 5 * NC, kt[5][256], v[64], w[NR], e[64];
      for (int j = 0; j < 5; j++) vscale(kt[j], sm - 128, gp[1 + j], 256);
      for (int i = 0; i < NC; i++) {
        F a = sm[x[i]] + kt[0][c8[i] + 128] + kt[1][c8[NC + i] + 128] + kt[2][c8[2 * NC + i] + 128];
        XA[i] = pb.set ? a + kt[3][c8[6 * NC + i] + 128] + kt[4][c8[7 * NC + i] + 128] : a;
      }
      for (int j = 0; j < 2; j++) {
        F k[4] = {F0, gd[j], gd[2 + j], gd[j] + gd[2 + j]};
        for (int i = j * NC / 2; i < (j + 1) * NC / 2; i++) XB[i] = k[c8[3 * NC + i] + 2 * c8[4 * NC + i]];
      }
      for (int q = 0; q < 3; q++) {
        int a = R[q ? 3 * q - 2 : 0], n = R[q == 2 ? 6 : 3 * q + 1] - a;
        for (int i = 0; i < n; i++)
          for (int u = 0; u < 64; u++) {
            int y = x[64 * (a + i) + u], l = (int8_t)y;
            cm_[u * n + i] = l;
            if (!q) cm_[(64 + u) * n + i] = (y - l) >> 8;
          }
        imat(cm_, q ? 64 : 128, xp + 64 * a, n, A);
        if (q == 1)
          for (int i = (MO - 4096) / 2; i < NR; i++)
            for (int u = 0; u < 64; u++)
              if (int y = cp[64 * i + u])
                for (int j = 0; j < 64; j++) A[64 * u + j] += y * cp[64 * i + j];
        F k = kp[2 * q] * R2;
        for (int u = 0; u < 64; u++) {
          for (int j = 0; j < 64; j++) {
            i64 y = A[64 * u + j] + (q ? q == 2 ? -A[65 * j] : 0 : 256 * A[4096 + 64 * u + j]);
            v[j] = y < 0 ? -raw(-y) : raw(y);
          }
          if (q) vaxpy(G[u], G[u], v, k, 64);
          else vscale(G[u], v, k, 64);
        }
      }
      auto r1 = [&](const F* p, int u0, int u1) {
        for (int u = u0; u < u1; u++) vaxpy(G[u], G[u], v, p[u - u0], 64);
      };
      for (int u = 0; u < 64; u++) v[u] = XE(X_V + u);
      r1(aX + X_V, 0, 64);
      for (int j = 0; j < 2; j++) {
        memset(v, 0, 2048);
        for (int c = 0; c < 3; c++) {
          for (int i = 0; i < NR; i++) w[i] = aG[c][2 * i + j];
          Col q = c8 + c * NC;
          evalV(&q, 1, w, e);
          for (int u = 0; u < 64; u++) v[u] += e[u];
        }
        r1(p8, 32 * j, 32 * j + 32);
      }
      memset(v, 0, 2048);
      for (int c = 0; c < 2; c++) {
        for (int q = 0; q < 4; q++) {
          vscale(t1, wd[c], p2w[64 * q] * R2, 512);
          for (int i = 0; i < 512; i++) w[4 * i + q] = t1[i];
        }
        Col q = c8 + (3 + c) * NC;
        evalV(&q, 1, w, e);
        for (int u = 0; u < 64; u++) v[u] += e[u];
      }
      r1(p2w, 0, 64);
      {
        int n[64] = {};
        for (int i = 3; i < 2 * NR; i += 4)
          for (int u = 0; u < 64; u++) n[u] += c8[3 * NC + 64 * i + u];
        for (int u = 0; u < 64; u++) v[u] = sm[n[u]];
        F k[2] = {gp[9], gp[9]};
        r1(k, 62, 64);
      }
      for (int n = NC / 2, l = 64; i0 < 6; i0++, n /= 2, l /= 2) {
        F c[2], a, b;
        vpair(XA, WA, n, c, c + 1, 0);
        vpair(XB, WB, n, &a, &b, 0);
        c[0] += a;
        c[1] += b;
        for (int u = 0; u < l; u += 2) {
          c[0] += G[u][u];
          c[1] += G[u][u] + G[u + 1][u + 1] - G[u][u + 1] - G[u + 1][u];
        }
        F r = sg[i0] = rnd2(h, c, cl);
        vfold(XA, XA, n, r);
        vfold(XB, XB, n, r);
        vfold(WA, WA, n, r);
        vfold(WB, WB, n, r);
        vfoldrows(G[0], G[0], 64, l / 2, r);
        for (int u = 0; u < l / 2; u++) vfold(G[u], G[u], l / 2, r);
      }
      eqF(sg, 6, e);
      F l0[3] = {dot(e, p8, 32), dot(e + 32, p8, 32)}, lv = dot(e, aX + X_V, 64), lq[4], tp = gp[9] * (e[62] + e[63]);
      for (int q = 0; q < 4; q++) lq[q] = dot(e, p2w + 64 * q, 64);
      for (int c = 0; c < 6; c++) {
        F *a = TX + c * NC, *b = TT + c * NC;
        int n = R[c + 1] - R[c];
        lanes16(x + 64 * R[c], e, a);
        memset(a + n, 0, 32 * (NR - n));
        if (c == 2)
          for (int i = 64 * n; i < NC; i++)
            if (cp[i]) a[i >> 6] += e[i & 63] * sm[cp[i]];
        if (!c) vscale(b, er, lv, NR);
        else if (c < 4) {
          const F* q[2] = {aG[c - 1], aG[c - 1] + 1};
          vlin(b, q, l0, 2, NR, 2, 0);
        } else
          for (int i = 0; i < NR; i++) b[i] = wd[c - 4][i >> 2] * lq[i & 3] - gp[10] + ((i & 3) == 3 ? tp : F0);
        vaxpy(b, b, a, kp[c], NR);
        for (int j = 0; j < NR; j += 1024)
          vaxpy(b + j, b + j, (c < 4 ? WA : WB) + j, c < 4 ? gp[c] : gd[2 * c - 8 + (j >> 10)], 1024);
        if (c < 4) vaxpy(XA, XA, a, -gp[c], NR);
      }
    }
  }
  for (int i = i0, n = NC / 2 >> i0; i < 17; i++, n /= 2) {
    F c[2] = {F0, F0};
    if (P)
      for (int k = 0; k < 6 + !!pb.set; k++) {
        F a, b;
        vpair(TX + k * NC, TT + k * NC, n, &a, &b, 0);
        c[0] += a;
        c[1] += b;
      }
    sg[i] = rnd2(h, c, cl);
    if (P)
      for (int k = 0; k < 6 + !!pb.set; k++) {
        vfold(TX + k * NC, TX + k * NC, n, sg[i]);
        vfold(TT + k * NC, TT + k * NC, n, sg[i]);
      }
  }
  if (P) {
    for (int k = 0; k < 6; k++) ev[k] = TX[k * NC];
  }
  h.f(ev, 6);
  F el[64];
  eqF(sg, 6, el);
  eqF(sg + 6, LN, eo);
  if (!P) {
    F a[64], s[64] = {}, e[64], bl[2][64], w[32], wb[2];
    auto rows = [&](F* o, const F* k, int i0, int i1) {
      for (int i = i0; i < i1; i += 64) {
        const F* q[64];
        for (int j = 0; j < 64; j++) q[j] = k + 64 * (i + j);
        vlin(o, q, eo + i, 64, 64, 1, i > i0);
      }
    };
    for (int q = 0; q < 4; q++) {
      rows(a, KA + q * NC, 0, NR);
      ntt64(a);
      for (int u = 0; u < 64; u++) s[u] += a[u] * ph[64 * q + u];
    }
    memcpy(e, el, 2048);
    ntt64(e);
    F wa = dot(s, e, 64), W[6];
    for (int j = 0; j < 2; j++) {
      rows(bl[j], KB, 1024 * j, 1024 * j + 1024);
      wb[j] = F0;
      for (int q = 0; q < 2; q++) {
        wB(bl[j] + 32 * q, eta, k32, ep, w);
        wb[j] += dot(w, el + 32 * q, 32);
      }
    }
    W[0] = wa + dot(er, eo, NR) * dot(aX + X_V, el, 64);
    F l0[2] = {dot(el, p8, 32), dot(el + 32, p8, 32)};
    for (int c = 1; c < 4; c++) {
      const F* q[2] = {aG[c - 1], aG[c - 1] + 1};
      vlin(t1, q, l0, 2, NR, 2, 0);
      W[c] = gp[c] * wa + dot(t1, eo, NR);
    }
    F e4[4], lp = F0;
    eqF(sg + 6, 2, e4);
    for (int q = 0; q < 4; q++) lp += e4[q] * dot(el, p2w + 64 * q, 64);
    eqF(sg + 8, 9, t1);
    F tp = gp[9] * e4[3] * (el[62] + el[63]) - gp[10];
    W[4] = lp * dot(t1, wd[0], 512) + gd[0] * wb[0] + gd[1] * wb[1] + tp;
    W[5] = lp * dot(t1, wd[1], 512) + gd[2] * wb[0] + gd[3] * wb[1] + tp;
    Col c[3] = {cp, c8 + 6 * NC, c8 + 7 * NC};
    evalV(c, pb.set ? 3 : 1, eo, V);
    if (pb.set) cl -= wa * (gp[4] * dot(V + 64, el, 64) + gp[5] * dot(V + 128, el, 64));
    for (int k = 0; k < 6; k++) cl -= ev[k] * (kp[k] * ev[k] + W[k]);
    if (cl != F0) return "cells";
    ev[2] -= dot(V, el, 64);
  }
  // limbs: the six evaluations over F_p as integer sums
  static F ar[12416];
  i64 I[2 * NL - 1] = {};
  int16_t bl[NL][64];
  {
    F g = h.cF(), k = F1, s = F0;
    for (int c = 0; c < 6; c++, k *= g) {
      s += k * ev[c];
      vscale(ar + R[c], eo, k, R[c + 1] - R[c]);
    }
    limbs(ar, nr, cm_, nr);
    limbs(el, 64, bl[0], 64);
    if (P) {
      i64* L = Y1 + 64 * PD;
      imat(cm_, NL, xp, nr, L);
      for (int l = 0; l < NL; l++)
        for (int j = 0; j < NL; j++)
          for (int u = 0; u < 64; u++) I[l + j] += L[64 * l + u] * bl[j][u];
    }
    if (P) HOOK_AT(SEAL_SUMS, I, 0);
    unsigned char q[6 * (2 * NL - 1) + 2];
    for (int i = 0; i < 2 * NL - 1; i++) memcpy(q + 6 * i, I + i, 6);
    h.io(q, 6 * (2 * NL - 1));
    F t = F0, c = fu(32);
    for (int i = 2 * NL - 2; i >= 0; i--) {
      memcpy(I + i, q + 6 * i, 8);
      I[i] = I[i] << 16 >> 16;
      t = t * c + fi(I[i]);
    }
    NO(t != s * R2 * R2, "limbs");
  }
  static X *w = al<X>(1 << 15), *g = al<X>(1 << 15), *gs_[2] = {al<X>(1 << 15), al<X>(1 << 13)};
  static VI* tb = al<VI>(256 * PD / 8);
  X th = h.cX(), chi = h.cX(), tp[2 * NL], cx[PD + 1], xl = X0, r[8], eq[64];
  tp[0] = X1;
  for (int i = 1; i < 2 * NL; i++) tp[i] = tp[i - 1] * th;
  cx[0] = chi;
  for (int k = 1; k < PD; k++) cx[k] = cx[k - 1] * chi;
  for (int i = 0; i < 2 * NL - 1; i++) xl = xl + tp[i] * gi(I[i]);
  for (int k = 0; k < PD; k++) xl = xl + cx[k] * gi(y[k]);
  tab8(cx, tb);
  for (int j = 0; j < 64 * PD; j++) w[j] = lk(tb, p2 + 19 * j);
  for (int u = 0; u < 64; u++) {
    X s = X0, t = X0;
    for (int l = 0; l < NL; l++) {
      s = s + tp[l] * gi(bl[l][u]);
      if (P) t = t + tp[l] * gi(Y1[64 * (PD + l) + u]);
    }
    w[64 * PD + u] = s;
    g[64 * PD + u] = t;
  }
  if (P) {
    for (int j = 0; j < 64 * PD; j++) g[j] = X{gi(Y1[j]), 0, 0};
  }
  for (int i = 0, n = 64 * (PD + 1); i < SP.k0; i++, n /= 2) r[i] = rndX(h, w, g, n, xl);
  eqX(r, SP.k0, eq);
  X sw[2 * PD + 2];
  memcpy(sw, w, sizeof sw);
  auto bw = [&](int j, int st) {
    tab8(sw + j, tb, st);
    X k[NL], s = X0;
    for (int l = 0; l < NL; l++) {
      k[l] = tp[l] * sw[PD * st + j];
      s = s + k[l] * 16;
    }
    for (int i = 0; i < nr; i += 8) {
      VI a[6];
      for (auto& v : a) v = SV(0);
      for (int l = 0; l < NL; l++) {
        VI d = _mm512_add_epi64(_mm512_cvtepi16_epi64(_mm_loadu_si128((__m128i*)(cm_ + l * nr + i))), SV(16));
        const u32* q = (const u32*)&k[l];
        for (int j = 0; j < 6; j++) a[j] = _mm512_add_epi64(a[j], _mm512_mul_epu32(d, SV(q[j])));
      }
      for (int e = 0; e < 8; e++) {
        const u64* q = (const u64*)a + e;
        w[(i + e) * st + j] =
            X{gr(q[0] + ((u128)q[8] << 32)), gr(q[16] + ((u128)q[24] << 32)), gr(q[32] + ((u128)q[40] << 32))} - s +
            lk(tb, pi + 19 * (i + e));
      }
    }
  };
  if (P || H == 1)
    for (int j = 0; j < H; j++) bw(j, H);
  auto cmb = [&](const u64* v, int lv, int n) {
    X s = X0;
    if (lv)
      for (int a = 0; a < n; a++) s = s + eq[a] * ((const X*)v)[a];
    else
      for (int a = 0; a < n; a++) s = s + eq[a] * v[a];
    return s;
  };
  if (P) {
    for (int i = 0; i < nr * H; i++) {
      __int128 a = 0, b = 0, c = 0;
      for (int u = 0; u < 64 / H; u++) {
        i64 v = x[64 / H * i + u];
        a += (__int128)eq[u].a * v;
        b += (__int128)eq[u].b * v;
        c += (__int128)eq[u].c * v;
      }
      g[i] = X{gi128(a), gi128(b), gi128(c)};
    }
  }
  struct Pt {
    X c, x;
  };
  std::vector<Pt> pt;
  int n = nr * H, kk[3] = {SP.k0, SP.k1, SP.k2}, D[3] = {SP.D0, SP.D1, SP.D2}, nl = SP.k2 ? 3 : 2;
  for (int lv = 0; lv < nl; lv++) {
    bool last = lv == nl - 1;
    X z, od = X0;
    if (P) HOOK_AT(SEAL_TABLE, g, &lv);
    if (last) h.e(g, n);
    else {
      int k = kk[lv + 1];
      if (P) {
        memcpy(gs_[lv], g, 24 * n);
        tr[lv + 1].build(&gs_[lv]->a, n >> k, 3 << k >> 3, D[lv + 1]);
        rt[lv + 1] = tr[lv + 1].t[1];
      }
      h.io(rt + lv + 1, 32);
      z = h.cX();
      if (P)
        for (int i = n - 1; i >= 0; i--) od = od * z + g[i];
      h.e(&od, 1);
    }
    u32 no = 0;
    alignas(64) u32 q[128];
    if (P)
      for (;; no += 16) {
        prg(h.s, q, 512, no);
        int j = 0;
        while (j < 16 && q[j] >> (32 - SP.g)) j++;
        if (j < 16) {
          no += j;
          break;
        }
      }
    {
      unsigned char s0[32];
      memcpy(s0, h.s, 32);
      h.io(&no, 4);
      if (!P) {
        prg(s0, q, 512, no);
        if (q[0] >> (32 - SP.g)) return "grind";
      }
    }
    int t = nq(n, D[lv]), ns = lv ? 3 << kk[lv] >> 3 : 8 / H;
    if (t > 128) abort();
    prg(h.s, q, 512);
    for (int i = 0; i < t; i++) q[i] = q[i] >> (32 - D[lv]) | 1u << D[lv];
    std::sort(q, q + t);
    t = std::unique(q, q + t) - q;
    X v[128];
    u64 px[128];
    Dg d[128];
    for (int i = 0; i < t; i++) px[i] = gpt(q[i] ^ 1u << D[lv]);
    for (int i = 0; i < t; i++) {
      u64 lf[64];
      if (P && lv) tr[lv].leaf(q[i] ^ 1u << D[lv], lf);
      else if (P) {
        if (i % 16 == 0) {
          for (int k = 0; k < 16; k++) {
            u64 y = gpw(px[std::min(i + k, t - 1)], H), s[8] = {1}, y8 = gpw(y, 8);
            for (int e = 1; e < 8; e++) s[e] = gm(s[e - 1], y);
            VI a = _mm512_loadu_si512(s), O = SV(0x8080808080808080ULL);
            for (int j = 0; j < nr; j += 8) {
              VI b = _mm512_add_epi64(a, O);
              int16_t* o = cm_ + 9 * k * nr + j;
              _mm_storeu_si128((__m128i*)(o + 8 * nr), _mm_maskz_set1_epi16(_mm512_cmplt_epu64_mask(b, O), 1));
              b = _mm512_xor_si512(b, O);
              for (int l = 0; l < 8; l++)
                _mm_storeu_si128((__m128i*)(o + l * nr),
                                 _mm_cvtepi8_epi16(_mm512_cvtepi64_epi8(_mm512_srli_epi64(b, 8 * l))));
              a = vgm(a, SV(y8), SV(y8 >> 32));
            }
          }
          imat(cm_, 144, xp, nr, Y1);
        }
        for (int u = 0; u < 64; u++) {
          __int128 s = 0;
          for (int l = 8; l >= 0; l--) s = s * 256 + Y1[64 * (9 * (i & 15) + l) + u];
          lf[u] = gi128(s);
        }
        if (H > 1)
          for (int u = 0; u < 32; u++) lf[u] = ::ga(lf[u], gm(lf[32 + u], px[i]));
      }
      h.rw(lf, 64 * ns);
      h.ck(lf, 8 * ns);
      if (!P) d[i] = hleaf(lf, ns);
      v[i] = cmb(lf, lv, 1 << kk[lv]);
    }
    for (int l = D[lv], c = t; l > 0; l--) {
      int j = 0;
      for (int i = 0; i < c; i++) {
        Dg s;
        u32 a = q[i];
        if (i + 1 < c && q[i + 1] == (a ^ 1)) s = d[i++], a ^= 1;
        else {
          if (P) s = tr[lv].t[a ^ 1];
          h.rw(&s, 32);
        }
        if (!P) d[j] = a & 1 ? hnode(s, d[i]) : hnode(d[i], s);
        q[j++] = a >> 1;
      }
      c = j;
    }
    NO(memcmp(d, rt + lv, 32), "path");
    if (last) {
      if (!P) {
        for (int i = 0; i < t; i++) {
          X s = X0;
          for (int j = n - 1; j >= 0; j--) s = s * px[i] + g[j];
          if (s != v[i]) return "last fold";
        }
        for (int j = 0; j < n; j++) xl = xl - w[j] * g[j];
        for (auto& p : pt) {
          X s = X0;
          if (p.x.b | p.x.c)
            for (int j = n - 1; j >= 0; j--) s = s * p.x + g[j];
          else
            for (int j = n - 1; j >= 0; j--) s = s * p.x.a + g[j];
          xl = xl - p.c * s;
        }
        if (xl != X0) return "last claim";
      }
      break;
    }
    X xi = h.cX(), c = xi;
    xl = xl + c * od;
    pt.push_back({c, z});
    if (P) {
      X s = c;
      for (int j = 0; j < n; j++, s = s * z) w[j] = w[j] + s;
    }
    for (int i = 0; i < t; i++) {
      c = c * xi;
      xl = xl + c * v[i];
      pt.push_back({c, X{px[i], 0, 0}});
      if (P) {
        X s[32];
        s[0] = c;
        for (int j = 1; j < 32; j++) s[j] = s[j - 1] * px[i];
        u64 u = gpw(px[i], 32);
        VI a[12], *o = (VI*)w;
        memcpy(a, s, 768);
        for (int j = 0; j < n; j += 32, o += 12)
          for (int e = 0; e < 12; e++) {
            o[e] = vga(o[e], a[e]);
            a[e] = vgm(a[e], SV(u), SV(u >> 32));
          }
      }
    }
    for (int i = 0; i < kk[lv + 1]; i++, n /= 2) {
      if (!P && n > nr) {
        r[i] = rndX(h, sw, g, 2 * PD + 2, xl);
        bw(0, 1);
      } else r[i] = rndX(h, w, g, n, xl);
      if (!P)
        for (auto& p : pt) {
          p.c = p.c * (X1 - r[i] + r[i] * p.x);
          p.x = p.x * p.x;
        }
    }
    eqX(r, kk[lv + 1], eq);
  }
  return !P && (h.bad || h.p != h.b.size()) ? "format" : 0;
}
static Pub pubof(const Obj& o, bool set) {
  const F* m = o.G1 + MO;
  Pub p;
  memcpy(p.hdr, o.hd(), 512);
  p.cnt = m[M_CNT];
  p.set = set ? o.set : 0;
  return p;
}
static By seal(const Obj& o, const Pub& p) {
  Ch h;
  h.P = 1;
  sealrun(h, &o, p);
  return h.b;
}
static const char* checkseal(const By& b, const Pub& p) {
  Ch h;
  h.P = 0;
  h.b = b;
  return sealrun(h, 0, p);
}
