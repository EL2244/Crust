// slim form: a public identity node whose receiver rebuilds every column it can compute. Wire format only; the rebuilt
// object goes to Decide or Prove as any other
#pragma once
#include "wire.h"
#define PARSE parse0
#ifndef IDSTEP
#define IDSTEP 0
#endif
struct Bw {
  By b = By(1 << 20);
  size_t n = 0;
  inline void put(u64 x, int k) {
    u64 y;
    memcpy(&y, &b[n >> 3], 8);
    y |= x << (n & 7);
    memcpy(&b[n >> 3], &y, 8);
    n += k;
  }
  int sz() { return (n + 7) >> 3; }
};  // k<=56
struct Br {
  const unsigned char* p;
  size_t n = 0, e;
  bool bad = 0;
  inline u64 get(int k) {
    u64 y = 0;
    if (__builtin_expect(n + 64 <= e, 1)) memcpy(&y, p + (n >> 3), 8);
    else if (n + k <= e) memcpy(&y, p + (n >> 3), e / 8 - (n >> 3));
    else {
      bad = 1;
      return 0;
    }
    y = y >> (n & 7) & ((1ULL << k) - 1);
    n += k;
    return y;
  }
  bool end() { return !bad && e - n < 8 && !get(e - n); }
};
// cells coded as rANS(high part, discrete Gaussian table from integers) + raw low bits; one scale byte a block of 32
// rows
static uint16_t GF[40][256], GC[40][256];
static uint8_t GS[40][32768];
static void gtab() {
  const u64 gq[4] = {1ULL << 62, 3877950241171266237ULL, 3260954456333195553ULL, 2742124912636209756ULL};
  for (int t = 0; t < 40; t++) {
    int q = t < 32 ? t : t - 8;
    u128 a = (u128)gq[q & 3] >> (3 + (q >> 2)), R = 0, x = 1ULL << 62;
    for (int i = 1; i < 20; i++) {
      R = i & 1 ? R + x : R - x;
      x = (x * a >> 62) / i;
    }
    u64 w[256], s = R, R2_ = R * R >> 62;
    w[0] = 1ULL << 62;
    for (int n = 1; n < 256; n++) {
      w[n] = (u128)w[n - 1] * s >> 62;
      s = (u128)s * R2_ >> 62;
    }
    u128 sm = 0;
    u64 f[255];
    for (int v = -127; v < 128; v++) sm += f[v + 127] = w[abs(2 * v + (t > 31))];
    int c = 1;
    GF[t][255] = 1;
    for (int i = 0; i < 255; i++) c += GF[t][i] = 1 + (u128)f[i] * 32512 / sm;
    GF[t][127] += 32768 - c;
    c = 0;
    for (int i = 0; i < 256; i++) {
      GC[t][i] = c;
      memset(GS[t] + c, i, GF[t][i]);
      c += GF[t][i];
    }
  }
}
static inline int gk(int q) { return q < 32 ? 0 : (q >> 3) - 3; }
static inline int gt(int q) { return q < 32 ? q : 32 + (q & 7); }
// a row of the residual is sum c_j s_j over six unknown columns: integer LDL of its covariance predicts each cell from
// the earlier ones
static struct Lp {
  int32_t G[6][64][64];
  alignas(64) int32_t L[64][64];
  int dl[64], w, q0;
  void init(const int8_t* c) {
    w = -1;
    for (int j = 0; j < 6; j++, c += 64) {
      auto C = [&](int o, int u) { return o >= u ? c[o - u] : -c[o - u + 64]; };
      int r[64];
      for (int k = 0; k < 64; k++) {
        r[k] = 0;
        for (int u = 0; u < 64; u++) r[k] += C(k, u) * C(0, u);
      }
      for (int a = 0; a < 64; a++)
        for (int b = 0; b <= a; b++)
          G[j][a][b] = 16 * r[a - b] - (j > 1 ? 12 * (C(a, 31) * C(b, 31) + C(a, 63) * C(b, 63)) : 0);
    }
  }
  void cls(int x) {
    if (x == w) return;
    w = x;
    static i64 S[64][64];
    for (int a = 0; a < 64; a++)
      for (int b = 0; b <= a; b++) {
        i64 t = 64 * (a == b);
        for (int j = 0; j < 6; j++) t += (x >> 4 * j & 15) * G[j][a][b];
        S[a][b] = t * 4096;
      }
    memset(L, 0, sizeof L);
    for (int t = 0; t < 64; t++) {
      i64 d = std::max(S[t][t], 4096LL);
      u128 y = (u128)(d * d) * (d * d);
      int n = 48;
      while (y >> n > 1) n++;
      dl[t] = n + (y >> (n - 8) >= 362);
      for (int u = 63; u > t; u--) {
        i64 l = std::min(std::max(S[u][t] * (1 << 28) / d, -(1LL << 31)), 1LL << 31);
        L[t][u] = (l + (1 << 17)) >> 18;
        for (int v = u; v < 64; v++)
          S[v][u] = std::min(std::max(S[v][u] - (l * S[v][t] >> 28), -(1LL << 31) + 1), (1LL << 31) - 1);
      }
    }
    q0 = std::min(dl[0] - 30, 111);
    for (int t = 63; t >= 0; t--) dl[t] -= dl[0];
  }
  template <int dec>
  void run(int32_t* z) {
    for (int r = 0; r < 2048; r += 128) {
      alignas(64) uint32_t a[128];
      __m512i x[8];
      for (auto& y : x) y = _mm512_set1_epi32(512);
      for (int g = 0; g < 4; g++)
        for (int t = 16 * g; t < 16 * g + 16; t++)
          for (int h = 0; h < 2; h++) {
            _mm512_store_si512(a, x[4 * h + g]);
            int32_t &v = z[r + 64 * h + t], p = (int32_t)a[t & 15] >> 10, e = dec ? v : v - p;
            v = dec ? v + p : e;
            __m512i b = _mm512_set1_epi32(e);
            for (int k = g; k < 4; k++)
              x[4 * h + k] = _mm512_add_epi32(x[4 * h + k], _mm512_mullo_epi32(b, _mm512_load_si512(L[t] + 16 * k)));
          }
    }
  }
  int q(int b, int u) { return std::min(std::max(b + dl[u], 0), 111); }
} LPc;
static void zenc(int32_t* z, const int8_t* c, const Col* u, const int* cw, By& o, Bw& r) {
  uint32_t q[65];
  static uint8_t s[NC], tb[64][64];
  LPc.init(c);
  int pw = 0;
  for (int b = 0; b < 64; b++) {
    int w = 0, far = 0;
    if (!cw)
      for (int j = 0; j < 6; j++) {
        int n = 0;
        for (int i = 2048 * b; i < 2048 * b + 2048; i++) n += u[j][i] * u[j][i];
        n = std::min(15, (n + 370727) / 741455);
        far |= abs(n - (pw >> 4 * j & 15)) > 1;
        w |= n << 4 * j;
      }
    if (far || !b) pw = w;
    if (cw) pw = cw[b];
    LPc.cls(pw);
    int32_t* y = z + 2048 * b;
    LPc.run<0>(y);
    double n = 1e-9;
    if (!cw)
      for (int t = 0; t < 64; t++) {
        double m = 0;
        for (int i = t; i < 2048; i += 64) m += (double)y[i] * y[i];
        n += m * exp2(-LPc.dl[t] / 4.);
      }
    int x = cw ? LPc.q0 : std::min(std::max((int)lround(4 * log2(n / 2048)), 0), 111), k[64];
    q[b] = pw | x << 24;
    for (int t = 0; t < 64; t++) k[t] = gk(LPc.q(x, t)), tb[b][t] = gt(LPc.q(x, t));
    for (int i = 0; i < 2048; i++) {
      int l = k[i & 63], v = y[i] >> l;
      if (v < -127 || v > 127) {
        s[2048 * b + i] = 255;
        r.put(y[i] + (1 << 23), 24);
      } else {
        s[2048 * b + i] = v + 127;
        r.put(y[i] & ((1 << l) - 1), l);
      }
    }
  }
  static uint16_t w[NC + 8];
  int n = NC + 8;
  uint32_t x[2] = {1 << 16, 1 << 16};
  for (int i = NC - 1; i >= 0; i--) {
    int t = tb[i >> 11][i & 63];
    uint32_t f = GF[t][s[i]], &y = x[i & 1];
    if ((u64)y >= (u64)f << 17) {
      w[--n] = y;
      y >>= 16;
    }
    y = (y / f << 15) + y % f + GC[t][s[i]];
  }
  n -= 4;
  memcpy(w + n, x, 8);
  q[64] = NC + 8 - n;
  o.insert(o.end(), (uint8_t*)q, (uint8_t*)q + 260);
  o.insert(o.end(), (uint8_t*)(w + n), (uint8_t*)(w + NC + 8));
}
static bool zdec(const unsigned char* p, const unsigned char* e, const int8_t* c, const int* cw, Br& r, int32_t* z) {
  uint32_t q[64], x[2];
  memcpy(q, p, 256);
  memcpy(x, p + 260, 8);
  if (x[0] < 1 << 16 || x[1] < 1 << 16) return 0;
  const unsigned char* w = p + 268;
  LPc.init(c);
  for (int b = 0; b < 64; b++) {
    LPc.cls(q[b] & 0xffffff);
    if (cw && q[b] != (cw[b] | LPc.q0 << 24)) return 0;
    int k[64], t[64];
    for (int u = 0; u < 64; u++) k[u] = gk(LPc.q(q[b] >> 24, u)), t[u] = gt(LPc.q(q[b] >> 24, u));
    for (int i = 2048 * b; i < 2048 * b + 2048; i++) {
      uint32_t &y = x[i & 1], c = y & 32767, g = t[i & 63], l = k[i & 63], s = GS[g][c];
      y = GF[g][s] * (y >> 15) + c - GC[g][s];
      if (y < 1 << 16) {
        if (w + 2 > e) return 0;
        y = y << 16 | w[0] | w[1] << 8;
        w += 2;
      }
      if (s < 255) z[i] = ((int)s - 127) * (1 << l) + (int)r.get(l);
      else if (abs((z[i] = (int)r.get(24) - (1 << 23)) >> l) < 128) return 0;
    }
    LPc.run<1>(z + 2048 * b);
  }
  return w == e && x[0] == 1 << 16 && x[1] == 1 << 16 && !r.bad;
}
static int32_t CS[64][64];
static inline i64 ilg(u64 x) {
  int n = 63 - __builtin_clzll(x);
  i64 f = x << (63 - n) >> 47 & 65535;
  return 65536 * n + f + (f * (65536 - f) * 355 >> 26);
}
static i64 merit(const int8_t* c) {
  u64 p[4][32];
  for (int j = 0; j < 4; j++) {
    const int8_t* x = c + 64 * (j ? 3 + j : 0);
    int32_t a[64] = {};
    for (int u = 0; u < 64; u++)
      for (int k = 0; k < 64; k++) a[k] += x[u] * CS[u][k];
    for (int k = 0; k < 32; k++) p[j][k] = (i64)a[k] * a[k] + (i64)a[k + 32] * a[k + 32];
  }
  i64 s = 0;
  for (int k = 0; k < 32; k++) {
    u64 a = p[0][k] + p[1][k] + (24 << 22);
    s += 10 * ilg(a + p[2][k] + p[3][k]) + ilg(a + p[2][k]) + 5 * ilg(a);
  }
  return s;
}  // coded length as a function of c, integers only
const int NS_ = sizeof(Obj::sc) / 32;
static bool nzc(Col c) {
  for (int i = 0; i < NC; i += 64) {
    __m512i y = _mm512_loadu_si512(c + i);
    if (_mm512_test_epi64_mask(y, y)) return 1;
  }
  return 0;
}
static Obj* SC;
static std::vector<int> HN[2], UK[2];
static F DF[512], UW[768], ST4[128];
static int8_t *kc, *wc;
static u64 NU1, SPb[3][NR];
static const int UJ[5] = {0, 1, jG, jG + 1, jG + 2};
static inline bool sm(int i) {
  return MO + i < RL || MO + i >= RL + 10;
}  // message words of the child (RL holds two handle words)
static void srun0(const F* set, u64 nu, u64 cnt) {
  memset(B.E, 0, 32 * NR * SE);
  const Obj* c[2] = {SC, DUM};
  F f[2] = {F1, F0};
  u64 n[2] = {nu, NU1};
  App p = {};
  p.ty = IDSTEP;
  p.cnt = cnt;
  const F* st[3] = {set, DUM->set, set};
  memcpy(ST_, st, 24);
  for (int i = 0; i < 12; i++) OW[i] = opn(i, F0);
  memcpy(DUM->T, DC.T, 8192);
  MM.reset();
  MM.nat = 0;
  VSK = 1;
  circuit(c, f, p, VK, n, ST4);
  memset(B.tD, 0, 32 * NX);
}
static void ssetup() {
  gtab();
  for (int u = 0; u < 64; u++)
    for (int k = 0; k < 32; k++) {
      static const int q[33] = {2048, 2046, 2038, 2026, 2009, 1987, 1960, 1928, 1892, 1851, 1806,
                                1757, 1703, 1645, 1583, 1517, 1448, 1375, 1299, 1220, 1138, 1053,
                                965,  876,  784,  690,  595,  498,  400,  301,  201,  100,  0};
      auto co = [&](int t) {
        t &= 127;
        if (t > 64) t = 128 - t;
        return t > 32 ? -q[64 - t] : q[t];
      };
      CS[u][k] = co(u * (2 * k + 1));
      CS[u][32 + k] = co(u * (2 * k + 1) + 96);
    }
  SC = al<Obj>(1);
  kc = al<int8_t>(20 * NC);
  wc = al<int8_t>(4 * NC);
  digits(DUM->z, kc, kc + NC, NU1);
  DF[M_F] = DF[M_ONE] = F1;
  DF[M_VK] = VK;
  memcpy(DF + 64, DC.ms, 1024);
  static F E0[NR * SE];
  static u64 Q0[NR];
  u64 n = 0;
  auto R = [&](F* x, int l) {
    while (l--) *x++ = hashF("t", n++);
  };
  for (int m = 0; m < 2; m++) {
    HN[m].clear();
    UK[m].clear();
    R(SC->G1, 8192);
    F* ms = SC->G1 + MO;
    if (m) {
      memcpy(ms + 31, DF + 31, 32 * 65);
      memset(ms + 112, 0, 512);
      memset(SC->G1 + TO, 0, 32 * NID);
    }
    memset(SC->G1 + PA, 0, 32 * (8192 - PA));
    ms[M_MB] = fu(m);
    ms[M_CNT] = F0;
    R(SC->Uy, 256);
    R(SC->T, 256);
    R(SC->m1[0], 6 * LX);
    R(SC->sc, NS_);
    R(SC->m2[0], 3 * LN);
    R(ST4, 128);
    for (int r = 0; r < 2; r++) {
      memcpy(E0, B.E, sizeof E0);
      memcpy(Q0, B.Q, 8 * NR);
      R(SC->G1, 256 * (jS + 4));
      R(SC->G1 + 256 * jN, MO - 256 * jN);
      R(SC->G1 + RL, 10);
      R(SC->G3, 4096);
      srun0(DUM->set, 1, 5);
    }
    if (memcmp(Q0, B.Q, 8 * NR)) abort();
    for (int i = 0; i < NR; i++)
      for (int s = 12; s < SE; s++)
        if (E0[i * SE + s] != B.E[i * SE + s]) {
          if (s > 21) abort();
          int e = 2 * i + (s & 1);
          if (s > 13 || (e >= X_S && e < 1024)) HN[m].push_back(i * SE + s);
          else if (e > 255) UK[m].push_back(e);
        }
  }
  {
    F x = SC->G1[MO + M_MB] = hashF("m", 0);
    srun0(DUM->set, 1, 5);
    bool k = 0;
    for (int i = 0; i < NR * SE; i++) k |= i % SE > 13 && B.E[i] == x;
    for (int i : HN[1]) k &= B.E[i] != x;
    if (!k) {
      puts("slim: mode wire not rebuilt");
      exit(1);
    }
  }  // the wire f.mb lies in a rebuilt column
  for (int i = 0; i < NR; i++) {
    int8_t t[192];
    cells(t, B.E + i * SE + 22, 6);
    for (int j = 0; j < 3; j++) memcpy(wc + j * NC + 64 * i, t + 64 * j, 64);
  }
  Col c[3] = {wc, wc + NC, wc + 2 * NC};
  commit(c, 3, UW);
  memset(SC, 0, sizeof *SC);
  memset(ST4, 0, 4096);
  if (LUSE[IDSTEP] != 80) abort();
  memset(B.E, 0, 32 * NR * SE);
}
// over a release the coder has no choices: fill levels from the layout and the norm, scale from c
static const int* cwt(u64 nu, bool hi) {
  static int w[64];
  int n[64] = {}, pw = 0;
  bool nm = !(LUSE[IDSTEP] & 64);
  for (int e : UK[1]) n[e >> 6]++;
  for (int b = 0; b < 64; b++) {
    int j = 16 + b / 4,
        x[6] = {15,
                (int)std::min(15ULL, (nu / NC + 11868744) / 23726566),
                15,
                j < jY && j >> 1 != (jS + 4) >> 1 && (nm || j != jN) ? 15 : 0,
                (b == jN && !nm) || (b == jS + 5 && !hi) ? 0 : 15 * std::min(64, std::max(0, O0 + 320 - 64 * b)) / 64,
                (15 * n[b] + 32) / 64},
        far = !b, y = 0;
    for (int i = 0; i < 6; i++) far |= abs(x[i] - (pw >> 4 * i & 15)) > 1, y |= x[i] << 4 * i;
    w[b] = pw = far ? y : pw;
  }
  return w;
}
static Sp<F> SPZ(F0, F0);
static const Obj* SO;
const size_t SCAP = 290000;
int SZ[8];
static const char* cpar(Obj& a) {
  bool z = a.G1[MO + M_F] != F1 || a.G1[MO + M_VK] != VK;
  for (int i = 0; i < NID; i++) z |= a.G1[TO + i] != F0;
  if (z) return "unused";
  NOZ = 1;
  const char* e = PARSE(a);
  NOZ = 0;
  a.pk = 0;
  return e;
}  // the shown child has the one shape of a release
static const char* Slim(Obj& a, u64 cnt, Obj& o, By& b, bool withset = 1, bool rel = 1) {
  if (rel && a.G1[MO + M_MB] != F1) return "not over a release";
  Obj* c[2] = {&a, DUM};
  int f[2] = {1, 0};
  App p = {};
  p.ty = IDSTEP;
  p.cnt = cnt;
  if (!z0(a.pad, 24) || !z0(a.G1 + PA, 4 * SE)) return "not slim";
  grind = merit;
  bool pads = PADON;
  PADON = 0;
  const char* e = Prove(c, f, p, o);
  PADON = pads;
  grind = 0;
  if (e) return strcmp(e, "repad") && strcmp(e, "stall") ? e : "not slim";
  if (lastno != bestno || (a.G1[MO + M_MB] != F0 && o.G1[MO + M_CNT] != a.G1[MO + M_CNT] + fu(ST1)) ||
      memcmp(col[jW + 5], wc, 3 * NC) || memcmp(a.set, o.set, sizeof o.set))
    return "not slim";
  const F* ms = a.G1 + MO;
  int m = ms[M_MB] != F0;
  u64 nu = 0, hi = 0;
  for (int i = 0; i < NC; i++) nu += a.z[i] * a.z[i];
  Bw r;
  auto g = [&](const F* x, int n) {
    for (; n--; x++) {
      hi |= x->l[3] >> 62;
      for (int i = 0; i < 8; i++) r.put(((uint32_t*)x)[i], i < 7 ? 32 : 30);
    }
  };
  auto gz = [&](const F& x, const F& d) {
    r.put(x != d, 1);
    if (x != d)
      for (int i = 0; i < 8; i++) r.put(((uint32_t*)&x)[i], i < 7 ? 32 : 31);
  };
  r.put(len(o.set), 13);
  r.put(len(o.set + 4096), 13);
  r.put(lastno, 16);
  r.put(nu, 43);
  r.put((o.G1[MO + M_CNT] * raw(1)).l[0], 40);
  for (int i = 0; i < 512; i++)
    if (sm(i)) gz(ms[i], DF[i]);
  for (Obj* x : {&a, &o}) {
    g(x->m1[0], 6 * LX);
    for (int i = 0; i < NS_; i++) gz(x->sc[i], F0);
    g(x->m2[0], 3 * LN);
  }
  gz(a.nonce, F0);
  SZ[0] = r.sz();
  g(a.Uy, 256);
  for (int j : UJ) {
    g(o.G1 + 256 * j, 256);
    g(o.G3 + 64 * j, 64);
  }
  SZ[1] = r.sz();
  for (int i = 0; i < SM; i++) gz(o.G3[64 * K + i], i ? o.G3[64 * K + i - 1] : F0);
  SZ[2] = r.sz();
  for (int x : HN[m]) g(B.E + x, 1);
  {
    F w[64];
    for (int i = 0; i < 64; i++) w[i] = fi(CB[64 * jW + i]);
    ntt64(w);
    for (auto& x : w) hi |= x == F0;
  }
  if (hi) return "not slim";
  SZ[3] = r.sz();
  if (withset)
    for (int c = 0; c < 2; c++)
      for (int i = 0, n = 8 * len(o.set + 4096 * c); i < n; i++) r.put(((uint32_t*)(o.set + 4096 * c))[i], 32);
  SZ[4] = r.sz();
  for (int i = 0; i < 64 * K; i += 3) r.put(CB[i] + 2 + (i + 1 < 64 * K ? 5 * CB[i + 1] + 25 * CB[i + 2] + 60 : 0), 7);
  for (int i = 0; i < NR; i += 32) {
    u64 y[32], s = 0;
    for (int t = 0; t < 32; t++) {
      i64 v = _mm512_test_epi8_mask(_mm512_loadu_si512(col[jY] + 64 * (i + t)), _mm512_set1_epi8(1)) << (64 - YB);
      v >>= 64 - YB;
      s |= y[t] = v < 0 ? -2 * v - 1 : 2 * v;
    }
    int w = s ? 64 - __builtin_clzll(s) : 0;
    r.put(w, 6);
    for (int t = 0; t < 32; t++) r.put(y[t], w);
  }
  SZ[5] = r.sz();
  memcpy(kc, col[jG + 1], NC);
  memset(kc + 32 * (256 * (jS + 4) - 4096), 0, 32 * 512);
  for (int i = 0; i < 512; i++)
    if (sm(i)) memset(kc + 32 * (MO - 4096 + i), 0, 32);
  memset(kc + NC, 0, NC);
  for (int e : UK[m]) memcpy(kc + NC + 32 * e, col[jW] + 32 * e, 32);
  Col u[6] = {col[0], col[1], col[jG], kc, col[jG + 2], kc + NC};
  int8_t q[384];
  for (int i = 0; i < 6; i++) memcpy(q + 64 * i, CB + 64 * (i < 5 ? UJ[i] : jW), 64);
  static int32_t* z = al<int32_t>(NC);
  fold(u, 6, q, z);
  b.clear();
  zenc(z, q, u, m ? cwt(nu, len(o.set + 4096)) : 0, b, r);
  SZ[6] = b.size();
  b.insert(b.end(), r.b.begin(), r.b.begin() + r.sz());
  return b.size() - SZ[4] + SZ[3] > SCAP ? "not slim" : 0;
}
static const char* unslim(const By& b, Obj& o, const F* set = 0, bool rel = 1) {
  o.hu = o.pk = 0;
  SO = 0;
  if (b.size() < 268) return "format";
  uint32_t l;
  memcpy(&l, &b[256], 4);
  if (l < 4 || l > (b.size() - 260) / 2) return "format";
  Br r;
  r.p = b.data() + 260 + 2 * l;
  r.e = 8 * (b.size() - 260 - 2 * l);
  const unsigned char* ze = r.p;
  bool sh = 0;
  auto g = [&](F* x, int n) {
    for (; n--; x++)
      for (int i = 0; i < 8; i++) ((uint32_t*)x)[i] = r.get(i < 7 ? 32 : 30);
  };
  auto gz = [&](F& x, F d) {
    x = d;
    if (r.get(1)) {
      for (int i = 0; i < 8; i++) ((uint32_t*)&x)[i] = r.get(i < 7 ? 32 : 31);
      if (x == d || !canon(&x, 1)) sh = 1, x = d;
    }
  };
  int l0 = r.get(13), l1 = r.get(13);
  o.nonce = fu(r.get(16));
  u64 nu = r.get(43), cnt = r.get(40);
  if (l0 > 4096 || l1 > 4096 || nu > BZ2 || b.size() > SCAP + (set ? 0 : 32 * (l0 + l1))) return "format";
  Obj& a = *SC;
  F* ms = a.G1 + MO;
  memset(o.G1, 0, sizeof o.G1);
  memset(o.G3, 0, sizeof o.G3);
  for (int i = 0; i < 512; i++)
    if (sm(i)) gz(ms[i], DF[i]);
  int m = ms[M_MB] != F0;
  if (rel && ms[M_MB] != F1) return "not over a release";
  for (Obj* x : {&a, &o}) {
    g(x->m1[0], 6 * LX);
    for (int i = 0; i < NS_; i++) gz(x->sc[i], F0);
    g(x->m2[0], 3 * LN);
  }
  gz(a.nonce, F0);
  g(a.Uy, 256);
  static F U[K * 256], hn[2048], T[128], er[NR], V[K * 64], y[320];
  for (int j : UJ) {
    g(U + 256 * j, 256);
    g(o.G3 + 64 * j, 64);
  }
  for (int i = 0; i < SM; i++) gz(o.G3[64 * K + i], i ? o.G3[64 * K + i - 1] : F0);
  g(hn, HN[m].size());
  if (set) memcpy(o.set, set, sizeof o.set);
  else {
    memset(o.set, 0, sizeof o.set);
    for (int c = 0; c < 2; c++)
      for (int i = 0; i < 8 * (c ? l1 : l0); i++) ((uint32_t*)(o.set + 4096 * c))[i] = r.get(32);
  }
  if (sh || r.bad || len(o.set) != l0 || len(o.set + 4096) != l1 || !canon(o.set, 8192)) return "format";
  int8_t cb[64 * K + 2], q[64 * K];
  for (int i = 0; i < 64 * K; i += 3) {
    int v = r.get(7);
    sh |= v > (i + 1 < 64 * K ? 124 : 4);
    cb[i] = v % 5 - 2;
    cb[i + 1] = v / 5 % 5 - 2;
    cb[i + 2] = v / 25 - 2;
  }
  static u64 Y[NR];
  for (int i = 0; i < NR; i += 32) {
    int w = r.get(6);
    u64 s = 0;
    if (w > YB) return "format";
    for (int t = 0; t < 32; t++) {
      u64 v = r.get(w);
      s |= v;
      Y[i + t] = (v & 1 ? ~(v >> 1) : v >> 1) & ((1ULL << YB) - 1);
    }
    sh |= w != (s ? 64 - __builtin_clzll(s) : 0);
  }
  static int32_t *z = al<int32_t>(NC), *z2 = al<int32_t>(NC);
  for (int i = 0; i < 6; i++) memcpy(q + 64 * i, cb + 64 * (i < 5 ? UJ[i] : jW), 64);
  if (sh || !zdec(b.data(), ze, q, m ? cwt(nu, l1) : 0, r, z) || !r.end()) return "format";
  memcpy(o.cb, cb, 64 * K);
  o.hc = 1;
  Col c[K];
  int8_t* t = kc;
  auto N = [&](int j) {
    c[j] = t;
    t += NC;
    return t - NC;
  };
  cells(N(jS + 4), o.set, 4096);
  cells(N(jS + 5), o.set + 4096, 4096);
  commit(c + jS + 4, 2, U + 256 * (jS + 4));
  memcpy(a.G1 + 256 * (jS + 4), U + 256 * (jS + 4), 16384);
  memcpy(U + 256 * jS, U + 256 * (jS + 4), 16384);
  c[jS] = c[jS + 4];
  c[jS + 1] = c[jS + 5];
  memcpy(SPb[0], U + 256 * jG, 16384);
  memcpy(SPb[1], a.Uy, 8192);
  memcpy(SPb[1] + 1024, U + 256 * (jG + 2), 8192);
  {
    const F* el[6];
    F* d[6];
    int cn[6], r0[6];
    for (int i = 0; i < 6; i++) {
      el[i] = (F*)SPb[i / 2] + 256 * (i & 1);
      d[i] = i < 4 ? a.T + 64 * i : ST4 + 64 * (i - 4);
      cn[i] = 256;
      r0[i] = 1024 * (i & 1);
    }
    prehashN(4, el, cn, r0, d);
  }
  if (m) {
    memcpy(a.set, o.set, sizeof o.set);
    if (const char* e = cpar(a)) return e;
  }
  srun0(o.set, nu, cnt);
  if (XE(X_S + M_CNT) != fu(cnt) || (m && fu(cnt) != ms[M_CNT] + fu(ST1))) return "format";
  {
    int i = 0;
    for (int q : HN[m]) B.E[q] = hn[i++];
    for (int q : UK[m]) XE(q) = F0;
    vaxpy(y, U, U + 256, fu(256), 256);
    for (i = 0; i < 256; i++) XE(i) = y[i];
  }
  for (int j = 0; j < 5; j++) N(jW + j);
  for (int i = 0; i < NR; i++) {
    int8_t s[320];
    cells(s, B.E + i * SE + 12, 10);
    for (int j = 0; j < 5; j++) memcpy((int8_t*)c[jW + j] + 64 * i, s + 64 * j, 64);
  }
  for (int j = 0; j < 3; j++) {
    c[jW + 5 + j] = wc + j * NC;
    bitcol(N(j < 2 ? jP + j : jN), SPb[j]);
  }
  bitcol(N(jQ), B.Q);
  bitcol(N(jY), Y);
  cells(N(jG + 1), a.G1 + 4096, 4096);
  memcpy(U + 256 * (jW + 5), UW, sizeof UW);
  memset(U + 256 * (jP + 2), 0, 16384);
  c[jP + 2] = c[jP + 3] = wc + 3 * NC;
  for (int i = 0; i < 7; i++) {
    int j = i < 2 ? 2 + i : i < 5 ? jG + 1 + i : jS - 3 + i;
    c[j] = dc + i * NC;
    memcpy(U + 256 * j, DU + 256 * i, 8192);
  }
  Col d[K];
  int id[K], n = 0;
  for (int j = 2; j < K; j++)
    if (j != jG && j != jG + 2 && nzc(c[j])) {
      memcpy(q + 64 * n, cb + 64 * j, 64);
      d[n++] = c[j];
    }
  fold(d, n, q, z2);
  for (int i = 0; i < NC; i++) {
    int v = z[i] + z2[i];
    sh |= v != (int16_t)v;
    o.z[i] = v;
  }
  if (sh) return "format";
  n = 0;
  for (int j : {jW + 1, jW + 2, jW + 3, jW + 4, jP, jP + 1, jQ, jY}) {
    id[n] = j;
    d[n++] = c[j];
  }
  {
    static F u[9 * 256];
    const int16_t* w = o.z;
    commitM(d, n, u, &w, 1, y);
    for (int i = 0; i < n; i++) memcpy(U + 256 * id[i], u + 256 * i, 8192);
  }
  static F ch[K][64];
  for (int j = 0; j < K; j++) {
    for (int i = 0; i < 64; i++) ch[j][i] = fi(-cb[64 * j + i]);
    ntt64(ch[j]);
  }
  {
    F *w = ch[jW], s[64], v = -F1;
    for (int i = 0; i < 64; i++) {
      s[i] = v;
      v *= w[i];
    }
    if (v == F0) return "format";
    v = inv(-v);
    for (int i = 63; i >= 0; i--) {
      F u = w[i];
      w[i] = s[i] * v;
      v *= u;
    }
  }
  auto sub = [&](F* y, const F* w, int st, bool nt) {
    F s[64];
    for (int j = 0; j < K; j++)
      if (j != jW) {
        memcpy(s, w + st * j, 2048);
        if (nt) ntt64(s);
        vmul(s, s, ch[j], 64);
        for (int i = 0; i < 64; i++) y[i] += s[i];
      }
    vmul(y, y, ch[jW], 64);
  };
  for (int i = 0; i < 256; i += 64) sub(y + i, U + i, 256, 0);
  memcpy(U + 256 * jW, y, 8192);
  memcpy(o.G1, U, 32 * MO);
  memcpy(o.Uy, U + 256 * jY, 8192);
  for (int J = 0; J < 2; J++)
    for (int i = 0; i < 64; i++)
      if (i >> 1 != 24) o.G1[MO + 64 * J + i] = XE(1024 * J + X_S + i);
  o.G1[TO + IDSTEP] = F1;
  memcpy(o.G1 + RL, o.G1 + RZ, 320);
  memset(o.G1 + RZ, 0, 320);
  memset(o.pad, 0, 768);
  if (!z0(a.G1 + PA, 8192 - PA)) return "unused";
  cells(t, o.G1, 8192);
  Col s[2] = {t, t + NC};
  commit(s, 2, o.UG);
  pre2(o.UG, T);
  memcpy(o.T, T, 4096);
  Sp<F> sp(F0);
  sp.abT(T);
  sp.abT(T + 64);
  for (int i = 0; i < NZ; i++) sp.sq();
  prehash(o.Uy, 256, 0, T);
  memcpy(o.T + 128, T, 2048);
  o.hu = 1;
  o.fy = ctag(o);
  sp.abT(T);
  for (int i = 0; i < LX; i++) {
    F a[7];
    memcpy(a, o.m1[i], 192);
    a[6] = i < NS_ - 21 ? o.sc[21 + i] : F0;
    sp.ab(a, 7);
  }
  sp.ab(o.sc, 21);
  F rr[LN];
  for (int i = 0; i < LN; i++) {
    sp.ab(o.m2[i], 3);
    rr[i] = sp.sq();
  }
  SPZ = sp;
  eqF(rr, LN, er);
  rowsB(er, o.G3 + 64 * K + SM);
  n = 0;
  for (int j = 2; j < K; j++)
    if ((j < jG || j > jG + 2) && j != jW && j != jS && j != jS + 1 && nzc(c[j])) {
      id[n] = j;
      d[n++] = c[j];
    }
  evalV(d, n, er, V);
  for (int i = 0; i < n; i++) memcpy(o.G3 + 64 * id[i], V + 64 * i, 2048);
  memcpy(o.G3 + 64 * jS, o.G3 + 64 * (jS + 4), 4096);
  {
    const int16_t* w = o.z;
    evalV16(&w, 1, er, y);
  }
  ntt64(y);
  sub(y, o.G3, 64, 1);
  intt64(y);
  memcpy(o.G3 + 64 * jW, y, 2048);
  SO = &o;
  return parse(o);
}
// right after unslim: Decide, the child is a release, the nonce is the prescribed one (then these are the only bytes
// for this object)
static const char* DecideS(Obj& o) {
  if (SO != &o) return "not the last unslim";
  if (SC->G1[MO + M_MB] != F1) return "not over a release";
  if (const char* e = Decide(o)) return e;
  grind = merit;
  int n = best(SPZ, o.T + 192);
  grind = 0;
  return o.nonce == fu(n) ? 0 : "nonce";
}
