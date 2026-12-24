// step table (virtual lanes): glue between the common circuit and the step tables; API for steps.h
#pragma once
#include <map>
Stp SR[NID];
F* lV;
int NSR, NSGR, NSP, NSW, CAPR, CAPW, CAPG, CAPP;
enum {
  I_F = 0,
  I_H = 2,
  I_ST = 34,
  I_W = 37,
  I_NM = 49,
  I_R = 113,
  I_Q = 123,
  I_P = 171,
  I_N = I_P + PW * 52,
  NR64 = 10,
  NR16 = 48,
  O_H = 0,
  O_F = 16,
  O_M = 18
};  // sources: flags, 2x16 header words, stamps (own,0,1), openings, name words, 64-bit words, 16-bit pieces,
    // permutation outputs
const int NOM = 3 + NK;
static struct {
  int operator[](int i) { return i < 3 ? OPM[i] : kx(i - 3) - X_S; }
} OM;
static bool RELS;  // round-1 messages set by the step
static W SRC[I_N], INC[I_N], one;
static bool USE[I_N], TIED[I_N], OUTS[64];
static u64 RV[NR64 + NR16];
static int GN, n64, n16, ARI, POUT = PW;
static int FRS, RDS;
static void free2() { FRS |= 2; }  // the step reads slot 1 as a free witness
static void bad(const char* s) {
  printf("step %d: %s\n", B.st, s);
  exit(1);
}
static inline W xnode(int s) { return W{B.put(O_EXT, s, 0, 0, B.xe[s])}; }
// ---- API (inside step(): W, + - * cm cma ca dbl nvar ip Sp work on step wires; use one, never W1)
static void tie0(int k, W a, W c) {
  if (TIED[k]) bad("source tied twice");
  if (k >= I_H && k < I_ST && !(ARI >> (k - I_H) / 16 & 1)) bad("header of an absent child");
  if (k >= I_W && k < I_W + 12 && OPC[k - I_W] < 4) RDS |= 1 << OPC[k - I_W] / 2;
  TIED[k] = USE[k] = 1;
  xset(XI + 2 * k, a);
  xset(XI + 2 * k + 1, c);
}  // a*source=c
static W in(int k) {
  if (!INC[k].i) {
    INC[k] = nvar(SRC[k].v());
    tie0(k, one, INC[k]);
  }
  return INC[k];
}  // a wire equal to source k
static void req(W a, W b) { musteq(C_N, a, b); }
static void rmul(W a, W b, W c, int ck = C_N) { must(ck, a, b, c); }  // a=b; a*b=c
static void tie(int k, W c) {
  if (INC[k].i) req(INC[k], c);
  else tie0(k, one, c);
}  // source k = c: no wire, no step row
static void out(int i, W x) {
  if (OUTS[i]) bad("output set twice");
  OUTS[i] = 1;
  xset(XO + i, x);
}  // header word i; every output left unset is pinned to 0
static void msg(int m, W x) {
  int i = 0;
  while (OM[i] != m)
    if (++i == NOM) bad("no such message");
  if (i < 3)
    for (int k = 0; k < 12; k++)
      if (OPT[k] == i) {
        if (TIED[I_W + k]) bad("opening read before its point");
        if (!B.rec)
          B.E[(X_O + k) / 2 * SE + 12 + (k & 1)] = B.v[SRC[I_W + k].i] = HOOK_VALUE(AT_OPEN, opn(k, x.v()), k);
      }
  out(O_M + i, x);
}
static void rel(int k, W x) {
  RELS = 1;
  if (((k >= S_L0 && k <= S_R1) || (k >= W_L && k <= W_O) || k == F_L) && x.i != one.i)
    must(C_N, x, x, x); /* selectors are bits */
  FRS |= k == F_L ? 4 : k == W_L || k == W_R ? 8 : 0;
  if (FRS >= 12) bad("wide reading of a free low column");
  for (int i : {A_L0O1, A_L0R1, A_L1R1, B_L0, S_L0, S_L1, A_L0O0}) RDS |= i == k;
  for (int i : {A_R0O0, A_R0R0, A_L0R1, A_L1R1, A_R1O1, B_R1O1, S_R0, S_R1}) RDS |= 2 * (i == k);
  out(O_M + 3 + k, x);
}
static void rel(std::initializer_list<int> p, std::initializer_list<int> m = {}) {
  RELS = 1;
  for (int k : p) rel(k, one);
  for (int k : m) rel(k, W0 - one);
}  // set relation (circuit.h): coefficient k = x; lists of +1 and -1; rel({}) leaves S3 free; a step that never calls
   // rel outputs the empty set
static void wide() { rel({W_L, V_L, W_R, V_R, W_O}); }
static W p12(W x) {
  for (int i = 0; i < 12; i++) x = x * x;
  return x;
}
static W opw(int k, W x12) {
  W a = in(I_W + k);
  return a + x12 * in(I_W + k + 1);
}  // all three sets 2^13; x^4096; wide opening from openings k,k+1
static W bitw(int b) {
  W x = nvar(b ? F1 : F0);
  rmul(x, x, x);
  return x;
}
static W rng(const u64* x, int n) {
  W s = W0;
  F y = {{x[0], n > 64 ? x[1] : 0, n > 128 ? x[2] : 0, n > 192 ? x[3] : 0}};
  while (n) {
    int l = n % 64 == 0 && n64 < NR64 ? 64 : n % 16 == 0 && n16 < NR16 ? 16 : 1;
    n -= l;
    u64 v = l == 64 ? y.l[n / 64] : fbits(y, n, l);
    W w;
    if (l == 1) w = bitw(v);
    else {
      int k = l == 64 ? n64++ : NR64 + n16++;
      RV[k] = v;
      w = nvar(fu(v));
      tie(I_R + k, w);
    }
    s = !s.i ? w : l == 1 ? dbl(s, w) : cma(s, l == 64 ? fu(1ULL << 32) * fu(1ULL << 32) : fu(65536), w);
  }
  return s;
}  // a value in [0,2^n)
static void inr(W e, int n) {
  F y = e.v() * raw(1);
  if (n == 64 && n64 < NR64) {
    RV[n64] = y.l[0];
    tie(I_R + n64++, e);
  } else req(e, rng(y.l, n));
}  // e in [0,2^n)
const int NMW = 11;
// ---- glue
static void pglue(int j) {
  W s[PW];
  for (int i = 0; i < PW; i++) s[i] = xnode(XP + PW * j + i);
  W1 = xnode(XP + 320 + j);
  perm(s);
  W1.i = 1;
  memcpy(SRC + I_P + PW * j, s, sizeof s);
}
static void sperm(W* s) {
  int j = B.sp++, id = B.st;
  if (j >= CAPP) bad("permutations full");
  xset(XP + 320 + j, one);
  for (int i = 0; i < PW; i++) xset(XP + PW * j + i, s[i]);
  if (!B.rec) {
    B.st = -1;
    std::swap(B.nn, GN);
    pglue(j);
    std::swap(B.nn, GN);
    B.st = id;
  }
  for (int i = 0; i < PW; i++) s[i] = i < POUT ? in(I_P + PW * j + i) : W0;
}
#include "lanes_all.h"
#include "steps.h"
alignas(64) static F SL_[SBN + 2064], *SL = SL_ + 7, SP_[SBN + 8];
static std::vector<int> PWI[NID];  // local numbering: 0, wires 1..w8, linear nodes sorted by (depth, op); O_EXT =
                                   // constant x wire, batched (constants first in cs)
static inline int w8(const Stp& s) { return (s.nw + 7) & ~7; }
static void sbwd(const Stp& s, const F* x, F* l) {
  const F* c = s.cs.data();
  F* g = SL;
  int m = s.nd.size(), w = w8(s), p = 0;
  memset(g, 0, 32 * (m + w + 1));
  for (auto& e : s.o) {
    if (e.second == p) g[p] += x[e.first];
    else g[p = e.second] = x[e.first];
  }
  for (int i = m; i > 0; i--) {
    const Nd& n = s.nd[i - 1];
    F y = g[w + i];
    switch (n.op) {
      case O_EXT:
        SP_[n.c] = y;
        g[n.b] += y;
        break;
      case O_LV: lX[n.b * LS + n.a] += y; break;
      case O_MX: MXG[n.a] += y; break;
      case O_ADD:
        g[n.a] += y;
        g[n.b] += y;
        break;
      case O_SUB:
        g[n.a] += y;
        g[n.b] -= y;
        break;
      case O_DBL:
        g[n.a] += y + y;
        g[n.b] += y;
        break;
      case O_M5: {
        F t = y + y;
        g[n.a] += t + t + y;
        g[n.b] += y;
        break;
      }
      case O_CM: g[n.a] += y * c[n.c]; break;
      case O_CMA:
        g[n.a] += y * c[n.c];
        g[n.b] += y;
        break;
    }
  }
  auto& v = PWI[&s - SR];
  vmul(SP_, SP_, c, v.size());
  for (size_t i = 0; i < v.size(); i++) g[v[i]] += SP_[i];
  memcpy(l, g + 1, 32 * w);
}
static void sloc(Stp& s) {
  int N = s.nd.size(), w = w8(s);
  std::vector<int> m(N), k(N), r, &v = PWI[&s - SR];
  std::vector<Nd> d;
  std::vector<F> c;
  v.clear();
  auto L = [&](int& x) {
    if (x && x < SB) bad("reads a common node");
    x = x ? m[x - SB] : 0;
  };
  auto D = [&](int x) { return x < SB ? 0 : k[x - SB] >> 4; };
  for (int i = 0; i < N; i++) {
    Nd& n = s.nd[i];
    if (n.op == O_VAR) {
      if (n.b) bad("declares a common cell");
      m[i] = 1 + n.a;
    } else {
      if (n.op == O_CA || n.op == O_EXT) bad("op");
      if (n.op >= O_CM && n.a >= SB && !D(n.a)) n.op = O_EXT;
      k[i] = 16 * (1 + std::max(D(n.a), D(n.b))) + n.op;
      r.push_back(i);
    }
  }
  std::stable_sort(r.begin(), r.end(), [&](int a, int b) { return k[a] < k[b]; });
  for (int i : r) {
    Nd n = s.nd[i];
    if (n.op < O_LV) L(n.a), L(n.b);
    if (n.op == O_EXT) {
      c.push_back(s.cs[n.c]);
      n.c = v.size();
      v.push_back(n.a);
    }
    d.push_back(n);
    m[i] = w + d.size();
  }
  while (v.size() & 7) v.push_back(1), c.push_back(F0);
  for (auto& n : d)
    if (n.op == O_CM || n.op == O_CMA) {
      c.push_back(s.cs[n.c]);
      n.c = c.size() - 1;
    }
  for (auto& e : s.o) L(e.second);
  std::sort(s.o.begin(), s.o.end(),
            [](auto& a, auto& b) { return a.second < b.second || (a.second == b.second && a.first < b.first); });
  s.nd = d;
  s.cs = c;
}
static void srun(int id, const App& p) {
  B.st = id;
  B.nn = SB;
  B.sw = B.sr = B.sg = B.sp = n64 = n16 = ARI = 0;
  memset(INC, 0, sizeof INC);
  memset(TIED, 0, sizeof TIED);
  memset(OUTS, 0, sizeof OUTS);
  if (!B.rec) laneread(id);
  one = nvar(F1);
  B.one = one.i;
  RELS = FRS = RDS = 0;
  if (!step(id, p)) must(C_N, W0, W0, one);
  if (RDS & ~(ARI | FRS)) bad("set of an absent child");
  if (B.rec && !(LUSE[id] & 16) && !memchr(TIED + I_NM, 1, 22)) LUSE[id] |= 80;
  if (!RELS) rel({B_O1, W_O}, {P_1});
  if (LUSE[id] & 16)
    for (int k = I_NM; k < I_R; k++)
      if (TIED[k]) bad("reads the name of a free column");
  if (B.nn > SB + SBN || B.sw > CAPW || B.sr > CAPR || B.sg > CAPG) bad("too large");
  B.st = -1;
}
// SRC[<I_R] are set by the caller; hw = the 16 header cells
static void steps(const App& p, const W* fl, W* hw) {
  GN = B.nn;
  memset(SRC + I_R, 0, 4 * (I_N - I_R));
#ifdef STOCK
  if (B.rec) {
    CAPP = std::min(52, 128 - B.ns[1]);
    CAPW = 2048 - B.nw[1];
    CAPG = std::min(16, 512 - B.ng[1]);
    CAPR = 2 * HF - B.n1[1] - (I_P + PW * CAPP + O_M + NOM + 1);
    CAPR = std::min(CAPR - 116, 2560);
    if (CAPP > (I_N - I_P) / PW || 2 * I_N > XO - XI || PW * CAPP > 320 || O_M + NOM > XK - XO) bad("slot tables");
    NSR = NSGR = NSP = NSW = 0;
    memset(USE, 0, sizeof USE);
    if (!lV) lV = al<F>(NID * NR);
    memset(lV, 0, 32 * NID * NR);
#else
  if (B.rec) {
    CAPP = std::min(52, 128 - B.ns[1]);
    CAPW = 2048 - B.nw[1];
    CAPG = std::min(16, 512 - B.ng[1]);
    CAPR = 2 * HF - B.n1[1] - (I_P + PW * CAPP + O_M + NOM + 1);
    CAPR = std::min(CAPR, 2560);
    if (CAPP > (I_N - I_P) / PW || 2 * I_N > XO - XI || PW * CAPP > 320 || O_M + NOM > NXE - XO) bad("slot tables");
    NSR = NSGR = NSP = NSW = 0;
    memset(USE, 0, sizeof USE);
    if (!lV) lV = al<F>(NID * NR);
    memset(lV, 0, 32 * NID * NR);
#endif
    for (int id = 0; id < NID; id++) {
      Stp& s = SR[id];
      s = Stp();
      B.nd.swap(s.nd);
      B.cs.swap(s.cs);
      B.so = &s.o;
      srun(id, p);
      B.nd.swap(s.nd);
      B.cs.swap(s.cs);
      s.nw = B.sw;
      B.st = id;
      sloc(s);
      B.st = -1;
      s.nr = B.sr;
      s.ng = B.sg;
      s.np = B.sp;
      s.nb = 64 * n64 + 16 * n16;
      NSR = std::max(NSR, s.nr);
      NSGR = std::max(NSGR, s.ng);
      NSP = std::max(NSP, s.np);
      NSW = std::max(NSW, (s.nw + 7) & ~7);
    }
  }
  memset(B.xe, 0, 32 * NXE);
  memset(RV, 0, sizeof RV);
  for (int i = 0; i < CAPW; i++) B.E[i * SE + 15] = F0;
  B.sp = 0;
  if (!B.rec) srun((unsigned)p.ty % NID, p);
  B.nn = GN;
  for (int j = B.sp; j < NSP; j++) pglue(j);
  musteq(C_T1, evar(7, 1, F1), W1);
  for (int k = 0; k < I_N; k++)
    if (USE[k]) {
      u64 x = k >= I_R && k < I_P ? RV[k - I_R] : 0;
      if (k >= I_Q && k < I_P) SRC[k] = rngb(x, 16);
      else if (k >= I_R && k < I_Q) {
        W lo = lohi(790 + k - I_R, 0, x & (~0ULL >> 2));
        SRC[k] = cma(lohi(790 + k - I_R, 1, x >> 62), fu(1ULL << 62), lo);
      }
      W a = xnode(XI + 2 * k);
      must(C_TI, a, SRC[k], xnode(XI + 2 * k + 1));
    }
  for (int i = 0; i < O_M + NOM; i++) {
    W x = xnode(XO + i);
    F v = x.v();
    W y = i < O_F ? hw[i] = evar(6, 1024 + X_S + 32 + i, v) : i < O_M ? fl[i - O_F] : evar(6, X_S + OM[i - O_M], v);
    musteq(C_TO, y, x);
  }
  for (int r = 0; r < NSR; r++) {
    W a = xnode(3 * r), b = xnode(3 * r + 1), c = xnode(3 * r + 2);
    row1(a, b, c);
  }
  for (int g = 0; g < NSGR; g++) {
    W a[65];
    for (int i = 0; i < 65; i++) a[i] = xnode(XG + 65 * g + i);
    rowg(a, a + 32, 32, a[64]);
  }
  if (B.nn > SB) bad("node table full");
}
