// linear DAG + gate rows; Poseidon (t=5, rate 4, x^5, 8+56, dense MDS; poseidon_constants.h). Options: STOCK = FIPS 204
// signatures in Keccak leaves, no coin cap; NOCAP = no coin cap; STAMPRULE = ranged stamp words
#pragma once
#include "kernels.h"
#include "vectors.h"
#if defined STOCK && !defined NOCAP
#define NOCAP  // the standard variant has no coin cap
#endif
#if defined NOPAD && !defined ZEROPAD
#define ZEROPAD  // NOPAD: the circuit does not check pads; ZEROPAD: the prover leaves them 0
#endif
#if defined NOPAD && !defined BZX
#define BZX (13ULL << 37)  // bz^2 = 1.406 * 2^42 without pads
#endif
#ifdef STAMPRULE
#define ST1 1  // the stamp word is ranged by the steps
#else
#define ST1 0  // the stamp word is 0
#endif
#ifndef NXL
#define NXL 7  // lanes on the free columns, S+NID+NXL<=160
#endif
#ifdef NOCAP
const int NW = 8, NE = 6 + NW, SE = 2 * NE, S = SE + 64, jG = 4, jW = 10, jP = jW + NW, jS = jP + 4, jN = jS + 6,
          jQ = jN + 1, NB = 7, jY = jQ + 1, K = jY + 1, MO = (K - 1) * 256, LX = 15, NX = 1 << LX, QR = 1024,
          NCE = (K * 64 + 95) / 96;
#else
const int NW = 8, NE = 6 + NW, SE = 2 * NE, S = SE + 64, jG = 4, jW = 10, jP = jW + NW, jS = jP + 4, jN = jS + 6,
          jQ = jN + 1, NB = 7, jY = jQ + 1, K = jY + 1, MO = (K - 1) * 256, LX = 15, NX = 1 << LX, QR = 296,
          NCE = (K * 64 + 95) / 96;
#ifndef CCAP
#define CCAP 170  // cap on |c_j|^2 of every fold coin
#endif
#endif
#ifndef BZX
#define BZX (1ULL << 37)  // weight of the 43rd norm element
#endif
const u64 BZ2 = (1ULL << 42) - 1 + BZX;  // bz^2
const int NPC = 6400;                    // most entries of z that are kept apart as too large (pi, pz)
#ifdef NOCAP
const int SG = MO + 128, RL = MO + 182, RZ = 4086, PA = MO + 240, PS = PA + 4 * SE, NID = 40, SM = S + NID + NXL,
          TO = MO + 200, HO = MO + 96, O0 = 64 * K + SM + 64, YM = 56,
          cB[28] = {4,  5,  7,  8,  6,  9,  -1, -1,     -1, -1, -1, -1, 10, 11,
                    12, -1, 13, 14, 15, 16, 17, jS + 2, -1, -1, -1, -1, -1, -1},
          jM = jS + 3, jZ[6] = {0, 2, 1, 3, jS, jS + 1}, NSG = 33 + NCE, QS = 800, HF = NX / 2, PR = 12288,
          LA = 20;  // half = PR S-box rows, then product rows; LA,LA+1 = mask lanes
#else
const int SG = MO + 128, RL = MO + 182, RZ = 4086, PA = MO + 240, PS = PA + 4 * SE, NID = 40, SM = S + NID + NXL,
          TO = MO + 200, HO = MO + 96, O0 = 64 * K + SM + 64, YM = 56,
          cB[28] = {4,  5,  7,  8,  6,  9,  -1, -1,     -1, -1, -1, -1, 10, 11,
                    12, -1, 13, 14, 15, 16, 17, jS + 2, -1, -1, -1, -1, -1, -1},
          jM = jS + 3, jZ[6] = {0, 2, 1, 3, jS, jS + 1}, NSG = 33 + NCE, QS = 0, QL = 800, HF = NX / 2, PR = 12288,
          LA = 20;  // half = PR S-box rows, then product rows; LA,LA+1 = mask lanes
#endif
const int PW = 5, NOV = 416, NP1 = 72, NPS = 76;
static inline int prow(int hf, int h, int k) {
  return HF * hf + 4096 * (k >> 5) + 32 * h + (k & 31);
}  // S-box k<96 of permutation h<128 in half hf; NP1 = permutations of a slot-1 child
static inline int gpos(int e) { return e >= RZ && e < 4096 ? RL + e - RZ : e; }
enum { X_U = 0, X_Y = 256, X_V = 512, X_Z = 576, X_T = 704, X_S = 960 };
enum {
  M_R = 0,
  M_RX = 11,
  M_AL = 26,
  M_RHO,
  M_V,
  M_VB,
  M_ETA,
  M_F,
  M_ONE,
  M_A,
  M_B,
  M_M,
  M_FA,
  M_FB,
  M_CNT,
  M_HDR,
  M_VK,
  M_NAME,
  M_MB,
  M_D1,
  M_D2,
  M_FQ,
  M_NU = 48
};
// check labels; a bit of DEL switches one off
#ifdef NOCAP
enum {
  C_REC,
  C_EVAL,
  C_NORM,
  C_NUR,
  C_PROJ,
  C_BOOL,
  C_PRE,
  C_PLINK,
  C_YLINK,
  C_Z,
  C_MSG,
  C_SLINK,
  C_OPEN,
  C_SETY,
  C_APP,
  C_REG1,
  C_REG2,
  C_REGB,
  C_FIN1,
  C_FIN2,
  C_ZBITS,
  C_CBITS,
  C_FOLDU,
  C_FOLDV,
  C_OUT,
  C_VK,
  C_FLAG,
  C_CANON,
  C_NLINK,
  C_NPRE,
  C_RM,
  C_TB,
  C_TS,
  C_T1,
  C_TI,
  C_TO,
  C_MODE,
  C_ID,
  C_CNT,
  C_U0,
  C_TAU,
  C_UV,
  C_ONE,
  C_PIN,
  C_N
};
#else
enum {
  C_REC,
  C_EVAL,
  C_NORM,
  C_NUR,
  C_PROJ,
  C_BOOL,
  C_PRE,
  C_PLINK,
  C_YLINK,
  C_Z,
  C_MSG,
  C_SLINK,
  C_OPEN,
  C_SETY,
  C_APP,
  C_REG1,
  C_REG2,
  C_REGB,
  C_FIN1,
  C_FIN2,
  C_ZBITS,
  C_CBITS,
  C_FOLDU,
  C_FOLDV,
  C_OUT,
  C_VK,
  C_FLAG,
  C_CANON,
  C_NLINK,
  C_NPRE,
  C_RM,
  C_TB,
  C_TS,
  C_T1,
  C_TI,
  C_TO,
  C_MODE,
  C_ID,
  C_CNT,
  C_U0,
  C_TAU,
  C_UV,
  C_ONE,
  C_PIN,
  C_LC,
  C_N
};
#endif
extern u64 DEL;
static inline bool on(int c) { return !(DEL >> c & 1); }
#ifdef HOOKS  // places where a test may read or change what the prover has computed
enum At { AT_FLAGS, AT_SET, AT_PADS, AT_STAGE, AT_BITS, AT_NAME, AT_NAMEPRE, AT_NORM, AT_SOURCE, AT_OPEN, AT_WIRES,
          AT_G1, AT_H1, AT_ZWORDS, AT_Y, AT_SETVAL, AT_M, AT_ZETA, AT_G3, AT_C, AT_SHORT,
          // masks, digests and challenges
          AT_MASKS, AT_CARRIES, AT_DIGITS, AT_COLUMN0, AT_FREE, AT_IDLE, AT_DIGEST, AT_CHALLENGE, AT_TABLES,
          AT_DECIDE, AT_MESSAGE, AT_H3,
          // inside the circuit: u_0, the further digests, and the verifier of child HOOKED
          IN_U0, IN_XD, IN_ZWORDS, IN_ZETA, IN_CWORD, IN_FOLDU, IN_FOLDV, IN_CLAIMS,
          // in the prover of the final proof
          SEAL_CELLS, SEAL_NORM, SEAL_PROJECTION, SEAL_SUMS, SEAL_TABLE };
static void (*hook)(At, void*, void*);
static int HOOKED;
struct Masked {
  const F* e;
  int stride;
};
static F LAST_GX, LAST_GAP;  // gx and the error in FIN2, in the verifier that ran last
#define HOOK_AT(w, a, b) (hook ? hook(w, a, b) : (void)0)
#define HOOK_IN(w, a, b) (I == HOOKED ? HOOK_AT(w, a, b) : (void)0)
static F hook_value(At w, F x, int i) { return HOOK_AT(w, &x, &i), x; }
#define HOOK_VALUE(w, x, i) hook_value(w, x, i)
#define HOOK_KEEP(to, x) [&](W y) { return to = y.v(), y; }(x)
#else
#define HOOK_AT(w, a, b) ((void)0)
#define HOOK_IN(w, a, b) ((void)0)
#define HOOK_VALUE(w, x, i) (x)
#define HOOK_KEEP(to, x) (x)
#endif
#ifdef STOCK
enum { O_Z, O_VAR, O_ADD, O_SUB, O_DBL, O_M5, O_CM, O_CMA, O_CA, O_EXT, O_LV, O_MX };
const int SBN = 1 << 15, SB = (1 << 18) - SBN, XG = 3 * 2560, XP = XG + 65 * 16, XI = XP + 384, XO = XI + 1024,
          XK = XO + 64,
          NXE = XK + 1920;  // step nodes overlay [SB,SB+SBN); slots: rows, groups, permutation inputs, ties, outputs
#else
enum { O_Z, O_VAR, O_ADD, O_SUB, O_DBL, O_M5, O_CM, O_CMA, O_CA, O_EXT, O_LV, O_MX };
const int SBN = 1 << 15, SB = (1 << 18) - SBN, XG = 3 * 2560, XP = XG + 65 * 16, XI = XP + 384, XO = XI + 1024,
          NXE = XO + 64;  // step nodes overlay [SB,SB+SBN); slots: rows, groups, permutation inputs, ties, outputs
#endif
struct Nd {
  int op, a, b, c;
};
struct Stp {
  std::vector<Nd> nd;
  std::vector<F> cs;
  std::vector<std::pair<int, int>> o;
  int nw, nr, ng, np, nb;
};
struct Bld {
  int pin = 0, po[256], lo1[2], log[2], ov, st = -1, sw, sr, sg, sp, one;
  F* xe = al<F>(NXE);
  std::vector<std::pair<int, int>>* so;
  bool rec = true;
  int NN, NS, N1, NG, nn, ns[2], n1[2], ng[2], nw[2], r14[2], hf, inj, up[7], nq, tag, act[256], NS0, N10,
      nfail[3][C_N + 1];
  std::vector<Nd> nd;
  std::vector<F> cs;
  std::vector<int> nt; /* first nodes of the 576-node transform blocks; only their 64 outputs are read elsewhere */
  F* v = al<F>(1 << 18);
  int m[7][NX];
  F *tD = al<F>(NX), *tC = al<F>(NX), *E = al<F>(NR * SE);
  u64* Q = al<u64>(NR);  // element table [row][slot], coin bits
  void start() {
    nn = 1;
    hf = inj = 0;
    ns[0] = ns[1] = 0;
    n1[0] = PR;
    n1[1] = HF + PR;
    ng[0] = ng[1] = 0;
    nw[0] = 2176;
    nw[1] = 0;
    ov = 0;
    r14[0] = 32 * 84;
    r14[1] = 2047;
    nq = QS * 64;
    v[0] = F0;
    memset(nfail, 0, sizeof nfail);
    memset(Q, 0, NR * 8);
    if (rec) {
      nd.assign(1, Nd{O_Z, 0, 0, 0});
      cs.clear();
      nt.clear();
      memset(m, 0, sizeof m);
      memset(act, 0, sizeof act);
    }
  }
  inline int put(int op, int a, int b, int c, const F& x) {
    if (rec) nd.push_back(Nd{op, a, b, c});
    v[nn] = x;
    return nn++;
  }
  inline int cst(const F& c) {
    if (rec) cs.push_back(c);
    return cs.size() - 1;
  }
  // forward pass on any assignment of the variables; backward pass = transpose
  template <class G>
  void fwd(F* o, G var) {
    const Nd* d = nd.data();
    const F* c = cs.data();
    o[0] = F0;
    size_t q = 0;
    int nx = nt.size() ? nt[0] : -1;
    for (int i = 1; i < NN; i++) {
      if (i == nx) {
        F a[64];
        for (int j = 0; j < 32; j++) {
          a[j + 32] = o[d[i + 3 * j].a];
          a[j] = o[d[i + 3 * j + 1].a];
        }
        ntt64(a);
        for (int j = 0; j < 32; j++) {
          o[i + 481 + 3 * j] = a[2 * j + 1];
          o[i + 482 + 3 * j] = a[2 * j];
        }
        i += 575;
        nx = ++q < nt.size() ? nt[q] : -1;
        continue;
      }
      const Nd& n = d[i];
      switch (n.op) {
        case O_VAR: o[i] = var(n.a, n.b); break;
        case O_ADD: o[i] = o[n.a] + o[n.b]; break;
        case O_SUB: o[i] = o[n.a] - o[n.b]; break;
        case O_DBL: o[i] = o[n.a] + o[n.a] + o[n.b]; break;
        case O_M5: {
          F t = o[n.a] + o[n.a];
          o[i] = t + t + o[n.a] + o[n.b];
          break;
        }
        case O_CM: o[i] = o[n.a] * c[n.c]; break;
        case O_CMA: o[i] = o[n.a] * c[n.c] + o[n.b]; break;
        case O_CA: o[i] = o[1] * c[n.c] + o[n.a]; break;
        case O_EXT: o[i] = xe[n.a]; break;
      }
    }
  }
  void bwd(F* g, F* lE, F* lQ, F* lL) {
    const Nd* d = nd.data();
    const F* c = cs.data();
    Acc one;
    int q = nt.size() - 1, nx = q >= 0 ? nt[q] + 575 : -1;
    g[0] = F0;
    for (int i = NN - 1; i > 0; i--) {
      if (i == nx) {
        i -= 575;
        F a[64];
        for (int j = 0; j < 32; j++) {
          a[2 * j + 1] = g[i + 481 + 3 * j];
          a[2 * j] = g[i + 482 + 3 * j];
        }
        memset(g + i + 480, 0, 32 * 96);
        ntt64T(a);
        for (int j = 0; j < 32; j++) {
          g[d[i + 3 * j].a] += a[j + 32];
          g[d[i + 3 * j + 1].a] += a[j];
        }
        nx = --q >= 0 ? nt[q] + 575 : -1;
        continue;
      }
      const Nd& n = d[i];
      F x = g[i];
      g[i] = F0;
      switch (n.op) {
#ifdef NOCAP
        case O_VAR:
          if (i == 1) x += one.red();
          if (n.b < 16 || n.c) lE[n.a * SE + n.b] = x;
          else if (n.b < SE) lE[n.a * SE + n.b] += x;
          else if (n.b < S) lQ[(n.a - 768) * 64 + n.b - SE] = x;
          else lL[2 * n.a + n.b - S] = x;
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
#else
        case O_VAR:
          if (i == 1) x += one.red();
          if (n.b < 16 || n.c) lE[n.a * SE + n.b] = x;
          else if (n.b < SE) lE[n.a * SE + n.b] += x;
          else if (n.b < S) lQ[(n.a - QS) * 64 + n.b - SE] = x;
          else lL[2 * n.a + n.b - S] = x;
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
#endif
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
          one.mac(x, c[n.c]);
          g[n.a] += x;
          break;
        case O_EXT: xe[n.a] = x; break;
      }
    }
  }
};
extern Bld B;
struct W {
  int i;
  const F& v() const { return B.v[i]; }
};
static const W W0 = {0};
static W W1 = {1};
static inline W operator+(W a, W b) {
  return a.i == 0 ? b : b.i == 0 ? a : W{B.put(O_ADD, a.i, b.i, 0, a.v() + b.v())};
}
static inline W operator-(W a, W b) { return b.i == 0 ? a : W{B.put(O_SUB, a.i, b.i, 0, a.v() - b.v())}; }
static inline W dbl(W a, W b) { return W{B.put(O_DBL, a.i, b.i, 0, a.v() + a.v() + b.v())}; }
static inline W m5(W a, W b) {
  F t = a.v() + a.v();
  return W{B.put(O_M5, a.i, b.i, 0, t + t + a.v() + b.v())};
}
static inline W cm(W a, const F& c) { return W{B.put(O_CM, a.i, 0, B.cst(c), a.v() * c)}; }
static inline W cma(W a, const F& c, W b) { return W{B.put(O_CMA, a.i, b.i, B.cst(c), a.v() * c + b.v())}; }
static inline void xset(int s, W a) {
  if (!a.i) return;
  if (B.rec) B.so->push_back({s, a.i});
  B.xe[s] = a.v();
}
static inline W ca(W a, const F& c) {
  if (B.st >= 0) return cma(W{B.one}, c, a);
  if (W1.i > 1) return cma(W1, c, a);
  return W{B.put(O_CA, a.i, 0, B.cst(c), a.v() + c)};
}
static inline W evar(int col, int e, const F& x) {
  int r = e >> 1, s = 2 * col + (e & 1);
  B.E[r * SE + s] = x;
  return W{B.put(O_VAR, r, s, 0, x)};
}  // each cell group is declared once
static inline W nvar(const F& x) {
  if (B.st >= 0) {
    int r = B.sw++ & 2047;
    B.E[r * SE + 15] = x;
    return W{B.put(O_VAR, r, 0, 0, x)};
  }
  int h = B.hf;
  if (!h && B.nw[0] < 4094 && (B.tag || (B.r14[0] >= 32 * 84 + NOV && !B.pin))) return evar(6, B.nw[0]++, x);
  if (!h || B.r14[1] < 0) {
    const int nv = 32 * (NPS - NP1);
    int cc = h ? 3 + B.ov / nv : 0, e = h ? 32 * NP1 + B.ov++ % nv : B.r14[0]++;
    if (e >= 4094 || cc > 5 || B.tag != h || B.ns[0] > 84) {
      puts("W full");
      exit(1);
    }
    W w = evar(8 + cc, e, x);
    if (B.rec) B.nd.back().c = 1;
    return w;
  }
  int& r = B.r14[h];
  while (__builtin_popcount(2047 ^ r) < 2) r += 1 - 2 * h;
  int q = r;
  r += 1 - 2 * h;
  return evar(7, 2 * q, x);
}
static inline W bvar(int row, int u, int b) {
  B.Q[row] |= (u64)b << u;
  return W{B.put(O_VAR, row, SE + u, 0, b ? F1 : F0)};
}
static inline W nbit(int b) {
  int q = B.nq++;
  if (q >= QR * 64) {
    puts("Q full");
    exit(1);
  }
  return bvar(q >> 6, q & 63, b);
}
static inline void row1(W a, W b, W c) {
  if (B.st >= 0) {
    int r = 3 * (B.sr++ % 2560);
    xset(r, a);
    xset(r + 1, b);
    xset(r + 2, c);
    return;
  }
  int x = B.n1[B.hf]++;
  if (x >= HF + HF * B.hf) {
    puts("rows full");
    exit(1);
  }
  if (B.rec) {
    B.m[1][x] = a.i;
    B.m[2][x] = b.i;
    B.m[3][x] = c.i;
  }
}
static inline W operator*(W a, W b) {
  W c = nvar(a.v() * b.v());
  row1(a, b, c);
  return c;
}
static inline void must(int ck, W a, W b, W c) {
  if (!on(ck)) return;
  if (a.v() * b.v() != c.v()) B.nfail[B.tag][ck]++;
  row1(a, b, c);
}  // a*b=c
static inline void musteq(int ck, W a, W b) {
  if (on(ck)) must(ck, W0, W0, a - b);
}
static inline F ipv(const W* a, const W* b, int n) {
  Acc t;
  for (int i = 0; i < n; i++) t.mac(a[i].v(), b[i].v());
  return t.red();
}
static inline void rowg(const W* a, const W* b, int n, W c) {
  if (B.st >= 0) {
    int s = XG + 65 * (B.sg++ & 15);
    for (int i = 0; i < n; i++) {
      xset(s + i, a[i]);
      xset(s + 32 + i, b[i]);
    }
    xset(s + 64, c);
    return;
  }
  int g = B.ng[B.hf]++, x = 32 * (g + 512 * B.hf);
  if (g >= 512 || n > 32) {
    puts("groups full");
    exit(1);
  }
  if (B.rec) {
    for (int i = 0; i < n; i++) {
      B.m[4][x + i] = a[i].i;
      B.m[5][x + i] = b[i].i;
    }
    B.m[6][x] = c.i;
  }
}
static inline W ip(const W* a, const W* b, int n) {
  W s = W0;
  for (int o = 0; o < n; o += 32) {
    int l = n - o < 32 ? n - o : 32;
    W c = nvar(ipv(a + o, b + o, l));
    rowg(a + o, b + o, l, c);
    s = s + c;
  }
  return s;
}
static inline W lohi(int row, int h, u64 x) {
  B.Q[row] |= x << (62 * h);
  return W{B.put(O_VAR, row, S + h, 0, fu(x))};
}  // readings sum 2^u of lanes 0..61 and 62..63
static inline F sbox(const F& a) { return sqr(sqr(a)) * a; }
static inline F dbl(const F& a, const F& b) { return a + a + b; }
static inline F cma(const F& a, const F& c, const F& b) { return a * c + b; }
static inline F ca(const F& a, const F& c) { return a + c; }
static inline F cm(const F& a, const F& c) { return a * c; }
extern F RC[320], MX[25], PV[224], PU[224], PH[16], RCZ[96], IV, IS[2][5];
template <class T>
void mds(T* s) {
  T o[5];
  for (int i = 0; i < 5; i++) {
    o[i] = cm(s[0], MX[5 * i]);
    for (int j = 1; j < 5; j++) o[i] = cma(s[j], MX[5 * i + j], o[i]);
  }
  memcpy(s, o, sizeof o);
}
static inline void mds(F* s) {
  F o[5];
  for (int i = 0; i < 5; i++) {
    Acc a;
    for (int j = 0; j < 5; j++) a.mac(s[j], MX[5 * i + j]);
    o[i] = a.red();
  }
  memcpy(s, o, 160);
}
// s: first S-box inputs -> last S-box outputs. ptraceD = the plain rounds; ptrace = same map, partial rounds in a
// moving basis, constants RCZ[k] = input k when all outputs are 0
template <class G>
void ptraceD(F* s, bool rc, G sb) {
  for (int r = 0, k = 0; r < 64; r++) {
    if (r && rc)
      for (int i = 0; i < 5; i++) s[i] += RC[5 * r + i];
    for (int i = 0; i < (r < 4 || r > 59 ? 5 : 1); i++, k++) s[i] = sb(k, s[i]);
    if (r < 63) mds(s);
  }
}
template <class G>
void ptrace(F* s, bool rc, G sb) {
  int k = 0;
  for (int r = 0; r < 4; r++) {
    for (int i = 0; i < 5; i++, k++) s[i] = sb(k, rc ? s[i] + RCZ[k] : s[i]);
    mds(s);
  }
  for (int r = 0; r < 56; r++, k++) {
    Acc a;
    for (int i = 0; i < 4; i++) a.mac(s[i + 1], PV[4 * r + i]);
    F y = sb(k, rc ? s[0] + RCZ[k] : s[0]);
    a.mac(y, MX[0]);
    s[0] = a.red();
    for (int i = 0; i < 4; i++) s[i + 1] += y * PU[4 * r + i];
  }
  {
    F o[4];
    for (int i = 0; i < 4; i++) {
      Acc a;
      for (int j = 0; j < 4; j++) a.mac(s[j + 1], PH[4 * i + j]);
      o[i] = a.red();
    }
    memcpy(s + 1, o, 128);
  }
  for (int r = 0; r < 4; r++) {
    for (int i = 0; i < 5; i++, k++) s[i] = sb(k, rc ? s[i] + RCZ[k] : s[i]);
    if (r < 3) mds(s);
  }
}
void p5init(const F*, const F*);
void ptrace5(F*, F*, const F*);
#ifndef PVEC
#ifdef __AVX512IFMA__
#define PVEC 1
#else
#define PVEC 0
#endif
#endif
static struct Mm {
  F* a = al<F>(1025 * 208);
  short h[4096], h0[4096];
  int n = 0, n0 = 0;
  bool on = 0, nat = 0;
  void keep() {
    n0 = n;
    memcpy(h0, h, 8192);
  }
  void reset() {
    n = n0;
    memcpy(h, h0, 8192);
  }
  void clear() {
    n = 0;
    memset(h, 0, 8192);
    keep();
  }
  const F* get(const F* t, bool st) {
    int k = t[0].l[0] & 4095;
    if (on)
      for (; h[k]; k = (k + 1) & 4095)
        if (!memcmp(a + 208 * h[k], t, 160)) return a + 208 * h[k];
    F* x = a;
    if (on && st && n < 1024) x += 208 * (h[k] = ++n);
    memcpy(x, t, 160);
    if (PVEC) ptrace5(x, x + 104, RCZ);
    else {
      F s[5];
      memcpy(s, t, 160);
      ptrace(s, 1, [&](int k, const F& u) {
        x[k] = u;
        return x[104 + k] = sbox(u);
      });
    }
    return x;
  }
} MM;
static void perm(F* s) {
  for (int i = 0; i < 5; i++) s[i] += RC[i];
  memcpy(s, MM.get(s, MM.nat) + 195, 160);
  mds(s);
}
// in circuit: inner wiring is one fixed 96x96 matrix (Kronecker block); the lower half skips the nine blocks that hold
// mask cells
static void sperm(W* s);
static void perm(W* s) {
  if (B.st >= 0) return sperm(s);
  int hf = B.hf, &n = B.ns[hf];
  while (!hf && (__builtin_popcount(127 ^ n) < 2 || n == 124)) n++;
  int h = n++, x = prow(hf, h, 0);
  if (h > 127) {
    puts("sbox full");
    exit(1);
  }
  B.act[128 * hf + h] = 1;
  B.po[128 * hf + h] = W1.i;
  F t[5];
  for (int i = 0; i < 5; i++) {
    W y = ca(s[i], RC[i]);
    if (x == HF && !i) y = y + W{B.inj};
    if (B.rec) B.m[0][x + i] = y.i;
    t[i] = y.v();
  }
  static F zt[2][208];
  bool z = W1.v() != F1, y = z && (W1.v() != F0 || memcmp(t, zt, 160));
  if (y) ptrace(t, 0, [&](int k, const F& u) { return zt[1][104 + k] = sbox(zt[1][k] = u + RCZ[k] * W1.v()); });
  const F *a = z ? zt[y] : MM.get(t, 1), *b = a + 104;
  memcpy(t, b + 91, 160);
  int e = 16 * h * SE + 16 + 6 * hf;
  for (int q = 0; q < 3; q++) {
    memcpy(B.tD + x + 4096 * q, a + 32 * q, 1024);
    memcpy(B.tC + x + 4096 * q, b + 32 * q, 1024);
    for (int k = 0; k < 16; k++) memcpy(B.E + e + k * SE + 2 * q, b + 32 * q + 2 * k, 64);
  }
  for (int i = 0; i < 5; i++) s[i] = evar(10 + 3 * hf, 32 * h + 27 + i, t[i]);
  mds(s);
}
static inline F tagF(const void* t) {
  F a = {};
  memcpy(a.l, t, 16);
  return a * R2;
}  // 16 bytes as a little-endian integer
static void trinit(const unsigned char* t, F* s) {
  s[0] = fu(48);
  for (int i = 0; i < 3; i++) s[i + 1] = tagF(t + 16 * i);
  s[4] = F0;
  perm(s);
}  // transcript start on a 48-byte tag = one constant permutation
#ifndef PKS
#define PKS 81  // |difference of two digest coefficients| < 2^80, 3*81 < 254
#endif
template <class T>
void pk3(const T* t, T* x) {
  static const F c = fpow(fu(2), PKS);
  for (int j = 0; j < 11; j++) {
    T a = t[3 * j] - t[3 * j + 32], b = t[3 * j + 1] - t[3 * j + 33];
    if (j < 10) {
      T d = t[3 * j + 2] - t[3 * j + 34];
      b = cma(d, c, b);
    }
    x[j] = cma(b, c, a);
  }
}  // a digest message = these 11 words and a 12th (nonce or 0)
// two modes: tagged digest (capacity = tag) and transcript (zero state, length and tag absorbed). A digest message is
// 12 words, the last 0 or the nonce; every other ab() is followed by sq() or has 4|n, so it equals the streaming absorb
template <class T>
struct Sp {
  T s[5];
  int o = 0;
  Sp(T z, const F& tag) {
    for (int i = 0; i < 4; i++) s[i] = z;
    s[4] = ca(z, tag);
  }
  Sp(T ma) {
    for (int i = 0; i < 5; i++) s[i] = ca(cm(ma, IS[1][i] - IS[0][i]), IS[0][i]);
  }
  void ab(const T* x, int n) {
    for (int b = 0; b < n; b += 4) {
      for (int i = 0; i < 4 && b + i < n; i++) s[i] = s[i] + x[b + i];
      perm(s);
    }
    o = 0;
  }
  void abT(const T* t, const T* ex = 0) {
    T x[12];
    pk3(t, x);
    if (ex) x[11] = *ex;
    ab(x, ex ? 12 : 11);
  }
  T sq() {
    if (o == 4) {
      perm(s);
      o = 0;
    }
    return s[o++];
  }
};
template <class T>
void nttT(T* a) {
  int k = 1;
  for (int l = 32; l >= 1; l /= 2)
    for (int s = 0; s < 64; s += 2 * l) {
      const F& z = TW[k++];
      for (int j = s; j < s + l; j++) {
        T t = cm(a[j + l], z);
        a[j + l] = a[j] - t;
        a[j] = a[j] + t;
      }
    }
}
static inline void nttT(W* a) {
  int i = B.nn;
  if (B.rec) {
    B.nt.push_back(i);
    nttT<W>(a);
    if (B.nn != i + 576) abort();
    return;
  }
  F x[64];
  for (int j = 0; j < 64; j++) x[j] = a[j].v();
  ntt64(x);
  for (int j = 0; j < 64; j++) {
    a[j].i = i + 482 + 3 * (j >> 1) - (j & 1);
    B.v[a[j].i] = x[j];
  }
  B.nn += 576;
}
static inline void nmw(u64* d, const F* u) {
  memcpy(d, u, 16384);
  for (int i = 0; i < 512; i++)
    if (u[i].l[3] >> 62) {
      u64* x = d + 4 * i;
      unsigned char c = _subborrow_u64(0, x[0], P0, x);
      c = _subborrow_u64(c, x[1], P1, x + 1);
      c = _subborrow_u64(c, x[2], 0, x + 2);
      x[3] = x[3] - P3 - c + (1ULL << 63);
    }
}
// object handed from a node to its parent
struct Obj {
  F G1[8192], Uy[256], G3[4096], m1[LX][6], sc[32], m2[LN][3], nonce;
  int16_t z[NC];
  F* hd() const { return (F*)G1 + HO; }
  F set[8192], pad[24];
  int deg, np, pi[NPC], pz[NPC];
  F UG[768], T[256];
  F UX[6 * 256], Tx[256];
  int16_t* gm;
  int8_t cb[64 * K];
  int hu;
  F fy;
  u64 pk;
  bool hc;
};  // cb: the c hint of a packed release, compared with the real c // last line: recomputed by every receiver
// set relation: 35 round-1 messages fixed by the step. X0=low column, X1=wX.low+(1-wX+vX.T^4096).high (narrow 0,0; wide
// 1,1; low only 1,0; vO=wO)
enum {
  A_O0,
  A_R0O0,
  A_O1,
  A_L0O1,
  A_R0R0,
  A_L0R1,
  A_L1R1,
  A_R1O1,
  B_O1,
  B_R1O1,
  B_O0O1,
  B_L0,
  C_O0,
  S_L0,
  S_R0,
  S_L1,
  S_R1,
  P_0,
  P_1 = P_0 + 4,
  W_L = P_1 + 7,
  V_L,
  W_R,
  V_R,
  W_O,
  A_L0O0,
  F_L,
  NK,
  X_O = 640,
  U_0 = A_R1O1,
  U_1 = A_L0O0,
  Q_K1 = A_L0O1,
  Q_N,
  Q_M0,
  Q_M1
};  // N=1: k(A_O0).O0=u0^2-P0.v0^2, K1.O1=u1^2-5P0.v1^2; M_J=1 (with F_L): S_J high = LOW column of child J
static inline int kpos(int k) {
  const int t[7] = {M_FA, M_FB, M_D1, M_D2, M_FQ, 46, 47};
  return k < 14 ? 50 + k : k < 28 ? 100 + k : t[k - 28];
}
static inline int kx(int k) {
  int i = kpos(k);
  return X_S + (i & 63) + 1024 * (i >> 6);
}
const int OPT[12] = {0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2}, OPC[12] = {0, 1, 2, 3, 4, 5, 0, 1, 4, 5, 2, 3},
          OPM[3] = {M_A, M_M, M_B};  // opening i = column OPC[i] (S1lo,S1hi,S2lo,..) at point OPM[OPT[i]]
template <class T>
void apprel(const T* ms, const T* sc, T one, T eta, T q12, T tau, T* a, T* b) {
  auto k = [&](int i) { return ms[kpos(i)]; };
  auto hi = [&](int i, int w, int v) {
    T z = k(v) * q12;
    z = (one - k(w) + z) * sc[25 + i];
    return k(w) * sc[21 + i] + z;
  };
  auto se = [&](int s, T x) { return one + k(s) * (x - one); };
  auto ph = [&](int p, int n) {
    T s = k(p + n - 1);
    for (int i = n - 2; i >= 0; i--) s = s * eta + k(p + i);
    return s;
  };
  T L0 = sc[21], R0 = sc[22], O0_ = sc[23], L1 = hi(0, W_L, V_L), R1 = hi(1, W_R, V_R), O1 = hi(2, W_O, W_O),
    t1 = tau * O1;
  b[0] = O0_;
  b[1] = R0 * O0_;
  b[2] = O1;
  T z = one - one, t2 = tau * tau, u1 = sc[30] * sc[30], v1 = sc[31] * sc[31];
  u1 = u1 * t2;
  v1 = v1 * t2;
  b[3] = tau * t1;
  b[4] = sc[28] * sc[28];
  b[4] = z - u1 - b[4];
  b[5] = b[6] = b[7] = z;
  v1 = cma(v1, fu(5), sc[29] * sc[29]);
  v1 = k(Q_N) * (v1 - one);
  b[8] = t1;
  b[9] = R1 * t1;
  b[10] = O0_ * t1;
  b[11] = tau * L0;
  for (int i = 0; i < 12; i++) a[i] = k(i);
  a[12] = ph(P_0, 4);
  T x = se(S_L0, L0);
  b[12] = x * se(S_R0, R0);
  b[12] = b[12] + v1;
  x = ph(P_1, 7);
  a[13] = x * tau;
  x = se(S_L1, L1);
  b[13] = x * se(S_R1, R1);
  a[14] = k(A_L0O0);
  b[14] = z;
}  // F_L=1: the low columns of S1,S2 are unlinked witnesses
struct App {
  const F *os, *s2, *lo; /* output columns, free S2, free low columns of S1|S2 (8192 words each, or null) */
  i64 ul, sw;
  u64 cnt;
  int ty, d1, d2;
};
const int NZ = 35, YB = 36;
static inline int zrow(int I, int j) { return j < 128 ? 512 + 128 * I + j : 768 + 8 * I + j - 128; }
// y = sum zeta_{t2}(T^9) zeta_{t1}(T^4) u_{t1,t2}(T), u = 256 consecutive cells; bit t1 (<32) and 32+t2 of ze[j]
static inline u64 fbits(const F& h, int o, int n) {
  u128 x = h.l[o >> 6];
  if (o < 192) x |= (u128)h.l[(o >> 6) + 1] << 64;
  return (u64)(x >> (o & 63)) & ((1ULL << n) - 1);
}
static inline void zbits(const F* h, u64* ze) {
  for (int q = 0; q < DD; q++) {
    int e = q >> 2, b = q & 3;
    ze[q] = fbits(h[e], 62 * b, 62) | (b < 3 ? fbits(h[e], 248 + 2 * b, 2) : fbits(h[34], 2 * e, 2)) << 62;
  }
}
extern u64 MT;  // floor(p/5^96)
static inline bool cdig(const F& h, int8_t* d, u64& t) {
  u64 x[4];
  memcpy(x, h.l, 32);
  const u64 q = 59604644775390625ULL;
  for (int g = 0; g < 4; g++) {
    u64 r = 0;
    for (int i = 3; i >= 0; i--) {
      u128 c = (u128)r << 64 | x[i];
      x[i] = c / q;
      r = c % q;
    }
    for (int i = 0; i < 24; i++) {
      d[24 * g + i] = r % 5;
      r /= 5;
    }
  }
  t = x[0];
  return t < MT;
}
#ifndef NOCAP
static inline bool cfil(const int8_t* c) {
  if (on(C_LC))
    for (int j = 0; j < K; j++) {
      int s = 0;
      for (int u = 0; u < 64; u++) s += c[64 * j + u] * c[64 * j + u];
      if (s > CCAP) return 0;
    }
  return 1;
}
#endif
static inline void zeval(const u64* ze, const F& eta, F* Z) {
  F x = sqr(sqr(eta)), y = sqr(x) * eta, p[2] = {F1, F1};
  for (int t = 0; t < 64; t++) Z[t] = F0;
  for (int j = 0; j < DD; j++) {
    for (u64 b = ze[j]; b; b &= b - 1) {
      int t = __builtin_ctzll(b);
      Z[t] += p[t >> 5];
    }
    p[0] *= x;
    p[1] *= y;
  }
}
