// layout.h: shape, constants, circuit, layer DAG (shared by prover and verifier program)
#pragma once
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <math.h>
#include <bitset>
#include <set>
#include <functional>
using std::vector;
typedef unsigned __int128 K;
typedef uint32_t u32;
typedef uint16_t u16;
// Field helpers: multiplication and inverse in K = GF(2^128), and em16, the entry a of the table WF as an element of K.
static K km(K a, K b) { return fu(fm(uf(a), uf(b))); }
static K ki(K a) { return fu(finv(uf(a))); }
static K em16(u32 a) { return fu(WF[a]); }
// Word and position constants of a call. NPS: positions of the list AB+C (192 x 64). NCW: carry words (163).
// IO0: first word after the carries. JT: counter; JLF: flags F; JM: message (8 words); JK: key K0..3.
// JOUT: the four output words. JX, JY, JC, JCO, JAND: the five extra words X, Y, c, c', a.
// CW0: first carry word as a DAG node (see dag0).
enum {
  NWD = 268,
  CW0 = 100,
  NPS = 12288,
  NCW = 163,
  IO0 = 44,
  JT = 44,
  JLF = 45,
  JM = 46,
  JK = 54,
  JCUR = 58,
  JOUT = 62,
  JX = 66,
  JY = 67,
  JC = 68,
  JCO = 69,
  JAND = 70,
  GLC = 191
};
// MU = 2^mb is kappa, the number of components of a row.
static int mb, MU;
#ifdef HOOKS
#define tenv getenv
#else
#define tenv(s) (char *)0
#endif
// Second table. OT: one-table mode (no second table, J2 = 0). J2 = J'; M2 = 2^m2 = kappa'.
// q2, tx2, d2, a2, g2_: its queries, tops, tree depth, agreement and position grinding. G2 = kappa'J' (+OT).
// k2 = 4 G2 = k'. pE, pL: sample counts of parts E (answers y) and L (the polynomial z).
// rE, rL: rows of parts E and L. NX: number of statement forms (4).
static int OT, NX, J2, m2, q2, tx2, d2, pE, pL, a2, g2_, M2, G2, k2, rE, rL, gE, gT, H2, tid, mg;
static K LA2[520];
static u64 GI2[64];
static vector<u16> CV2[2][260]; // level 2: rows E (y), L (z); gE, gT = K-rows
// First-table shape: J_ = J; Cn = 2 kappa J slots per row, CB_ = ceil(log2 Cn); NH = 8J.
// RD (and NS): rows of the table; SEL is set if a layout would need selector rows (refused).
// UP_, mt, tb_: digest cap, number of tops and its log; U2, mt2, tb2 the same for the second table.
static int UP_, mt, tb_, U2, mt2, tb2, ys_, ys2, S7, VC, WG_, SEL, gp, tx, MW, NS, J_, Cn, CB_, RD, nh, NH;
// Field constants built in consts() and shp(): BS basis images, DU trace-dual basis of the symbol bits,
// LA0 the form lambda on the basis X_e, LQ the form [B] in components.
static K BS[32], KA[5], DU[128], MA_[4], LA0[520], LQ[4][4];
static u64 GI_[64];
// WH_: high part of the table for om, which maps a 28-bit value into K through WF and WH_.
static F WH_[4096];
AI F om(u32 a) { return WF[a & 65535] ^ WH_[a >> 16]; }
static K omk(u32 a) { return fu(om(a)); }
static int tq, dd, rho, AS, gq, XB_ = 4; // queries, tree depth, samples, agreement, last grind, extra ground bits
static int NB, NI, Z0, kd, K1, K2, mm, npts,
    nwd; // blocks, instance bits, first block, dimension; K1, K2: code lengths; mm: lg domain; npts: points
struct Ent {
  u32 blk, wd;
  u64 f[3];
  int sh, z;
};
static int NB0, nw0, LAG = 4;
// Rf: a word of call I (vw) read from the slot at column col, row row of the table.
struct Rf {
  u32 I, vw, col, row;
};
static vector<Rf> RF;
static vector<std::array<u64, 3>> CN;
static vector<u32> CS;
static vector<u8> LR;
static vector<u16> CV[2][260]; // expansions from slots(): CV[u][d] lists the products i that contain X_d
struct Row {
  int kind, slot, I, lo, rep;
  vector<Ent> e;
};
static vector<u32> CG, PD;
static vector<std::array<u64, 6>> BT, RB;
static vector<u8> UN; // CG: cells without a symbol; UN: unnamed outputs
// kind 0 a,1 b,2 c; slot = position in glue chunk
static vector<Row> RW, FR;
static int kb, tb, cidn;
static u64 cid[4];
static K TH[64];
// Maps a 64-bit word, as an element of L, into K as the sum of its bits times powers TH of th.
static K ek(u64 w) {
  K r = 0;
  for (int i = 0; i < 64; i++)
    if (w >> i & 1) r ^= TH[i];
  return r;
}
enum { ML = 16, TL = 20, SL = 20 }; // a call has 20 words and a tag
#include "certified.h"
#include "oracle.h"
static u64 NET_[5];
// Builds the tag of a call from kind k, field b and index i; NET_[3] (checked to be 0) fills the top bits.
static u64 TAG(u64 k, u64 b, u32 i = 0) { return i | k << 32 | b << 40 | NET_[3] << 52; }
static int ntop() { return (NI + 9) / 8 + 1; }
static int nblk(int lanes) { return lanes ? (lanes + ML - 1) / ML : 1; }
// ntop: calls of the top level; nblk: calls needed to hash a column of the given number of lanes.
static int ckd(int j, int mw) { return mw <= 16 * j + 12 ? 13 : 2; } // kind of call j of a column of mw lanes
// One compression: copies the 25-word state x to y and applies the permutation ob1.
static void kf(u64 *x, u64 *y) {
  memcpy(y, x, 200);
  ob1(y);
}
// Absorbs n words into the 4-word state st, 16 per call, each call tagged with the kind and its index j.
// Used for the format digest cid.
static void chain(u64 *st, const u64 *w, long n, int kind) {
  u64 x[25] = {}, y[25];
  for (long o = 0, j = 0; o < n; o += ML, j++) {
    memcpy(x, st, 32);
    for (int i = 0; i < ML; i++) x[4 + i] = o + i < n ? w[o + i] : 0;
    x[TL] = TAG(kind, 0, j);
    kf(x, y);
    memcpy(st, y, 32);
  }
}
static int gb(int a) {
  int g = 0;
  while ((1 << g) < a) g++;
  return g + XB_;
} // ground bits for error a/|K|
static int npad() { return 2 * (NI + 19 + S7 + CB_) + 10; }
static int nrd() { return NI + 26 + S7 + CB_; } // elements sent and rounds of the front
// Fills constants: the table WH_, the basis images BS, the coefficients KA, and powers TH of th.
static void consts() { // th: root of X^64+X^4+X^3+X+1 in K (checked here)
  for (int i = 1; i < 4096; i++) WH_[i] = WH_[i & i - 1] ^ CB[16 + __builtin_ctz(i)];
  for (int i = 0; i < 32; i++) BS[i] = i < 16 ? fu(CB[i]) : km(fu(CB[i - 16]), fu(CB[16]));
  KA[0] = 1;
  KA[1] = 2;
  KA[2] = 6;
  KA[3] = 12;
  KA[4] = 18;
  K th = ((K)TH_HI << 64) | TH_LO;
  TH[0] = 1;
  for (int i = 1; i < 64; i++) TH[i] = km(TH[i - 1], th);
  if (km(TH[63], th) != (TH[4] ^ TH[3] ^ TH[1] ^ 1)) abort();
}
// Multiplication in L = GF(2^64) modulo x^64+x^4+x^3+x+1.
static u64 kmul(u64 a, u64 b) {
  F z = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
  u64 l = z[0], h = z[1];
  h ^= h >> 60 ^ h >> 61 ^ h >> 63;
  return l ^ h ^ h << 1 ^ h << 3 ^ h << 4;
}
// Inverse in L, as a^(2^64-2) by repeated squaring.
static u64 kinv(u64 a) {
  u64 r = 1;
  for (int i = 0; i < 63 && a > 1; i++) a = kmul(a, a), r = kmul(r, a);
  return r;
}
// frk: Frobenius a^(2^n) in K. trf: the trace from K down to F = GF(2^32).
static K frk(K a, int n) { return fu(fsn(uf(a), n & 127)); }
static K trf(K a) { return a ^ frk(a, 32) ^ frk(a, 64) ^ frk(a, 96); }
static K cellw(int i) { return km(KA[i / 32], BS[i % 32]); } // image of bit i of a K symbol
// XOR of the basis images BS selected by the 32 bits of a.
static K svk(u32 a) {
  K r = 0;
  for (int i = 0; i < 32; i++)
    if (a >> i & 1) r ^= BS[i];
  return r;
}
// Linear maps on K: CW sends bit i of a symbol to cellw(i), CWI is its inverse (built in shp).
static LM CW, CWI;
static const u8 VW[27] = {56, 57, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
                          64, 65, 66, 67, 68, 69, 70, 71, 58, 59, 60, 61, 62}; // IO word -> row of the virtual table
static int vwd(int w) { return w < IO0 ? w : VW[w - IO0]; }
// BLAKE3 message schedule: the word order of the message in each of the seven rounds.
static const u8 SC[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
// PI_: for each committed carry bit, its position p among the 10,752 carry positions (-1 if unused).
// ND_: for each carry word, a mask of the groups k that its carries belong to.
static int PI_[64 * NCW], ND_[NCW];
static void wperm() {
  int n = 0;
  memset(PI_, -1, sizeof PI_);
  for (int k = 0; k < 10; k++, n += 12 * (k == 9))
    for (int p = 0; p < 10752; p++) {
      int hr = p / 768, a = p / 128 % 6, g = p / 32 % 4;
      if (p % 32 && k == (a % 3 == 1 ? 7 - SC[hr / 2][8 * (hr & 1) + 2 * g + a / 3] / 2 : p < 128 ? 9 : 8))
        ND_[n / 64] |= 1 << k, PI_[n++] = p;
    }
  if (n != 10428 || PI_[64 * 161] != 1) abort();
} // committed order of the carries: of M7..M0, the rest, (words 161, 162) of a+b in half-round 0
// Builds over GF(2) the basis polynomials X_e from subspace polynomials s_b, the form LA0 = lambda on X_e,
// GI_ (inverse of the Gram matrix of lambda on X_0..X_{J-1}), and the expansions CV.
static void slots() {
  typedef std::bitset<528> P;
  int J = J_;
  auto mu = [](const P &a, const P &b) {
    P r;
    for (int i = a._Find_first(); i < 528; i = a._Find_next(i)) r ^= b << i;
    return r;
  };
  vector<P> X(8 * J + 8);
  P s[10];
  s[0][1] = 1;
  for (int b = 1; b < 10; b++) s[b] = mu(s[b - 1], s[b - 1]) ^ s[b - 1];
  X[0][0] = 1;
  for (int e = 1; e < 8 * J + 8; e++) X[e] = mu(s[__builtin_ctz(e)], X[e & e - 1]);
  P g[5] = {X[0], X[J], mu(X[J], X[J]) ^ X[J]};
  g[3] = mu(g[1], g[2]);
  g[4] = mu(g[2], g[2]) ^ g[2];
  auto la = [&](P p) {
    K r = 0;
    for (int a = 0; p.any(); a++) {
      P q;
      for (int d = 527; d >= J; d--)
        if (p[d]) p ^= g[1] << d - J, q[d - J] = 1;
      r ^= (K)p[J - 1] << a;
      p = q;
    }
    return r;
  };
  for (int e = 0; e < 8 * J + 8; e++) LA0[e] = la(X[e]);
  u64 G[64];
  for (int j = 0; j < J; j++) {
    G[j] = 0;
    GI_[j] = 1ull << j;
    for (int i = 0; i < J; i++) G[j] |= (u64)la(mu(X[i], X[j])) << i;
  }
  for (int b = 0; b < J; b++) {
    int p = b;
    while (!(G[p] >> b & 1)) p++;
    std::swap(G[p], G[b]);
    std::swap(GI_[p], GI_[b]);
    for (int i = 0; i < J; i++)
      if (i != b && G[i] >> b & 1) G[i] ^= G[b], GI_[i] ^= GI_[b];
  }
  for (int u = 0; u < 2; u++)
    for (int i = 0; i <= 4 * J - u; i++) {
      P p = X[i / 4 % J];
      if (u) {
        p.reset();
        for (int j = 0; j < J; j++)
          if (GI_[i / 4] >> j & 1) p ^= X[j];
      }
      p = mu(p, g[i < 4 * J ? i % 4 : 4]);
      for (int d = 4 * J; d >= 0; d--)
        if (p[d]) p ^= X[d], CV[u][d].push_back(i);
    }
} // CV[0]: X_j X_a(sg), CV[1]: X'_j X_a(sg) in the basis X_e
// Swaps the tree and query parameters of the first table with those of the second.
static void sw2() {
  std::swap(tq, q2);
  std::swap(dd, d2);
  std::swap(tx, tx2);
  std::swap(UP_, U2);
  std::swap(mt, mt2);
  std::swap(tb_, tb2);
  std::swap(ys_, ys2);
  std::swap(AS, a2);
  std::swap(gq, g2_);
}
// Parses a shape string, whose fields README.md explains. Only shapes listed in certified.h run, unless a test build
// has TOY set. tx = m + 32 D: n = m 2^d under m tops, uniform positions, D digests a tree on the wire
static void shp(const char *sh) {
  int z[5];
  if (sscanf(sh, "%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d", &J_, &tq, &tx, &dd,
             &rho, &AS, &gq, &cidn, &mb, &gp, z, z + 1, z + 2, z + 3, z + 4, &J2, &m2, &q2, &tx2, &d2, &pE, &pL, &a2,
             &g2_, &mg, &NX) != 26 ||
      NX != 4 || z[0] != 1 || z[1] | z[2] | z[3] || z[4] != 4 || gp < 7 || gp > 20 || mg & ~1 ||
      ((OT = !J2) ? m2 | q2 | tx2 | d2 | pE | pL | a2 | g2_ | mg || tx < 32
                  : J2 < 2 || J2 > 16 || m2 < 2 || m2 > 4 || pE > 96 || pL > 96 || q2 > 24 || d2 < 12 || d2 > 19 ||
                        g2_ > 24) ||
      J_ > 64 || mb < 5 - OT || mb > 7 || m2 + 2 > mb)
    abort();
  if (strlen(sh) > 127 || !(sh = strchr(sh, 58)) ||
      (sscanf(sh, ":%lu,%lu,%lu,%lu,%lu", NET_, NET_ + 1, NET_ + 2, NET_ + 3, NET_ + 4) != 5 || NET_[3]))
    abort();
  XB_ = gp - 3;
  ys_ = mb;
  // For each table: tx >= 32 means a digest cap UP_ = tx/32 with mt = tx%32 tops; otherwise tx trees, mt = tq.
  for (int i = 0; i < 2; i++, sw2()) {
    UP_ = tx >> 5;
    mt = UP_ ? tx & 31 : tq;
    tx *= !UP_;
    for (tb_ = 0; UP_ && 1 << tb_ < mt;) tb_++;
    if (tx >= tq + i * OT || UP_ && (mt < 1 || mt > 16 || UP_ > tq * dd + mt)) abort();
  }
  // First table: MU = kappa, Cn = 2 kappa J slots per row, kd = 4 kappa J, K1 = k = 4 kappa J + 1.
  MU = 1 << mb;
  Cn = 2 * MU * J_;
  while (1 << CB_ < Cn) CB_++;
  kd = 4 * MU * J_;
  K1 = kd + 1;
  NH = 8 * J_;
  // Bases for the second table (kept in LA2, GI2, CV2), then for the first.
  std::swap(J_, J2);
  if (!OT) slots();
  std::swap(J_, J2);
  memcpy(LA2, LA0, sizeof LA0);
  memcpy(GI2, GI_, 512);
  std::swap(CV, CV2);
  slots();
  // Second table dimensions and the rows rE, rL of its parts E and L; gE, gT count them in K-rows.
  M2 = 1 << m2;
  G2 = M2 * J2 + OT;
  k2 = 4 * G2;
  H2 = 8 * J2 - 1;
  rE = (rho + G2 - 1) / G2;
  rL = (K1 / 4 + mg * MU + G2 - 1) / G2;
  gE = (rE + 3) / 4;
  gT = gE + (rL + 3) / 4;
  // CW, CWI from cellw; t masks the absolute trace, DU inverts the trace pairing with the symbol bits;
  // MA_ and LQ express the form [B] by components.
  {
    F q[128], iv[128];
    for (int i = 0; i < 128; i++) q[i] = uf(cellw(i));
    lm_make(&CW, q);
    lm_inv(q, iv);
    lm_make(&CWI, iv);
    K t = 0;
    for (int i = 0; i < 128; i++) {
      K a = (K)1 << i, z = 0;
      for (int j = 0; j < 128; j++) z ^= a, a = km(a, a);
      t |= z << i;
    }
    for (int i = 0; i < 128; i++) {
      K z = 0;
      for (int j = 0; j < 128; j++) {
        K a = km((K)1 << i, cellw(j)) & t;
        z |= (K)__builtin_parityll((u64)a ^ (u64)(a >> 64)) << j;
      }
      q[i] = uf(z);
    }
    if (!lm_inv(q, (F *)DU)) abort();
    F z = lm_ap(&CWI, uf(KA[4]));
    for (int a = 0; a < 4; a++) {
      MA_[a] = svk(((u32 *)&z)[a]);
      K d = km(DU[32 * a], ki(trf(DU[0])));
      for (int t = 0; t < 4; t++) LQ[t][a] = frk(d, 32 * t);
    }
  } // [B](T) = sum_t fr^32t(B) sum_a LQ[t][a] X_a(T)
}
// Sizes that depend on the row count: NS = RD rows, code length K2, mm = lg domain, npts = (mt+tx) 2^dd points.
static void dims() {
  NS = RD;
  MW = (NS + 7) / 8 * 4;
  nh = 4 + (NS > 256);
  K2 = K1 - 1 + 4 * mg * MU;
  mm = 9;
  while ((1 << mm) < K2 + MU) mm++;
  npts = mt + tx << dd;
}
static int gz() { return gb(mg ? (NH + 4 * MU + 5) * 5 / 3 : NH + 3); }
static int dm2() { return 2 * NS <= 1 << 2 * nh; }
// Refuses shapes out of range, and shapes not listed in CERT unless a test build sets TOY.
static void gate() {
  if (mm > 13 || npad() > 1024 || rho > 1536 || 4 * J_ < tq + 4 || 2 * rho > K1 - tq || gq > 24)
    puts("shape out of range"), exit(1);
  if (dd < 12 || dd > 22 || tq > 28 || tx >= tq || NI > 13 || !OT && (k2 > 256 || gT > 64 || rE < 8))
    puts("shape out of range"), exit(1);
  {
    int k[26] = {cidn, 0,  0,  0,   4,  NX,          J_, tq, UP_ ? 32 * UP_ + mt : tx, dd,
                 rho,  AS, gq, mb,  gp, J2,          m2, q2, U2 ? 32 * U2 + mt2 : tx2, d2,
                 pE,   pL, a2, g2_, mg, (NS + 3) / 4},
        o = 0;
    for (auto &r : CERT) o |= !memcmp(r, k, 100) && k[25] <= r[25];
    if (!o && !tenv("TOY")) puts("shape not certified"), exit(1);
  }
}
// Reads the circuit files p under shape sh and builds the layout: glue rows, elimination of words,
// new bit cells, the place of each word in the table (CS, cp), and the format digest cid.
static void load(const char *p, const char *sh) {
  shp(sh);
  wperm();
  // Read the file as 64-bit words; header: circuit id, first block zb, end block (NB = v[2] - zb), words nwd, kb, tb.
  FILE *f = fopen(p, "rb");
  fseek(f, 0, 2);
  long n = ftell(f) / 8;
  rewind(f);
  vector<u64> v(n + 16);
  fread(v.data(), 8, n, f);
  fclose(f);
  int zb = v[1];
  NB = v[2] - zb;
  nwd = v[3];
  kb = v[4];
  tb = v[5];
  if (v[0] != cidn || v[6] != 1 || v[7] != v[2] || nwd > 54 || (nwd & 1)) abort();
  Z0 = 0;
  long o = 8;
  int base[32], mx = 0;
  tb += Z0 - zb;
  if ((Z0 - zb) & ((1 << kb) - 1)) abort();
  // Parse the glue rows of 32 row types s, twice (t = 0, 1); each entry is (block, word, three coefficients f).
  for (int t = 0; t < 2; t++)
    for (int s = 0; s < 32; s++) {
      long nr = v[o], ne = v[o + 1], *pt = (long *)&v[o + 2];
      u64 *e = &v[o + 2 + nr];
      o += 2 + nr + 4 * ne;
      if (!t) base[s] = nr << kb;
      if (nr && s > 3 && s != 8 && s < 16) abort();
      for (long r = 0; r < nr; r++) {
        long a = r ? pt[r - 1] : 0, R = t ? base[s] + r : r << kb, q = R >> kb;
        if (a == pt[r]) continue;
        Row w;
        w.rep = !t;
        w.lo = q & 3;
        w.I = (q >> 2 << kb) + (R & ((1 << kb) - 1));
        w.kind = s < 3 ? s : s < 16 ? 2 : s >= 24;
        w.slot = s < 3 ? 32 + w.lo : s == 3 ? 36 + w.lo : 8 * w.lo + (s & 7) * (s > 8);
        for (; a < pt[r]; a++) {
          u64 *x = e + 4 * a;
          Ent y = {u32((x[0] >> 8) - zb + Z0), u32((x[0] & 255) - 166 + IO0), {x[1], x[2], x[3]}};
          y.sh = !t && y.blk >= tb;
          if (y.blk < Z0 || y.blk + (y.sh << kb) >= Z0 + NB + y.sh || y.wd < IO0 || y.wd >= IO0 + nwd) abort();
          w.e.push_back(y);
        }
        mx = std::max(mx, w.I + (w.rep << kb));
        RW.push_back(w);
      }
    }
  if (o != n) abort();
  FR = RW;
  NB0 = NB;
  nw0 = nwd;
  int C = 1 << kb, ONE = JM;
  if (tb & C - 1 || NB & C - 1 || Cn & C - 1) abort();
  typedef vector<std::pair<u32, u64>> Eq;
  int NW = NB * 384;
  vector<int> us(NW), cp(NW, -1);
  vector<Eq> EQ, df(NW);
  vector<u8> bn(NW), el(NW), lv(NW), gr;
  LR.assign(NW, 0);
  auto id = [](const Ent &e, int y) { return e.blk + e.sh * y << 7 | e.wd; };
  // Linear rows (slot > 35) become equations EQ over (block, word) ids, with coefficients in L.
  for (auto &w : RW)
    for (int j = 0; j < 3; j++)
      for (int y = 0; y < (w.rep ? C : 1); y++) {
        Eq q;
        for (auto &e : w.e)
          if (e.f[j]) us[id(e, y)]++, q.push_back({id(e, y), e.f[j]});
        if (w.slot > 35 && q.size()) EQ.push_back(q), gr.push_back(w.rep && !y);
      }
  // Block 0 fixes message words 5, 6, 7 to cidn, NET_[4] and 0.
  for (int i = 5; i < 8; i++) EQ.push_back({{JM + i, 1}, {ONE, i < 6 ? cidn : i < 7 ? NET_[4] : 0}}), gr.push_back(0);
  // Per block: flags lf, the words the layer reads (LR) and those read as bits (bn); equations set by the flags.
  {
    vector<u64> lf(NB, ~0ull);
    for (auto &q : EQ) {
      u64 c = 0;
      int n = 0, u = 0;
      for (auto &t : q)
        if (t.first == ONE)
          c ^= t.second;
        else
          n += t.second == 1 ? 1 : 2, u = t.first;
      if (n == 1 && u % 128 == JLF) lf[u >> 7] = c;
    }
    for (int b = 0; b < NB; b++) {
      int *u = &us[b << 7], re = u[JLF] | u[JOUT] | u[JOUT + 1] | u[JOUT + 2] | u[JOUT + 3],
          ad = u[JC] | u[JCO] | u[JAND];
      for (int w = 0; w <= JAND; w++)
        LR[b << 7 | w] = w >= JX ? !!ad : re && w < JCUR, bn[b << 7 | w] = LR[b << 7 | w] || re && w < JOUT && !~lf[b];
      if (re && ~lf[b])
        for (int i = 0; i < 12; i++)
          if (lf[b] >> 57 + i / 2 & 1)
            EQ.push_back({{b << 7 | JCUR + i % 4, 1}, {b << 7 | (i < 4 ? JK : JM - 4) + i, 1}}), gr.push_back(0);
    }
  }
  if (LR[0]) puts("block 0 is real"), exit(1); // words the layer reads; the others are 0 there
  // ad and rs rewrite a form by substituting eliminated words through df.
  std::function<void(Eq &, u32, u64)> ad = [&](Eq &o, u32 i, u64 c) {
    if (el[i]) {
      for (auto &t : df[i]) ad(o, t.first, kmul(c, t.second));
      return;
    }
    for (auto &t : o)
      if (t.first == i) {
        t.second ^= c;
        return;
      }
    o.push_back({i, c});
  };
  auto rs = [&](const Eq &q) {
    Eq o, r;
    for (auto &t : q) ad(o, t.first, t.second);
    for (auto &t : o)
      if (t.second) r.push_back(t);
    return r;
  };
  u32 B0 = NB << 7;
  // Picks the pivot word of an equation to eliminate, or -1.
  auto pv = [&](Eq &q, int ps) {
    int n = 0, nb = 0, sm = 1, bs = -1;
    u64 c = 0;
    long bk = 1L << 60;
    for (auto &t : q)
      if (t.first >= B0)
        nb++;
      else if (t.first != ONE)
        sm &= !n++ || c == t.second, c = t.second;
    if (!n && !nb && q.size()) puts("no witness"), exit(1);
    sm &= n < 5 && nb < 25;
    n += nb;
    for (int i = 0; i < q.size(); i++) {
      u32 u = q[i].first, w = u % 128;
      long k = (long)((u >> 7 < tb) * 64 + bn[u] * 32 +
                      (w >= JOUT && w < JX ? 9
                       : w == JC           ? 8
                       : w >= JM && w < JK ? 7
                                           : 0))
                   << 32 |
               ~u;
      if (u != ONE && u < B0 && (sm || ps && !bn[u] && (n < 4 || us[u] * n < 65)) && k < bk) bk = k, bs = i;
    }
    return bs;
  };
  auto eli = [&](Eq &e, int ps) {
    Eq q = e = rs(e);
    int bs = pv(q, ps);
    if (bs >= 0) {
      u32 u = q[bs].first;
      u64 c = kinv(q[bs].second);
      q.erase(q.begin() + bs);
      for (auto &t : q) t.second = kmul(t.second, c), bn[t.first] |= bn[u];
      df[u] = q;
      el[u] = 1;
      e.clear();
    }
  }; // a bit-read word is only ever a XOR of words, a constant and bits times constants
  // nbit allocates a new bit cell, 60 per cell, shared by C calls (p = 1) or not (p = 0).
  int N2 = NB, zc[2] = {60, 60 * C}, pb[2];
  vector<u32> gt[2];
  std::map<u32, std::array<Eq, 2>> pd;
  std::map<int, int> tv;
  vector<u8> sr(NW);
  auto nbit = [&](int p) {
    if (zc[p] == 60 * (p ? 1 : C)) zc[p] = 0, pb[p] = N2, N2 += C;
    if (N2 > 2 * NB) abort();
    u32 b = pb[p] + zc[p] / 60 << 7 | zc[p] % 60;
    zc[p]++;
    gt[p].push_back(b);
    return b;
  };
  std::swap(zc[0], zc[1]); // bits live 60 to a cell (word 127 of a block >= NB)
  // Group the product rows (a, b, c) of each glue chunk of each call.
  std::map<int, std::array<Row *, 17>> om;
  for (auto &w : RW) {
    for (auto &e : w.e) sr[id(e, 0)] |= e.sh && kb;
    if (w.slot < 36)
      om[8 * w.I + (w.slot < 32 ? w.lo : 4 + w.lo)][w.kind > 1 ? 16 : 8 * w.kind + w.slot % 8 * (w.slot < 32)] = &w;
  }
  // Six passes: products of two-valued forms and words of few values become bits, then equations are eliminated.
  for (int ps = 0; ps < 6; ps++) {
    if (ps != 1) {
      std::map<u32, vector<u64>> B;
      vector<std::array<u32, 3>> tr;
      auto mk = [&](u32 u) {
        u64 m = 0;
        for (auto &t : rs({{u, 1}})) m |= t.first == ONE || t.first >= B0 ? t.second : ~0ull;
        return m;
      };
      for (auto &g : om) {
        int n[3] = {}, w[3], nc = 1;
        auto &r = g.second;
        auto co = [&](int k, int j, int y) {
          Eq q;
          if (r[k])
            for (auto &e : r[k]->e)
              if (e.f[j]) q.push_back({id(e, y), e.f[j]});
          return rs(q);
        };
        for (int i = 0; i < 8; i++)
          if (r[i] && r[8 + i]) {
            nc = r[i]->rep ? C : 1;
            for (int j = 0; j < 9; j++)
              if (co(i, j / 3, 0).size() && co(8 + i, j % 3, 0).size())
                for (int t = 0; t < 3; t++)
                  if ("\1\2\4\3\6"[j / 3 + j % 3] >> t & 1) n[t]++, w[t] = 9 * i + j;
          }
        int sq = g.first & 4 && r[0] && r[8] && !ps;
        for (int j = 0; j < 3 && sq; j++)
          sq = co(0, j, 0) == co(8, j, 0); // a square: a_0^2 = c_0, a_2^2 = c_1, a_1^2 = c_1 + c_2
        for (int t = 0; t < 3; t++)
          if (sq || n[t] == 1) {
            vector<std::array<Eq, 3>> z;
            for (int y = 0; y < nc; y++) {
              if (sq) w[t] = 4 * (3 - t) % 12;
              std::array<Eq, 3> a = {co(w[t] / 9, w[t] % 9 / 3, y), co(8 + w[t] / 9, w[t] % 3, y), co(16, t, y)};
              if (sq && t > 1) {
                for (auto &e : co(16, 1, y)) a[2].push_back(e);
                a[2] = rs(a[2]);
              }
              u64 f[3][2] = {};
              u32 u = ONE, ok = 1;
              if (ps) {
                for (int k = 0; k < 2; k++)
                  for (auto &e : a[k])
                    ok &= e.first == ONE || e.first >= B0 && (!f[k][0] || f[k][0] == e.second),
                        f[k][e.first == ONE] = e.second;
                if (!ok || !f[0][0] || !f[1][0]) break;
                for (int k = 0; k < 2; k++)
                  for (auto &e : a[k])
                    if (k || e.first != ONE) a[2].push_back({e.first, kmul(e.second, f[!k][1])});
                a[2] = rs(a[2]);
                a[2].push_back({NW - 1, kmul(f[0][0], f[1][0])});
                if (pv(a[2], 1) >= 0) z.push_back(a);
                continue;
              }
              for (int k = 0; k < 3; k++)
                for (auto &e : a[k]) {
                  if (e.first != ONE) ok &= u == ONE || u == e.first, u = e.first;
                  f[k][e.first == ONE] = e.second;
                }
              if (!memcmp(f[0], f[2], 16)) f[1][1] ^= 1, f[2][0] = f[2][1] = 0;
              if (!ok || !f[0][0] || !f[1][0] || f[2][0] || f[2][1]) continue;
              u64 p = kmul(f[0][1], kinv(f[0][0])), q = kmul(f[1][1], kinv(f[1][0]));
              if (p != q && !B.count(u)) B[u] = {std::min(p, q), p ^ q}, tr.push_back({g.first + 8 * y, t, u});
            }
            if (z.size() == nc) {
              u32 b = nbit(nc > 1);
              for (auto &a : z) {
                a[2].back().first = b;
                pd[b] = {a[0], a[1]};
                BT.push_back({~0u, 0, 1, b, b | 127, b & 127});
                eli(a[2], 1);
                if (a[2].size()) EQ.push_back(a[2]), gr.push_back(0);
                b += 128;
              }
            }
          }
      } // a product of two-valued forms gets a new bit; its row stays
      for (u32 b = 0; b < B0 && ps; b += 128)
        if (LR[b + JC]) {
          u64 x = mk(b + JX), y = mk(b + JY),
              m[3] = {(x | y) > 7   ? ~0ull
                      : (x | y) > 3 ? 15
                      : (x | y) > 1 ? 7
                                    : 3,
                      2 + ((x | y) >> 63), x & y};
          for (int k = 0; k < 3; k++)
            if (u32 u = b + JC + k; !el[u] && (ps > 4 || k != 1) && __builtin_popcountll(m[k]) < 5)
              for (B[u] = {0}; m[k]; m[k] &= m[k] - 1) B[u].push_back(m[k] & -m[k]);
        }
      for (int p = 2; p--;)
        for (auto &b : B) {
          u32 u = b.first, n = p ? C : 1,
              ok = !el[u] && (p ? C > 1 && u >> 7 >= tb && !(u >> 7 & C - 1) : !sr[u & ~(C - 1 << 7)]);
          for (int y = 1; y < n && ok; y++) ok = B.count(u + (y << 7)) && B[u + (y << 7)] == b.second;
          if (!ok) continue;
          for (int y = 0; y < n; y++) df[u + (y << 7)] = {{ONE, b.second[0]}}, el[u + (y << 7)] = 2;
          for (int i = 1; i < b.second.size(); i++)
            for (u64 y = 0, c = nbit(p); y < n; y++, c += 128)
              df[u + (y << 7)].push_back({c, b.second[i]}),
                  BT.push_back({u + (y << 7), b.second[0], b.second[i], c, c | 127, c & 127});
        }
      for (auto &t : tr) tv[t[0]] |= (el[t[2]] == 2) << t[1];
      for (auto &t : tv)
        if (!ps && t.second / 2 == 2) t.second &= 1;
    } // tv: coordinates that the bits make trivial
    for (auto &e : EQ) eli(e, ps);
  }
  // Rewrites a row of call y in reduced words; marks those words live (lv).
  auto rw = [&](const Row &w, int y) {
    vector<Ent> o;
    for (int j = 0; j < 3; j++) {
      Eq q;
      for (auto &e : w.e)
        if (e.f[j]) q.push_back({id(e, y), e.f[j]});
      for (auto &t : rs(q)) {
        int k = 0;
        while (k < o.size() && o[k].blk != t.first) k++;
        if (k == o.size()) o.push_back({t.first});
        o[k].f[j] = t.second;
        lv[t.first] = 1;
      }
    }
    return o;
  };
  struct Xr {
    Row w;
    vector<vector<Ent>> c;
  };
  vector<Xr> xr;
  for (auto &w : RW)
    if (w.slot < 36) {
      xr.push_back({w});
      for (int y = 0; y < (w.rep ? C : 1); y++) xr.back().c.push_back(rw(w, y));
    }
  // Remaining equations become linear glue rows (slots 39 and up), first repeated ones, then single ones.
  for (int ps = 0, n = 0; ps < 2; ps++, n = (n + 14) / 15 * 15 * C)
    for (int i = 0; i < EQ.size(); i++) {
      int g = gr[i] && kb;
      for (int y = 0; y < C && g; y++) g = rs(EQ[i + y]).size();
      if (ps ? rs(EQ[i]).empty() : !g) continue;
      Xr x = {{2, 39 + n % 15 / 3, n / 15 * (ps ? 1 : C), n % 3, !ps}};
      n++;
      for (int y = 0; y < (ps ? 1 : C); y++) {
        Row t;
        for (auto &e : EQ[i + y]) {
          t.e.push_back({e.first >> 7, e.first & 127});
          t.e.back().f[x.w.lo] = e.second;
        }
        x.c.push_back(rw(t, 0));
        EQ[i + y].clear();
      }
      xr.push_back(x);
    }
  // The NX statement forms, rows of kind 3 on message words, which must equal the words of h.
  for (int i = 0; i < NX; i++) {
    Row t = {3, i};
    t.e.push_back({0, JM + 1u + i + i / 4 * 3, {1}});
    xr.push_back({t, {rw(t, 0)}});
  }
  // lw: forms of the words each layer reads; carry words set to constants where the key and zero message fix them.
  vector<Eq> lw(NW);
  for (int u = 0; u < NW; u++)
    if (LR[u]) lw[u] = rs({{u, 1}});
  std::map<vector<Eq>, u32> ek_;
  for (int u = 0; u < NW; u += 128)
    if (LR[u]) {
      auto cw = [&](u32 u, int k) { return k < IO0 ? u + k : 2 * B0 + u + k - IO0; };
      u32 u1 = ek_.insert({vector<Eq>(&lw[u + JK], &lw[u + JK + 4]), u}).first->second;
      for (int k = IO0; k < NCW; k++) lw[cw(u, k)] = {{cw(k > 160 ? u1 : u, k), 1}};
      int h = 512;
      u64 k[4] = {};
      for (int i = 0; i < 12; i++) {
        Eq &q = lw[u + JM + i];
        if (i < 8)
          h |= q.empty() << 7 - i;
        else if (q.size() > 1 || q.size() && q[0].first != ONE)
          h &= 511;
        else if (q.size())
          k[i - 8] = q[0].second;
      }
      for (int w = 0; w < NCW; w++)
        if (!(ND_[w] & ~h)) {
          u64 z = 0;
          for (int i = 0; i < 64 && w > 160; i++)
            if (int p = PI_[64 * w + i]; p >= 0) {
              u32 a = ((u32 *)k)[p / 32], b = ((u32 *)k)[4 + p / 32];
              z |= (u64)((a + b ^ a ^ b) >> p % 32 & 1) << i;
            }
          lw[cw(u, w)].clear();
          if (z) lw[cw(u, w)] = {{ONE, z}};
        }
    }
  // Outputs and flags become glue rows; output-only words and two-valued flags are handled here.
  {
    std::map<u32, std::array<u64, 2>> tw;
    std::map<int, vector<Ent> *> mr[3];
    vector<u8> oc(1 << 17);
    for (auto &x : xr)
      if (x.w.kind < 3 && x.w.slot < 36)
        for (int y = 0, s = x.w.slot; y < x.c.size(); y++) {
          int k = 8 * (x.w.I + y) + (s < 32 ? s / 8 : s - 28);
          oc[k] |= 1;
          if (s > 31 || s % 8 == 0)
            mr[x.w.kind][k] = &x.c[y];
          else
            oc[k] = 3;
        } // words with two values: (a u + b)(c u + d) = 0 or f f = f
    for (auto &m : mr[0]) {
      u64 f[3][2] = {};
      u32 u = ONE, ok = oc[m.first] < 2;
      for (int k = 0; k < 3; k++)
        if (mr[k].count(m.first))
          for (auto &e : *mr[k][m.first]) {
            if (e.blk != ONE) ok &= u == ONE || u == e.blk, u = e.blk;
            ok &= !e.f[1] && !e.f[2];
            f[k][e.blk == ONE] = e.f[0];
          }
      if (!memcmp(f[0], f[2], 16)) f[1][1] ^= 1, f[2][0] = f[2][1] = 0;
      if (ok && f[0][0] && f[1][0] && !f[2][0] && !f[2][1])
        tw[u] = {kmul(f[0][1], kinv(f[0][0])), kmul(f[1][1], kinv(f[1][0]))};
    }
    struct Mx {
      Eq b, b2;
      int p[4], q[4], r[4], hi;
    };
    vector<Mx> mu(NB);
    UN.assign(NB, 0);
    vector<int> nu(NW), at(NW);
    for (int b = 0; b < NB; b++)
      if (LR[b << 7]) {
        Eq &q = lw[b << 7 | JLF];
        u64 c = 0;
        u32 u = ONE;
        for (auto &t : q)
          if (t.first == ONE)
            c = t.second;
          else if (u == ONE)
            u = t.first;
          else
            u = 0;
        Mx &m = mu[b];
        m.hi = c >> 63;
        for (int w = 0; w < 4; w++)
          for (auto &t : rs({{b << 7 | JOUT + w, 1}})) nu[t.first]++;
        int nb = 0, aw = u != ONE;
        for (auto &t : q) aw &= t.first == ONE || t.first >= B0 && !(t.second >> 63);
        if (aw) {
          Eq s[6], o;
          for (auto &t : q) {
            for (int i = 0; i < 6; i++)
              if (t.second >> 57 + i & 1) s[i].push_back({t.first, 1});
            if (u64 z = t.second & ~(126ull << 56)) o.push_back({t.first, z});
          }
          std::map<u32, int> ix;
          std::function<int(const Eq &, int, int)> ev = [&](const Eq &f, int x, int k) {
            int z = 0;
            for (auto &t : f)
              z ^= t.first == ONE      ? k
                   : pd.count(t.first) ? ev(pd[t.first][0], x, 0) & ev(pd[t.first][1], x, 0)
                                       : x >> ix.insert({t.first, ix.size()}).first->second & 1;
            return z;
          };
          int J[3], h = 0;
          for (int x = 0; x < 1 << ix.size() && ix.size() < 11; x++)
            h |= 1 << ev(s[0], x, 1) + 2 * ev(s[2], x, 1) + 4 * ev(s[4], x, 1);
          for (int j = 0; j < 3; j++)
            if (aw &= s[2 * j] == s[2 * j + 1], h >> (1 << j) & 1)
              J[nb++] = j ? JM + 4 * j - 4 : JK, (nb > 2 ? m.b2 : m.b) = nb > 1 ? s[2 * j] : Eq();
          if (aw &= ix.size() < 11 && (h < 2 || !(h & ~22))) {
            q = o;
            LR[b << 7 | JLF] = 2;
            for (int w = 0; w < 4 && nb; w++)
              m.p[w] = b << 7 | J[0] + w, m.q[w] = b << 7 | J[nb > 1] + w, m.r[w] = nb > 2 ? b << 7 | J[2] + w : 0;
          }
        } // all values of the bits leave one selector (or none)
        if (!aw) {
          if (u == ONE) q = {{ONE, c & ~(126ull << 56)}}, LR[b << 7 | JLF] = 2;
          if (u == ONE && !bn[b << 7 | JCUR]) c = 0;
          u64 l = c, d = 0;
          int ok = u == ONE || tw.count(u);
          if (u != ONE && ok) l ^= tw[u][0], d = tw[u][0] ^ tw[u][1], ok = d && !(d & ~(126ull << 56));
          for (int w = 0; w < 4; w++) {
            int s = l >> 57 + w / 2 & 21, t = (l ^ d) >> 57 + w / 2 & 21;
            ok &= !(s & s - 1 || t & t - 1 || !s != !t || s && !d);
            if (s)
              m.p[w] = b << 7 | (s < 2   ? JK
                                 : s < 5 ? JM
                                         : JM + 4) +
                                    w,
              m.q[w] = b << 7 | (t < 2   ? JK
                                 : t < 5 ? JM
                                         : JM + 4) +
                                    w;
          }
          if (!ok) {
            m = {};
            q = rs({{b << 7 | JLF, 1}});
            SEL = LR[b << 7 | JLF] = 1;
            for (int w = b << 7 | JCUR; w % 128 < JOUT; w++) LR[w] = 1, lw[w] = rs({{w, 1}});
          } else if (d)
            m.b = {{u, kinv(d)}, {ONE, kmul(kinv(d), tw[u][0])}}, m.hi = l >> 63, q = {{ONE, l & ~(126ull << 56)}},
            LR[b << 7 | JLF] = 2;
        } // a two-valued LF becomes glue rows; any other is refused (SEL)
        for (int w = 0; w < 4; w++)
          if (m.hi || m.p[w])
            for (auto &t : rs({{b << 7 | JCUR + w, 1}}))
              nu[t.first] += 1 + m.hi + (nb > 2), at[t.first] = b << 7 | JCUR + w;
      }
    for (auto &q : lw)
      for (auto &t : q) lv[t.first] = 1;
    auto em = [&](int sl, int I, int n, auto f) {
      Xr x[3];
      for (int y = 0; y < n; y++) {
        Row t[3];
        f(y, [&](int k, u32 u, int j, u64 c) {
          t[k].e.push_back({u >> 7, u & 127});
          t[k].e.back().f[j] = c;
        });
        for (int k = 0; k < 3; k++) x[k].w = {k, sl, I, 0, n > 1}, x[k].c.push_back(rw(t[k], 0));
      }
      xr.insert(xr.end(), x, x + 3 - (sl < 32 && sl % 8));
    };
    auto mx = [&](int b, int w, auto &f) {
      Mx &m = mu[b];
      if (w % 3 == 0)
        for (auto &t : m.b) f(0, t.first, 0, t.second);
      if (m.p[w]) f(1, m.p[w], w % 3, 1), f(1, m.q[w], w % 3, 1), f(2, m.p[w], w % 3, 1), m.p[w] = 0;
    };
    for (int g = 0; g < NB; g += C)
      for (int s = 0; s < 3; s++)
        em(36 + s, g, C, [&](int y, auto f) {
          int b = g + y, z = s < 2, c = 0;
          if (!LR[b << 7]) return;
          auto un = [&](int w) {
            int u = b << 7 | JOUT + w;
            return !el[u] && !lv[u] && nu[u] == 1;
          };
          if (!s) UN[b] = un(1) + 2 * (un(2) && un(3));
          for (int w = 3 * s; w < 3 * s + 3 && w < 4 && z; w++) {
            Eq q = rs({{b << 7 | JOUT + w, 1}});
            u32 u = q.size() == 1 && q[0].second == 1 ? q[0].first : ONE;
            if (w % 3 == 0) c = at[u] >> 7;
            z = u != ONE && !lv[u] && nu[u] == 2 && at[u] == (c << 7 | JCUR + w) && rs({{at[u], 1}}) == q;
          }
          for (int w = 3 * s; w < 3 * s + 3 && w < 8; w++)
            if (w > 3) {
              if (mu[b].hi) f(2, b << 7 | JCUR + w - 4, w % 3, 1);
            } else if (z)
              mx(c, w, f);
            else if (!(2 * UN[b] >> w - w / 3 & 1))
              f(2, b << 7 | JOUT + w, w % 3, 1);
        }); // rows 8..10 of instance b hold its outputs; an output read only by a selector has no cell
    for (int g = 0, n = 0; g < NB; g += C)
      for (int s = 0; s < 2; s++) {
        int z = 0;
        for (int y = 0; y < C; y++) z |= mu[g + y].r[0];
        if (z) {
          for (; z; n++)
            for (int y = z = 0; y < C; y++) z |= oc[8 * (n / 4 * C + y) + n % 4];
          for (int i = 2; i--;)
            em((n - 1) % 4 * 8 + i, (n - 1) / 4 * C, C, [&](int y, auto f) {
              Mx &m = mu[g + y];
              if (m.r[0])
                for (int w = 3 * s; w < 3 + s; w++)
                  if (i) {
                    if (w % 3 == 0)
                      for (auto &t : m.b2) f(0, t.first, 0, 1);
                    f(1, m.p[w], w % 3, 1);
                    f(1, m.r[w], w % 3, 1);
                  } else
                    f(2, g + y << 7 | JCUR + w, w % 3, 1), mx(g + y, w, f);
            });
        }
      } // three sources: a dot row with two products
    for (int b = 0, n = 0; b < NB; b++)
      for (int s = 0; s < 2; s++)
        if (s ? mu[b].p[3] : mu[b].p[0] | mu[b].p[2]) {
          while (oc[n] || n % 8 < 4) n++;
          oc[n] = 1;
          em(32 + n % 4, n / 8, 1, [&](int, auto f) {
            for (int w = 3 * s; w < 3 + s; w++) {
              if (mu[b].p[w]) f(2, b << 7 | JCUR + w, w % 3, 1);
              mx(b, w, f);
            }
          });
        }
  }
  // carries fixed by zero message words or a constant key get no cell
  lv[ONE] = 0;
  for (int u = 0; u < NW; u++) bn[u] = LR[u] == 1;
  for (auto &q : lw)
    for (auto &t : q) bn[t.first] = 1;
  for (auto &b : BT) lv[b[3]] = 0, lv[b[4]] = 1;
  {
    struct Gr {
      int r[17], y = 0, n = 0, tm = 0;
      Gr() { memset(r, -1, 68); }
    };
    std::map<int, Gr> gm;
    vector<Gr> gv;
    for (int i = 0; i < xr.size(); i++) {
      auto &x = xr[i];
      int n = x.c.size(), ok = n > 1, s = x.w.slot;
      auto &a = x.c[0];
      for (int y = 1; y < n && ok; y++) {
        auto &b = x.c[y];
        ok = a.size() == b.size();
        for (int j = 0; j < a.size() && ok; j++)
          ok = !memcmp(a[j].f, b[j].f, 24) &&
               (x.c[1][j].blk == a[j].blk ? b[j].blk == a[j].blk
                                          : b[j].blk == a[j].blk + (y << 7) && !(a[j].blk >> 7 & C - 1));
      }
      if (x.w.kind < 3 && (s < 36 || s > 38)) {
        Gr &g = gm[x.w.I << 6 | (s < 32 ? s / 8 : s < 36 ? s - 28 : 3 * s - 100 + x.w.lo)];
        g.r[x.w.kind > 1 ? 16 : 8 * x.w.kind + (s < 32 ? s % 8 : 0)] = i;
        if (!ok) g.n = n;
      }
    }
    for (auto &p : gm)
      for (int y = 0; y < std::max(1, p.second.n); y++)
        p.second.y = y, gv.push_back(p.second); // n = 0: all copies alike
    auto E_ = [&](Gr &g, int k) -> vector<Ent> & {
      static vector<Ent> z;
      return g.r[k] < 0 ? z : xr[g.r[k]].c[g.y];
    };
    for (auto &g : gv)
      if (g.r[0] >= 0) {
        Row &w = xr[g.r[0]].w;
        int m = 0, k[2] = {};
        g.tm = 7;
        for (int y = g.y; y < (g.n ? g.y + 1 : C); y++)
          g.tm &= tv[8 * (w.I + y) + (w.slot < 32 ? w.slot / 8 : w.slot - 28)];
        for (int u = 0; u < 3; u++)
          for (auto &e : E_(g, 8 * u))
            for (int j = 0; j < 3; j++) (u < 2 ? k[u] : m) |= !!e.f[j] << j;
        for (int j = 0; j < 9; j++)
          if (k[0] >> j / 3 & k[1] >> j % 3 & 1) m |= "\1\2\4\3\6"[j / 3 + j % 3];
        if (!(m & ~g.tm) && *std::max_element(g.r + 1, g.r + 8) < 0)
          for (int u = 0; u < 17; u += 8)
            if (g.n)
              E_(g, u).clear();
            else if (g.r[u] >= 0)
              xr[g.r[u]].w.kind = 5;
      }
  } // a row that only made bits is dropped
  // Place live words in the table: groups of four words across C calls, single repeated words, then the rest.
  // CS maps a (column, row) slot to its word; cp maps a word to its slot.
  {
    vector<u32> it[3];
    int Cg = Cn / C;
    for (int g = 0; g < 3 * NB; g += C)
      for (int w = 0; w < 128; w++) {
        auto fl = [&](int w) {
          int n = 0;
          for (int y = 0; y < C; y++) n += lv[g + y << 7 | w];
          return n == C;
        };
        if ((g >= 2 * NB ? w % 4 == 0 : w <= JOUT && vwd(w) % 4 == 0 && w != JT) && fl(w) && fl(w + 1) && fl(w + 2) &&
            fl(w + 3))
          it[0].push_back(g << 7 | w), w += 3;
        else if (fl(w))
          it[1].push_back(g << 7 | w);
        else
          for (int y = 0; y < C; y++)
            if (lv[g + y << 7 | w]) it[2].push_back(g + y << 7 | w);
      }
    WG_ = C * (4 * it[0].size() + it[1].size() + (it[2].size() + C - 1) / C);
    RD = WG_ / Cn + 1;
    if (RD > 1000) abort();
    while (it[0].size() > RD / 4 * Cg) {
      for (int i = 0; i < 4; i++) it[1].push_back(it[0].back() + i);
      it[0].pop_back();
    }
    CS.assign(Cn * RD, ~0u);
    auto put = [&](u32 u, int c, int r) {
      cp[u] = c << 10 | r + 4;
      CS[c * RD + r] = u;
    };
    for (int t = 0; t < it[0].size(); t++)
      for (int i = 0; i < 4 * C; i++)
        put(it[0][t] + (i / 4 << 7) + i % 4, t / (RD / 4) * C + i / 4, t % (RD / 4) * 4 + i % 4);
    int t = Cg * RD;
    for (u32 u : it[1]) {
      do t--;
      while (~CS[t / RD * C * RD + t % RD]);
      for (int y = 0; y < C; y++) put(u + (y << 7), t / RD * C + y, t % RD);
    }
    t = 0;
    for (u32 u : it[2]) {
      while (~CS[t]) t++;
      put(u, t / RD, t % RD);
    }
  }
  // Bit cells follow the Cn columns; CG lists each bit with its slot.
  RD += 4;
  cp[ONE] = Cn << 10;
  VC = Cn + C;
  int vs = 0;
  for (int p = 2; p--; VC += (gt[p].size() + RD - 1) / RD * (p ? C : 1)) {
    vs = VC;
    for (int i = 0; i < gt[p].size(); i++)
      for (int y = 0; y < (p ? C : 1); y++) {
        u32 u = gt[p][i] + (y << 7);
        CG.push_back(u);
        CG.push_back(cp[u] = VC + i / RD * (p ? C : 1) + y << 10 | i % RD);
      }
  }
  // Rebuild the rows RW with slots in place of words; rows alike across C calls stay repeated.
  RW.clear();
  mx = 0;
  for (auto &x : xr)
    if (x.w.kind < 5) {
      for (auto &c : x.c)
        for (auto &e : c) e.wd = cp[e.blk] & 1023, e.blk = cp[e.blk] >> 10;
      int ok = x.w.rep && kb;
      auto &a = x.c[0];
      for (int y = 1; y < C && ok; y++) {
        auto &b = x.c[y];
        ok = a.size() == b.size();
        for (int i = 0; i < a.size() && ok; i++) {
          if (y == 1) a[i].sh = a[i].blk != b[i].blk;
          ok = a[i].wd == b[i].wd && !memcmp(a[i].f, b[i].f, 24) && b[i].blk == a[i].blk + y * a[i].sh &&
               !(a[i].sh && (a[i].blk & C - 1 || a[i].blk >= vs));
        }
      }
      for (int y = 0; y < (ok ? 1 : x.c.size()); y++) {
        Row w = x.w;
        w.rep = ok;
        w.I += y;
        w.e = x.c[y];
        if (!ok)
          for (auto &e : w.e) e.sh = 0;
        mx = std::max(mx, w.I + (ok ? C : 1));
        if (w.e.size() || w.kind > 2) RW.push_back(w);
      }
    }
  // Split the read forms into constants CN, bit references RB and slot references RF.
  for (u32 u = 0; u < NW; u++)
    for (auto &t : lw[u]) {
      u32 b = u % B0 >> 7, x = u < B0 ? vwd(u & 127) : 128 + u % 128;
      if (t.first == ONE)
        CN.push_back({b, x, t.second});
      else if (t.first / B0 == 1)
        RB.push_back({b, x, t.second, cp[t.first], u & 127});
      else if (t.second == 1)
        RF.push_back({b, x, cp[t.first] >> 10, cp[t.first] & 1023});
      else
        abort();
    }
  for (auto &b : BT) {
    if (b[0] >= B0) {
      b[1] = PD.size();
      for (auto &f : pd[b[3]]) {
        for (auto &t : f)
          if (t.first != ONE) PD.push_back(cp[t.first]);
        PD.push_back(0);
      }
    }
    b[3] = cp[b[3]], b[4] = cp[b[4]];
  }
  S7 = 2;
  if (SEL) puts("selector rows"), exit(1);
  if (getenv("DEFS")) {
    FILE *g = fopen(getenv("DEFS"), "w");
    fprintf(g, "%d 4 %d\n", Cn, NX);
    for (u32 u = 0; u < B0; u++)
      if (u % 128 >= 44 && u % 128 < 44 + nwd) {
        fprintf(g, "%u", u);
        for (auto &t : rs({{u, 1}})) fprintf(g, " %d %lu", cp[t.first] < 0 ? -1 - (int)t.first : cp[t.first], t.second);
        fprintf(g, "\n");
      }
    fclose(g);
  }
  // NI: instance bits, enough for all blocks and rows.
  NI = 7;
  while ((1 << NI) < std::max(NB, mx)) NI++;
  dims();
  if (getenv("SLOTS")) {
    long ns = 0, nc = 0;
    for (u32 u : CS) ns += !!~u, nc += ~u && (u / 128 / NB == 2 || u / 128 < NB && u % 128 < IO0);
    printf("slots %ld, of which carries %ld; rows %d\n", ns, nc, NS);
  }
  gate();
  // Format digest: the shape words and NET_ with kind 7, then the circuit file with kind 8.
  u64 h[40] = {0x706663, (u64)J_, (u64)tq,   (u64)dd,  (u64)tx, (u64)rho, (u64)AS, (u64)gq, (u64)XB_,
               (u64)n,   7,       (u64)cidn, (u64)LAG, (u64)mb, 1,        (u64)gp, 0,       0,
               0,        J2,      m2,        q2,       tx2,     d2,       pE,      pL,      a2,
               g2_,      mg,      4,         UP_,      mt,      U2,       mt2,     NX};
  memcpy(h + 35, NET_, 40);
  chain(cid, h, 40, 7);
  chain(cid, v.data(), n, 8);
}
// layer DAG. node ids: 4096+64w+b bit b of word w; from N0 xor nodes
enum { N0 = 4096 + 64 * NWD };
// x: nodes that XOR two or three earlier nodes (third -1 if absent).
// g[k][p]: nodes at position p of the list AB+C; A = g0+g3, B = g1+g3, C = g2+g3+g4 (see pull_dag).
struct Dag {
  vector<std::array<int, 3>> x;
  int g[5][NPS];
};
static Dag DG[1];
static const u32 IV4[4] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A};
static const u8 GX[8][4] = {{0, 4, 8, 12},  {1, 5, 9, 13},  {2, 6, 10, 14}, {3, 7, 11, 15},
                            {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13},  {3, 4, 9, 14}};
// List position of bit n of output o_t.
static int OP(int t, int n) { return 64 * (t < 4 ? 176 + t : 164 + t) + n; }
// Builds the DAG of one call: the BLAKE3 state as XORs of word bits, the adder constraints, output bits
// and the check constraints on X, Y, c, c', a.
static void dag0() {
  Dag &D = DG[0];
  memset(D.g, -1, sizeof D.g);
  D.x.clear();
  typedef std::array<int, 32> S;
  auto X = [&](int a, int b) {
    if (a < 0) return b;
    if (b < 0) return a;
    D.x.push_back({a, b, -1});
    return N0 + (int)D.x.size() - 1;
  };
  auto Wb = [](int w, int b) { return 4096 + 64 * w + b; };
  auto xr = [&](S a, S b, int n) {
    S o;
    for (int j = 0; j < 32; j++) o[j] = X(a[j + n & 31], b[j + n & 31]);
    return o;
  };
  auto w32 = [&](int w, int i) {
    S o;
    for (int j = 0; j < 32; j++) o[j] = Wb(w + i / 2, 32 * (i & 1) + j);
    return o;
  };
  S v[16];
  // Initial state: key, IV times bit 56 of F, the counter, and bytes 0 and 4 of the flag word.
  for (int i = 0; i < 16; i++) {
    if (i < 8)
      v[i] = w32(JK, i);
    else if (i < 12)
      for (int j = 0; j < 32; j++) v[i][j] = IV4[i - 8] >> j & 1 ? Wb(JLF, 56) : -1;
    else {
      v[i] = w32(JT, i - 12);
      if (i > 13)
        for (int j = 8; j < 32; j++) v[i][j] = -1;
    }
  }
  // Fourteen half-rounds of G; every addition adds 31 adder constraints.
  for (int hr = 0; hr < 14; hr++)
    for (int g = 0; g < 4; g++) {
      const u8 *ix = GX[4 * (hr & 1) + g];
      auto ad = [&](int a, S p, S r) {
        S o;
        for (int j = 0; j < 32; j++) {
          int z = 768 * hr + 128 * a + 32 * g + j, k = j ? Wb(CW0, z) : -1;
          D.x.push_back({p[j], r[j], k});
          o[j] = N0 + D.x.size() - 1;
          if (j < 31) D.g[0][z] = p[j], D.g[1][z] = r[j], D.g[3][z] = k, D.g[2][z] = Wb(CW0, z + 1);
        }
        return o;
      }; // row z: (p + k)(r + k) + k + k' = 0
      S &a = v[ix[0]], &b = v[ix[1]], &c = v[ix[2]], &d = v[ix[3]];
      const u8 *s = SC[hr / 2] + 8 * (hr & 1) + 2 * g;
      a = ad(1, ad(0, a, b), w32(JM, s[0]));
      d = xr(d, a, 16);
      c = ad(2, c, d);
      b = xr(b, c, 12);
      a = ad(4, ad(3, a, b), w32(JM, s[1]));
      d = xr(d, a, 8);
      c = ad(5, c, d);
      b = xr(b, c, 7);
    }
  // Output bits (positions 168..171 and 176..179) and check constraints (172, 173, 180) for each bit b.
  for (int b = 0; b < 64; b++) {
    auto put = [&](int q, int A, int B, int C) {
      int z = 64 * q + b;
      D.g[0][z] = A;
      D.g[1][z] = B;
      D.g[2][z] = C;
    };
    for (int w = 0; w < 4; w++) {
      int i = 2 * w + b / 32;
      put(168 + w, Wb(JLF, 63), X(Wb(JK + w, b), v[8 + i][b & 31]), -1);
      put(176 + w, -1, -1, X(v[i][b & 31], v[8 + i][b & 31]));
    }
    {
      int C = X(Wb(JC, b), b < 63 ? Wb(JC, b + 1) : Wb(JCO, 0)), B = X(Wb(JY, b), Wb(JC, b)),
          A = X(Wb(JX, b), Wb(JC, b));
      put(172, A, B, C);
    }
    put(173, Wb(JX, b), Wb(JY, b), Wb(JAND, b));
    if (b) put(180, -1, -1, b == 1 ? X(Wb(JC, 0), Wb(JCO, 1)) : Wb(JCO, b));
  }
}
// Serializes the expanded layout and the DAG, and absorbs them into cid with kind 10, then the length with kind 0.
static void dags() {
  dag0();
  vector<u64> w = {(u64)NB, (u64)NI, (u64)RD, (u64)kb, RW.size(), RF.size(), CN.size(), 0, 0, BT.size(), RB.size(), 0};
  for (auto &r : RF) w.push_back(r.I | r.vw << 16 | (u64)r.col << 24 | (u64)r.row << 40);
  for (auto *z : {&BT, &RB})
    for (auto &b : *z) w.insert(w.end(), b.begin(), b.end());
  w.insert(w.end(), UN.begin(), UN.end());
  w.insert(w.end(), PI_, PI_ + 64 * NCW);
  for (auto &c : CN) w.push_back(c[0] | c[1] << 16), w.push_back(c[2]);
  auto p3 = [&](int a, int b, int c) {
    w.push_back(a + 1 | (u64)(b + 1) << 21 | (u64)(c + 1) << 42);
  }; // cid also binds the expanded circuit; the counts of gates, gate forms and selector rows are 0
  for (auto &r : RW) {
    w.push_back(r.kind | r.slot << 8 | r.rep << 16 | (u64)r.I << 24 | r.e.size() << 44);
    for (auto &e : r.e) w.insert(w.end(), {(u64)e.blk << 16 | e.wd << 1 | e.sh, e.f[0], e.f[1], e.f[2]});
  }
  for (auto &D : DG) {
    w.push_back(D.x.size());
    for (auto &x : D.x) p3(x[0], x[1], x[2]);
    for (int p = 0; p < NPS; p++) p3(D.g[0][p], D.g[1][p], D.g[2][p]), p3(D.g[3][p], D.g[4][p], -1);
  }
  chain(cid, w.data(), w.size(), 10);
  {
    u64 z = w.size();
    chain(cid, &z, 1, 0);
  }
  if (getenv("XDUMP")) {
    FILE *f = fopen(getenv("XDUMP"), "wb");
    fwrite(w.data(), 8, w.size(), f);
    fclose(f);
  }
}
// Writes (wr = 1) or reads the layout tables to or from the byte vector b.
static void tab(vector<u8> &b, int wr) {
  u8 *p = b.data();
  auto io = [&](void *x, long n) {
    if (wr)
      b.insert(b.end(), (u8 *)x, (u8 *)x + n);
    else
      memcpy(x, p, n), p += n;
  };
  auto v = [&](auto &x) {
    u64 n = x.size();
    io(&n, 8);
    x.resize(n);
    io(x.data(), n * sizeof x[0]);
  };
  for (int *x : {&NB, &NI, &RD, &kb, &tb, &VC, &S7, &NB0, &nw0}) io(x, 4);
  io(cid, 32);
  v(RF);
  v(CN);
  v(CS);
  v(LR);
  v(CG);
  v(PD);
  v(BT);
  v(RB);
  v(UN);
  for (auto *z : {&RW, &FR}) {
    u64 n = z->size();
    io(&n, 8);
    z->resize(n);
    for (auto &r : *z) io(&r, 20), v(r.e);
  }
}
// transposed pass: w (size N0 + nodes), in(k,p) = weight on table k at p. A = g0+g3, B = g1+g3, C = g2+g3+g4, so
// in(3,p) is the sum of the three weights
template <class T, class I> static void pull_dag(int l, vector<T> &w, I in) {
  Dag &D = DG[l];
  w.resize(N0);
  w.resize(N0 + D.x.size());
  for (int k = 0; k < 4; k++)
    for (int p = 0; p < NPS; p++)
      if (D.g[k][p] >= 0) w[D.g[k][p]] ^= in(k, p);
  for (int i = D.x.size(); i--;)
    for (int c : D.x[i])
      if (c >= 0) w[c] ^= w[N0 + i];
}
// Query s: tree depth, base position and opened bytes; xpos takes its position from the squeeze output o.
static int sdep(int s) { return dd + (s < tx); }
static u32 sbase(int s) { return s + std::min(s, tx) << dd; }
static int qlen(int s) { return 4 * NS + 32 * sdep(s); }
static u32 xpos(const u64 *o, int s) { return (UP_ ? 0 : sbase(s)) | ((u32 *)(o + 6))[s] & (1 << sdep(s) + tb_) - 1; }
// slots of the record (paths, then tops) in wire order: f(slot, 0) sent, (1, s) = the node of path s, (2, slot) = a
// copy; g(height) closes a level
template <class A, class B> static int upw(const u32 *x, A f, B g) {
  int n = 0;
  for (int h = 0; h <= dd; h++) {
    for (int s = 0; s < (h < dd ? tq : mt); s++) {
      u32 y = h < dd ? x[s] >> h ^ 1 : s;
      int i = h < dd ? s * dd + h : tq * dd + s, a = 0, b = 0;
      while (a < tq && x[a] >> h != y) a++;
      while (h < dd && x[b] >> h + 1 != y >> 1) b++;
      if (a < tq)
        f(i, 1, a);
      else if (b < s && h < dd)
        f(i, 2, b * dd + h);
      else
        f(i, 0, n++);
    }
    if (h < dd) g(h);
  }
  return n;
}
static int upok(const u64 *o) {
  u32 x[32];
  for (int s = 0; s < tq; s++) {
    if ((x[s] = xpos(o, s)) >> dd >= mt) return 0;
    for (int i = 0; i < s; i++)
      if (x[i] >> ys_ == x[s] >> ys_) return 0;
  }
  return upw(x, [](int, int, int) {}, [](int) {}) <= UP_;
} // public test of the nonce: range, distinct Y(x), cap
// nnon: 32-bit values sent in the clear; hlen and reclen: byte lengths of the hashed part and of the record.
static int nnon() { return ntop() + 1 + nrd() + 8 - mg - 5 * OT; }
static long hlen() { return 16 * tq + 4 + 100 * nh + 16 * mg * MU; }
static long reclen() {
  return OT ? 32 + 8 * NX + 16 * (rho + npad() + MU - 1) + 4 * (NH + K2 + nnon()) + tq * qlen(tq) + 32 * mt + hlen()
            : 64 + 8 * NX + 16 * (pE + pL + npad() + (mg ? 1 : MU) + M2) + 4 * (NH + H2 + 2 * k2 - 2 + nnon()) +
                  tq * qlen(tq) + 32 * (UP_ ? mt : tx) + hlen() + q2 * (4 * (rE + rL) + 64 * d2) +
                  64 * (U2 ? mt2 : tx2);
}
// nby(g): wire bytes counted for a round ground by g bits.
static int nby(int g) { return g < 9 ? 0 : g < 15 ? 1 : 3 + g / 64; }
static int nsh(int g) { return g < 15 ? g - 3 : g > 63 ? 0 : std::max(0, g - 18); }
static long wirelen() {
  return ntop() * nby(gb(10)) + 2 * nby(gb(4)) + (NI + 18 + S7 + CB_) * nby(gb(2)) + (9 - 2 * OT) * nby(XB_) +
         reclen() - hlen() - 4 * nnon() + nby(gz()) + (2 - mg - OT) * nby(gp) + nby(gb(H2 + 2)) * !OT +
         OT * (16 - 4 * tq) - 4 * (1 + OT) + (UP_ ? 4 + 32 * (UP_ - mt - tq * dd) : nby(gq)) +
         (U2 ? 4 + 64 * (U2 - mt2 - q2 * d2) : nby(g2_)) - 32 - 16 * tq - 8 * q2;
} // wire: no small nonce, public round, or determined symbol
