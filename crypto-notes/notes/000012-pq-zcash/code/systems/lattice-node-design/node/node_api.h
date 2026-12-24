// the API of step_api.h
#pragma once
static const Sw* CUR;
#if defined GAPS && !defined ULTAB
#ifdef STOCK
#define ULTAB "cdcadddedmbgbaacddaadadaddddd"
#else
#define ULTAB "cdcadddedmbgbaacddaadadaddg"
#endif
#endif
#ifndef ULTAB
#ifdef STOCK
#define ULTAB "cdcadddedmbgbaacaaadddddddddd"
#else
#define ULTAB "cdcadddedmbgbaacaaadddddddg"
#endif
#endif
static const char ULP[] = ULTAB;    // expected table: bit J = never read, bit 2+J = read through its selector only
static int ULT[64], ULX = -1, ULK;  // ULX: test, unlink a slot that is read; ULK: prover keeps the slot's content
#include "macros_on.h"
namespace rl {
typedef ::W W;
static const W Z0 = {0};
static int nck, cid;
static W fw[2], hc[2][16];
static bool hv[2][16];
static W ud[2];
static void unl(int J, W u) { ud[J] = u; }  // u=1: the set of child J is not read
static bool del() { return isdel(cid, nck++); }
static W one() { return ::one; }
static W cst(const F& c) { return (::cm)(::one, c); }
static W cu(u64 c) { return cst(fu(c)); }
static W nw(const F& x) { return nvar(x); }
static W cm(W a, const F& c) { return a.i ? (::cm)(a, c) : a; }
static W cma(W a, const F& c, W b) { return !a.i ? b : b.i ? (::cma)(a, c, b) : (::cm)(a, c); }
static W ca(W a, const F& c) { return cma(::one, c, a); }
static W dbl(W a, W b) { return a.i ? (::dbl)(a, b) : b; }
static void must_(int, W a, W b, W c) {
  if (!del()) must(C_N, a, b, c);
}
static W bit(int b) { return bitw(b); }
static W bitv(const F& x) {
  W w = nvar(x);
  must_(0, w, w, w);
  return w;
}
static void rng_(int, W e, int n) {
  if (!del()) inr(e, n);
}
static W f(int J) { return fw[J]; }
static void ar(int a, int b) {
  ARI = 0;
  for (int J = 0; J < 2; J++) {
    int x = J ? b : a;
    if (x >= 0 && del()) x = -1;
    ARI |= (x != 0) << J;
    fw[J] = x < 0 ? in(I_F + J) : x ? ::one : Z0;
    if (x) (::out)(O_F + J, fw[J]);
  }
}
static W H(int J, int i) {
  if (!hv[J][i]) {
    hv[J][i] = 1;
    int k = I_H + 16 * J + i;
    hc[J][i] = Z0;
    if (fw[J].i) tie0(k, fw[J], hc[J][i] = nvar(fw[J].v() * SRC[k].v()));
  }
  return hc[J][i];
}
static void tie_(int, int J, int i, W e) {
  if (del()) return;
  if (hv[J][i] || !fw[J].i) musteq(C_N, H(J, i), e);
  else {
    hv[J][i] = 1;
    hc[J][i] = e;
    tie0(I_H + 16 * J + i, fw[J], e);
  }
}
#ifdef STAMPRULE
static W stw() { return in(I_ST); }
static W stc(int J) { return in(I_ST + 1 + J); }
#endif
static void out(int i, W e) { (::out)(i, e); }
static void perm5(W* s, int no = 5) {
  POUT = no;
  ::perm(s);
  POUT = PW;
}
static W nmc_(int g, int c, int n) {
  W s[5] = {Z0, Z0, Z0, Z0, cst(tagF(TAGS[g]))};
  for (int h = c; h < c + n; h++)
    for (int b = 0; b < NMW; b += 4) {
      for (int i = 0; i < 4 && b + i < NMW; i++) s[i] = s[i] + in(I_NM + NMW * h + b + i);
      perm5(s, h == c + n - 1 && b + 4 >= NMW ? 1 : 5);
    }
  return s[0];
}
static W nameh(int h) { return nmc_(G_NAME, h, 1); }
static W opn(int i, W x, W lo = Z0) {
  int k = i == 1 ? 0 : i == 2 ? 10 : 8;
  msg(i == 1 ? M_A : i == 2 ? M_B : M_M, x);
  W y = p12(x);
  if (lo.i) y = y * (one() - lo);
  return opw(k, y);
}
static W opn3lo() { return in(I_W + 8); }
static W opnh(int h, W x) {
  msg(h ? M_M : M_A, x);
  return in(I_W + (h ? 9 : 4));
}
static void sets_prod(W k1, W k2, const W* r = 0, const W* fl = 0, int n = 0, W lo1 = Z0, W lo2 = Z0) {
  RELS = 1;
  W c[8] = {one()};
  for (int i = 0; i < n; i++) {
    bool u = fl[i].i == ::one.i;
    W z = u ? Z0 : fl[i] * r[i], a = u ? Z0 - r[i] : one() - fl[i] - z;
    for (int j = i + 1; j >= 0; j--) {
      W x = !j ? Z0 : u ? c[j - 1] : i ? c[j - 1] * fl[i] : fl[i];
      c[j] = j > i ? x : x + (i ? c[j] * a : a);
    }
  }
  if (del()) return;
  rel({W_O}, {B_O1});
  if (k1.i) rel({W_L, V_L}), rel(S_L1, k1);
  if (k2.i) rel({W_R, V_R}), rel(S_R1, k2);
  if (lo1.i || lo2.i) bad("low reading");
  for (int j = 0; j <= n; j++) rel(P_1 + j, c[j]);
}
static void sets_free(W g) {
  RELS = 1;
  if (del() || g.i == ::one.i) return;
  rel({W_O});
  rel(B_O1, g - one());
  rel(P_1, one() - g);
}
static void sets_two(W k1, W k2, W pd, const W* r, const W* fl) {
  RELS = 1;
  for (int h = 0; h < 2; h++) {
    int n = 3 + 3 * h;
    W c[8] = {one()};
    for (int i = 0; i < n; i++) {
      W g = fl[3 * h + i], z = g * r[3 * h + i], a = one() - g - z;
      for (int j = i + 1; j >= 0; j--) {
        W x = !j ? Z0 : i ? c[j - 1] * g : g;
        c[j] = j > i ? x : x + (i ? c[j] * a : a);
      }
    }
    if (del()) continue;
    if (h) rel({}, {B_O1});
    else rel(A_O0, Z0 - pd), rel(A_O1, pd - one());
    if (k1.i) rel(h ? S_L1 : S_L0, k1);
    if (k2.i) rel(h ? S_R1 : S_R0, k2);
    for (int j = 0; j <= n; j++) rel((h ? P_1 : P_0) + j, c[j]);
  }
  if (!del()) rel(C_O0, one() - pd);
}
static void sets_div() {
  RELS = 1;
  free2();
  if (del()) return;
  wide();
  rel({P_1, S_L1}, {B_R1O1});
}
static W lane(int k, int row) { return lanew(k, row); }
static W mac(int i) { return macw(i); }
#include "gadgets.h"
#ifdef STOCK
#include "node_stock.h"
#endif
#include "steps_all.h"
#ifdef TEST_RULES  // a file of rules that only a test registers
#include TEST_RULES
#else
static bool test_rule(const Sw&) { return 0; }
#endif
}
#include "macros_off.h"
static bool step(int id, const App&) {
  static Sw z;
  rl::nck = 0;
  rl::cid = id;
  memset(rl::hv, 0, sizeof rl::hv);
  z.id = id;
  rl::ud[0] = rl::ud[1] = W0;
  const Sw& p = !B.rec && CUR && CUR->id == id ? *CUR : z;
  if (!rl::step(p) && !rl::test_rule(p)) return 0;
  ULT[id] = 0;
  for (int k : {(int)B_L0, (int)S_L0, (int)S_L1, (int)W_L, (int)V_L, (int)Q_M0, (int)Q_N, (int)F_L})
    RDS |= OUTS[O_M + 3 + k];
  for (int k : {(int)A_R0O0, (int)B_R1O1, (int)S_R0, (int)S_R1, (int)W_R, (int)V_R, (int)Q_M1, (int)Q_N, (int)F_L})
    RDS |= 2 * OUTS[O_M + 3 + k];
  for (int J = 0; J < 2; J++) {
    bool a = !(RDS >> J & 1) || ULX == 2 * id + J;
    ULT[id] |= a << J | (!a && rl::ud[J].i) << (2 + J);
    out(O_M + 3 + (J ? U_1 : U_0), a ? one : rl::ud[J]);
  }
  if (B.rec && ULX < 0 && DELID < 0 && !ND_ && ULT[id] != (id < (int)sizeof ULP - 1 ? ULP[id] - 'a' : -1))
    printf("U=%c ", 'a' + ULT[id]), bad("unlink table differs from the expected one");
  return 1;
}
static void rinit() {
  setty = [](const Obj& o) { return o.hd()[0] == fu(T_STAMP) || o.hd()[0] == fu(T_STRETCH) ? 0 : 2; };
}
static const char* rprove(const Sw& p, Obj* a, Obj* b, const F* s3, Obj& o, int rel, F coin) {
  static App q;
  memset(&q, 0, sizeof q);
  q.ty = p.id;
  q.cnt = p.st;
  q.d1 = q.d2 = 1;
  q.os = s3;
  q.lo = synlo(p, q.sw);
  if (!b && !p.s1) q.s2 = p.s2;
  if (p.pa) memcpy(PF[au::CA_], p.pa, 8 * NR);
  if (p.pb) memcpy(PF[au::CA_ + 1], p.pb, 8 * NR);
  Obj* c[2] = {a ? a : DUM, b ? b : DUM};
  q.ul = ULT[p.id] & 3;
  for (int J = 0; J < 2; J++)
    if (ULT[p.id] >> (2 + J) & 1 &&
        (c[J]->hd()[0] == fu(T_ACTS) || (c[J]->hd()[0] == fu(T_PART) && c[J]->hd()[PA_PD] == F0)))
      q.ul |= 1 << J;
  if (ULK) q.ul = 0;
  int f[2] = {a != 0, b != 0};
  CUR = &p;
  const char* e;
  if (rel) {
    unsigned char key[32], t[32];
    prover_key(key);
    SHA256_CTX h;
    SHA256_Init(&h);
    SHA256_Update(&h, &coin, 32);
    SHA256_Update(&h, p.w, sizeof p.w);
    SHA256_Final(t, &h);
    e = Release(c, f, q, key, t, o);
  } else {
    int d = p.id;
    EAG = !(d == S_ID || d == S_STRETCHEXT || d == S_STRETCHJOIN || d == S_LIFT ||
            (d >= S_MERGE && d <= S_TJOIN && d != S_UNANC) || d == S_PAIR);
#ifdef GAPS
    EAG |= d >= S_INGEST;
#endif
    for (Obj* x : {a, b})
      if (x) {
        bool k = 0;
        for (int t : {T_STAMP, T_STRETCH, T_PCL, T_TREE}) k |= x->hd()[0] == fu(t);
        EAG |= !k;
      }
    prover_key(PKEY);
    SHA256_CTX h;
    SHA256_Init(&h);
    SHA256_Update(&h, "mode P", 6);
    SHA256_Update(&h, p.w, sizeof p.w);
    SHA256_Final(PTAPE, &h);
    e = Prove(c, f, q, o);
    EAG = 0;
  } /* eager pads unless step and children are public; PKEY = the prover key from seed.h (fixed only under FIXED_SEED) */
  CUR = 0;
  return e;
}  // the step witness enters the coin hash through the tape
static void rcensus() {
  printf("caps: wires %d rows %d groups %d perms %d; common nodes %d; overflow %d\n", CAPW, CAPR, CAPG, CAPP, B.NN,
         B.ov);
  for (int i = 0; i < NID; i++)
    if (SR[i].nw > 1)
      printf("step %2d perms %2d wires %4d rows %4d groups %d bits %d nodes %zu\n", i, SR[i].np, SR[i].nw, SR[i].nr,
             SR[i].ng, SR[i].nb, SR[i].nd.size());
}
