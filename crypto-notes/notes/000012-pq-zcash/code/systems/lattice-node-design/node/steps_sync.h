// sync steps; they use the norm relation, column links and one digest key for both halves
#ifndef SY_MOCK
#define SY_MOCK
static F evc(const F* s, int o, int st) {
  if (C.dry) return F0;
  F e = hashF("mock eta", 0), a = F0;
  for (int i = 4096 / st - 1; i >= 0; i--) a = a * e + s[o + st * i];
  return a;
}
static bool lnk(int J, const F* s, W c) {
  return C.dry || !C.f[J] || (s && !memcmp(s + 4096, C.s[J] + (c.x == F1 ? 4096 : 0), 32 * 4096));
}
// O0=1 if g0=0; O1=1 if g1=0=f0; O1=(column c of child 0).O0 if f0 (then g1=0)
static void sets_ingest(W f0, W c, W g0, W g1) {
  C.kind = 5;
  C.wires++;
  C.rows++;
  if (C.p->s3) memcpy(C.s3, C.p->s3, 32 * 8192);
  F a = evc(C.s3, 0, 1), b = evc(C.s3, 4096, 1);
  ck(-6, lnk(0, C.p->s1, c));
  ck(-5, C.dry || g0.x == F1 || a == F1);
  ck(-4, C.dry || g1.x == F1 || b == (f0.x == F1 ? a * evc(C.p->s1, 4096, 1) : F1));
}
// O0.O1 = L.R^f1 (L,R = columns c0,c1 of the children); sp=1: k0.O0=u0^2-(X+R)v0^2, k1.O1=u1^2-5(X+R)v1^2, (u,v) =
// even, odd words of the low columns of s1,s2; sp=0: O0=1
static void sets_route(W f1, W c0, W c1, W sp, W R, W k0, W k1) {
  C.kind = 6;
  C.wires += 3;
  C.rows += 3;
  const F* s[2] = {C.p->s1, C.p->s2};
  if (C.p->s3) memcpy(C.s3, C.p->s3, 32 * 8192);
  bool d = C.dry || !s[0] || !s[1];
  ck(-6, lnk(0, s[0], c0));
  ck(-7, lnk(1, s[1], c1));
  F o[2] = {evc(C.s3, 0, 1), evc(C.s3, 4096, 1)}, k[2] = {k0.x, k1.x}, t = hashF("mock eta", 0) + R.x;
  ck(-4, d || o[0] * o[1] == evc(s[0], 4096, 1) * (f1.x == F1 ? evc(s[1], 4096, 1) : F1));
  for (int b = 0; b < 2; b++)
    ck(-10 - b, d || sp.x == F0 || k[b] * o[b] == sqr(evc(s[b], 0, 2)) - fu(1 + 4 * b) * t * sqr(evc(s[b], 1, 2)));
  ck(-5, d || sp.x == F1 || o[0] == F1);
}
#else
#include "node_sync.h"
#endif
static void colsel(int J, W c, W* d) {
  for (int i = 0; i < 4; i++) {
    W a = H(J, IC + i);
    d[i] = a + c * (H(J, IC + 4 + i) - a);
  }
}
static void sIngest(const Sw& p) {
  auto& w = wv<WIngest>(p);
  ar(-1, 0);
  W f0 = f(0), e = nw(w.e), R = nw(w.R), c = bitv(w.c), g0 = bitv(w.g0), g1 = bitv(w.g1), a0 = nw(w.prev), d[4];
  EQH(0, 0, cm(f0, fu(T_PCL)));
  MUST(f0, e, H(0, 1));
  MUST(f0, R, H(0, 2));
  MUST(f0, g1, Z0);
  RNG(e, 20);
  colsel(0, c, d);
  MUST(f0, a0, d[1]);
  sets_ingest(f0, c, g0, g1);
  W n0 = nameh(0), n1 = nameh(1), l0 = nw(w.lh[0]), a1 = sel(g0, hash(G_ST, {a0, e, n0, l0}), a0), l1 = nw(w.lh[1]),
    a2 = sel(g1, hash(G_ST, {a1, e, n1, l1}), a1);
#ifdef STAMPRULE
  out(0, cu(T_PCL));
  out(1, e);
  out(2, R);
  out(IC, a0);
  out(IC + 1, a1);
  out(IC + 4, sel(f0, d[0], a1));
  out(IC + 5, a2);
  out(IC + 6, d[2]);
  out(IC + 7, d[3]);
  EQ(d[2], H(0, IC + 6));
  W s = stw();
  RNG(s, 13);
  RNG(sgap(s, 0, f0), 16);
}
#else
  out(0, cu(T_PCL));
  out(1, e);
  out(2, R);
  out(IC, a0);
  out(IC + 1, a1);
  out(IC + 4, sel(f0, d[0], a1));
  out(IC + 5, a2);
  out(IC + 6, d[2]);
  out(IC + 7, d[3]);
}
#endif
static void sRoute(const Sw& p, bool sl) {
  auto& w = wv<WRoute>(p);
  ar(1, -1);
  W f1 = f(1), e = H(0, 1), R = H(0, 2), c0 = bitv(w.c0), c1 = bitv(w.c1), sp = bitv(w.sp), k0 = nw(w.k0),
    k1 = nw(w.k1), a[4], b[4], db[5];
  TIE(0, 0, cu(T_PCL));
  EQH(1, 0, cm(f1, fu(T_PCL)));
  MUST(f1, e, H(1, 1));
  MUST(f1, R, H(1, 2));
  colsel(0, c0, a);
  colsel(1, c1, b);
  MUST(f1, a[1], b[0]);
  MUST(f1, a[2], b[2]);
  MUST(f1, a[3], b[3]);
  W en = a[1] + b[1] - b[0];
  BITS(a[2], 5, db);
  NZ_(sp, k0 * k1);
  sets_route(f1, c0, c1, sp, R + a[2], k0, k1);
  out(1, e);
#ifdef STAMPRULE
  if (!sl) {
    W x = a[3] + sp * a[3];
    out(0, cu(T_PCL));
    out(2, R);
    out(IC, a[0]);
    out(IC + 1, sel(sp, en, a[0]));
    out(IC + 2, a[2] + sp);
    out(IC + 3, x);
    out(IC + 4, a[0]);
    out(IC + 5, en);
    out(IC + 6, a[2] + sp);
    out(IC + 7, x + sp);
    EQ(a[2], H(0, IC + 6));
    EQ(b[2], H(1, IC + 6));
    W s = stw(), u = one() - sp;
    RNG(s, 13);
    RNG(u * sgap(s, 0, one()), 16);
    RNG(u * sgap(s, 1, f1), 16);
    return;
  }
#else
  if (!sl) {
    W x = a[3] + sp * a[3];
    out(0, cu(T_PCL));
    out(2, R);
    out(IC, a[0]);
    out(IC + 1, sel(sp, en, a[0]));
    out(IC + 2, a[2] + sp);
    out(IC + 3, x);
    out(IC + 4, a[0]);
    out(IC + 5, en);
    out(IC + 6, a[2] + sp);
    out(IC + 7, x + sp);
    return;
  }
#endif
  W n0 = nameh(0), n1 = nameh(1), fp = nw(w.fp);
  n0 = sel(sp, n0, n1);
  EQ(a[0], hash(G_X0, {e}));
  W bh = nw(w.bh), nx = hash(G_X1, {fp, e, en, bh}), h = hash(G_NODE, {n0, n0, n1, n1});
  out(0, cu(T_TREE));
  out(TR_START, fp);
  out(TR_NEXT, nx);
  out(TR_R0, R);
  out(TR_DEP, a[2]);
  out(TR_BITS, a[3]);
  out(TR_X, sel(db[0], n0, h));
  out(TR_Y, db[0] * n1);
  out(TR_FULL, one());
}
static void sTJoin(const Sw& p) {
  auto& w = wv<WTJoin>(p);
  ar(1, -1);
  sets_free(Z0);
  W f1 = f(1), s = bitv(w.sw), pi = nw(w.pi), db[5];
  TIE(0, 0, cu(T_TREE));
  EQH(1, 0, cm(f1, fu(T_TREE)));
  out(0, cu(T_TREE));
  for (int i = TR_E; i <= TR_DEP; i++) {
    W x = H(0, i);
    MUST(f1, x, H(1, i));
    if (i < TR_DEP) out(i, x);
  }
  W d = H(0, TR_DEP) - one();
  BITS(d, 5, db);
  RNG(pi, 32);
  TIE(0, TR_BITS, dbl(pi, s));
  W bits1 = H(1, TR_BITS);
  MUST(f1, dbl(pi, one() - s), bits1);
  W x0 = H(0, TR_X), z = cm(one() - f1, zemp(0)), x1 = H(1, TR_X) + z, y0 = H(0, TR_Y), y1 = H(1, TR_Y) + z,
    tx = s * (x1 - x0), ty = s * (y1 - y0), h = hash(G_NODE, {x0 + tx, y0 + ty, x1 - tx, y1 - ty});
  out(TR_DEP, d);
  out(TR_BITS, pi);
  out(TR_X, sel(db[0], x0 + tx, h));
  out(TR_Y, db[0] * (x1 - tx));
  W u = H(0, TR_FULL);
  out(TR_FULL, u * H(1, TR_FULL));
}
static void sPair(const Sw& p) {
  ar(1, 1);
  sets_free(Z0);
  W e = H(0, TR_E), m = H(0, TR_NEXT);
  for (int J = 0; J < 2; J++) {
    TIE(J, 0, cu(T_TREE));
    TIE(J, TR_DEP, Z0);
    out(PR_R + 2 * J, H(J, TR_R0));
    out(PR_R + 2 * J + 1, H(J, TR_X));
  }
  TIE(1, TR_E, e + one());
  TIE(1, TR_START, m);
  out(0, cu(T_PAIR));
  out(TR_E, e);
  out(TR_START, H(0, TR_START));
  out(TR_NEXT, H(1, TR_NEXT));
  out(PR_MID, m);
  W u = H(0, TR_FULL);
  out(TR_FULL, u * H(1, TR_FULL));
}
// walk down at most D quaternary levels from rt to leaf; cls: the side bits are the classes of x+R+j, all nonzero
static void path(const WPath& w, int D, W rt, W leaf, bool cls, W x, W R) {
  W pa = one();
  for (int k = 0; k < D; k++) {
    W a = bitv(w.a[k]), c[4], b[2];
    if (cls && k) MUST(a, pa, a);
    pa = a;
    for (int i = 0; i < 4; i++) c[i] = nw(w.c[k][i]);
    for (int i = 0; i < 2; i++) {
      b[i] = bitv(w.b[2 * k + i]);
      if (cls) {
        W s = nw(w.s[2 * k + i]), z = cma(b[i], fu(4), one()), y = ca(x + R, fu(2 * k + i));
        MUST(s * s, y, z);
      }
    }
    IFEQ(a, hash(G_NODE, c, 4), rt);
    W l = sel(b[1], c[1], c[0]), r = sel(b[1], c[3], c[2]);
    l = sel(b[0], r, l);
    rt = sel(a, l, rt);
  }
  EQ(rt, leaf);
}
// root of the fixed-depth chunk tree over a leaf (CD permutations)
static W pathup(const WPath& w, W x) {
  for (int k = CD - 1; k >= 0; k--) {
    W c[4], b0 = bitv(w.b[2 * k]), b1 = bitv(w.b[2 * k + 1]);
    for (int i = 0; i < 4; i++) c[i] = nw(w.c[k][i]);
    W l = sel(b1, c[1], c[0]), r = sel(b1, c[3], c[2]), d = x - l;
    MUST(b0, r - l, d);
    x = hash(G_NODE, c, 4);
  }
  return x;
}
static W epo(W e, W* b) {
  F q = can(e.v());
  b[0] = bit(q.l[0] & 1);
  b[1] = bit(q.l[0] >> 1 & 1);
  W t = e - dbl(b[1], b[0]);
  RNG(cm(t, inv(fu(4))), 18);
  return t;
}  // e = t + 2b1 + b0, 4 | t
static void sSeg(const Sw& p, int n) {
  auto& w = wv<WSeg>(p);
  ar(-1, 1);
  sets_free(one());
  W f0 = f(0), e = H(1, TR_E), st = H(1, TR_START), nx = H(1, TR_NEXT), b[2], s[5], t[5], o[4];
  EQH(0, 0, cm(f0, fu(T_SEG)));
  TIE(1, 0, cu(n > 1 ? T_PAIR : T_TREE));
  if (n < 2) TIE(1, TR_DEP, Z0);
  MUST(f0, e, H(0, SG_E1));
  MUST(f0, st, H(0, SG_NEXT));
  epo(e, b);
  if (n > 1) EQ(b[0], Z0);
  o[3] = b[0] * b[1];
  o[2] = b[1] - o[3];
  o[1] = b[0] - o[3];
  o[0] = one() - b[0] - o[2];
  for (int i = 0; i < 5; i++) t[i] = s[i] = H(0, SG_S + i);
  t[4] = s[4] = cma(one() - f0, tagF(TAGS[G_CH]), s[4]);
  perm5(t);
  W g = f0 * o[0];
  for (int i = 0; i < 5; i++) s[i] = sel(g, t[i], s[i]);
  for (int j = 0; j < n; j++) {
    W x = nw(w.x[j]), nm = nameh(j), R = H(1, n > 1 ? PR_R + 2 * j : TR_R0);
    path(w.p[j], n > 1 ? PD2 : PD1, H(1, n > 1 ? PR_R + 2 * j + 1 : TR_X), nm, 1, x, R);
    NZ_(one(), opnh(j, x));
    for (int i = 0; i < 4; i += n) s[i + j] = s[i + j] + o[i] * x;
  }
  W nf = one() - f0;
  out(0, cu(T_SEG));
  out(SG_START, hadd(0, SG_START, nf * st));
  out(SG_E0, hadd(0, SG_E0, nf * e));
  out(SG_E1, ca(e, fu(n)));
  out(SG_NEXT, nx);
  for (int i = 0; i < 5; i++) out(SG_S + i, s[i]);
  out(SG_MID, hadd(0, SG_MID, nf * (n > 1 ? H(1, PR_MID) : nx)));
}
// absorb nf_j for e<=j<min(te,base+4n) into s; done: the digest equals tch
#ifdef STAMPRULE
static void bindc(int n, W cmt, W mk, W e0, W e, W* s, W tch, W te, W anc, bool pg = 0) {
  W b[2], base = epo(e, b), L = Z0, S = Z0, t[4 * 32 + 4], u[3], dg = Z0;
  u64 l = lo64((te - base).v());
  u[2] = one() - b[0] * b[1];
  u[1] = one() - b[1];
  u[0] = u[1] - b[0] + one() - u[2];
  W dn = bit(l <= 4u * n);
#else
static void bindc(int n, W cmt, W mk, W e0, W e, W* s, W tch, W te, W anc) {
  W b[2], base = epo(e, b), L = Z0, S = Z0, t[4 * 32 + 4], u[3], dg = Z0;
  u64 l = lo64((te - base).v());
  u[2] = one() - b[0] * b[1];
  u[1] = one() - b[1];
  u[0] = u[1] - b[0] + one() - u[2];
  W dn = bit(l <= 4u * n);
#endif
  for (int k = 0; k < 4 * n; k++) {
    t[k] = k ? bit(k < l) : one();
    L = L + t[k];
    S = S + L;
  }
  t[4 * n] = Z0;
  W S2 = S + S;
  MUST(L, cu(8 * n + 1) - L, S2);
  IFEQ(dn, base + L, te);
  W nt = one() - t[4 * n - 1];
  MUST(one() - dn, nt, Z0);
  for (int g = 0; g < n; g++) {
    W x[2] = {mk, ca(base, fu(4 * g))}, y[4];
    hash(G_NF, x, 2, y);
    for (int i = 0; i < 4; i++) {
      W m = t[4 * g + i];
      if (!g && i < 3) m = i ? m * u[i] : u[0];
      s[i] = s[i] + m * y[i];
    }
    perm5(s);
    dg = dg + (t[4 * g] - t[4 * g + 4]) * s[0];
  }
  IFEQ(dn, dg, tch);
#ifdef STAMPRULE
  W nd = one() - dn;
  out(0, cu(T_NOTE));
  out(NO_CM, cmt);
  out(NO_MK, mk);
  out(NO_E0, e0);
  out(NO_E, base + L);
  out(NO_ANC, anc);
  out(NO_OK, dn);
  out(NO_TCH, nd * tch);
  out(NO_TE, nd * te);
  for (int i = 0; i < 5; i++) out(NO_S + i, nd * s[i]);
  if (pg) RNG(base + L - e - one(), 16);
}
#else
  W nd = one() - dn;
  out(0, cu(T_NOTE));
  out(NO_CM, cmt);
  out(NO_MK, mk);
  out(NO_E0, e0);
  out(NO_E, base + L);
  out(NO_ANC, anc);
  out(NO_OK, dn);
  out(NO_TCH, nd * tch);
  out(NO_TE, nd * te);
  for (int i = 0; i < 5; i++) out(NO_S + i, nd * s[i]);
}
#endif
static W segd(int J) {
  W t[5];
  for (int i = 0; i < 5; i++) t[i] = H(J, SG_S + i);
  perm5(t);
  return t[0];
}
static void sOld(const Sw& p) {
  auto& w = wv<WOld>(p);
  ar(1, 1);
  sets_free(one());
  W e = H(1, TR_E), c = nw(w.cm), mk = nw(w.mk), s[5] = {Z0, Z0, Z0, Z0, cst(tagF(TAGS[G_CH]))};
  TIE(0, 0, cu(T_SEG));
  TIE(1, 0, cu(T_TREE));
  TIE(1, TR_DEP, Z0);
  TIE(0, SG_E0, e);
  TIE(0, SG_MID, H(1, TR_NEXT));
  W nm = nameh(0);
  path(w.p, PDO, H(1, TR_X), nm, 0, Z0, Z0);
  EQ(opnh(0, c), Z0);
  W tc = segd(0), te = H(0, SG_E1);
  bindc(GO, c, mk, e, e, s, tc, te, H(0, SG_NEXT));
}
// inclusion by chunk: name -> chunk tree r -> bh=H(block hash,r) -> T_e0 = the segment's first T; no public object is
// read
static void sInit(const Sw& p) {
  auto& w = wv<WOld>(p);
  ar(1, 0);
  sets_free(one());
  W e = H(0, SG_E0), c = nw(w.cm), mk = nw(w.mk), k = nw(w.bk), sc = nw(w.sc),
    s[5] = {Z0, Z0, Z0, Z0, cst(tagF(TAGS[G_CH]))};
  TIE(0, 0, cu(T_SEG));
  W nm = nameh(0), r = pathup(w.p, nm), bh = hash(G_LEAF, {k, r});
  TIE(0, SG_MID, hash(G_X1, {H(0, SG_START), e, sc, bh}));
  EQ(opnh(0, c), Z0);
  W tc = segd(0), te = H(0, SG_E1);
  bindc(GI, c, mk, e, e, s, tc, te, H(0, SG_NEXT));
}
static void sBind(const Sw& p) {
  ar(1, -1);
  sets_free(Z0);
  W f1 = f(1), nf = one() - f1, e = H(0, NO_E), an = H(0, NO_ANC), s[5];
  TIE(0, 0, cu(T_NOTE));
  EQH(1, 0, cm(f1, fu(T_SEG)));
  TIE(0, NO_OK, f1);
  MUST(f1, e, H(1, SG_E0));
  MUST(f1, an, H(1, SG_START));
#ifdef STAMPRULE
  for (int i = 0; i < 5; i++) s[i] = H(0, NO_S + i);
  s[4] = cma(f1, tagF(TAGS[G_CH]), s[4]);
  W tc = f1 * segd(1);
  tc = tc + H(0, NO_TCH);
  W te = H(0, NO_TE);
  te = te + H(1, SG_E1);
  an = an - H(1, SG_START);
  an = an + H(1, SG_NEXT);
  W c = H(0, NO_CM), mk = H(0, NO_MK);
  bindc(GB, c, mk, H(0, NO_E0), e, s, tc, te, an, 1);
}  // words TCH,TE,S are 0 when ok=1 (bindc is the only producer)
#else
  for (int i = 0; i < 5; i++) s[i] = H(0, NO_S + i);
  s[4] = cma(f1, tagF(TAGS[G_CH]), s[4]);
  W tc = f1 * segd(1);
  tc = tc + H(0, NO_TCH);
  W te = H(0, NO_TE);
  te = te + H(1, SG_E1);
  an = an - H(1, SG_START);
  an = an + H(1, SG_NEXT);
  W c = H(0, NO_CM), mk = H(0, NO_MK);
  bindc(GB, c, mk, H(0, NO_E0), e, s, tc, te, an);
}  // words TCH,TE,S are 0 when ok=1 (bindc is the only producer)
#endif
static bool step_sync(const Sw& p) {
  switch (p.id) {
    case S_INGEST: sIngest(p); break;
    case S_ROUTE: sRoute(p, 0); break;
    case S_STORE: sRoute(p, 1); break;
    case S_TJOIN: sTJoin(p); break;
    case S_PAIR: sPair(p); break;
    case S_SEG1: sSeg(p, 1); break;
    case S_SEG2: sSeg(p, 2); break;
    case S_OLD: sOld(p); break;
    case S_NINIT: sInit(p); break;
    case S_BIND: sBind(p); break;
    default: return 0;
  }
  return 1;
}
