// gap-file steps: Ext3/Ext2 [NOTE] (local), Seg3/Seg2 [SEG] (service), Init SEG; Bind as in steps_sync.h. Only Init
// names a column.
static W hasht(const char* t, W a, W b, W c, W d) {
  W s[5] = {a, b, c, d, cst(tagF(t))};
  perm5(s, 1);
  return s[0];
}
// a wire in [0,2^253): n6 64-bit pieces, n4 16-bit pieces, single bits
static W big(const F& y, int n6, int n4, const F& hk) {
  F c = can(y), r = y, q[253], wt[253], u = F1;
  int n = 0, o = 0, l[253];
  for (; o < 253; n++) {
    l[n] = n < n6 ? 64 : n < n6 + n4 ? 16 : 1;
    q[n] = fu(l[n] > 63 ? c.l[n] : c.l[o >> 6] >> (o & 63) & ((1ULL << l[n]) - 1));
    wt[n] = u;
    r -= q[n] * u;
    u *= fpow(fu(2), l[n]);
    o += l[n];
  }
  u64 h = lo64(hk);
  if (h && h <= n) q[h - 1] += r * inv(wt[h - 1]);
  W s = Z0;
  for (int i = 0; i < n; i++) {
    W x = l[i] > 1 ? nw(q[i]) : bitv(q[i]);
    if (l[i] > 1) RNG(x, l[i]);
    s = cma(x, wt[i], s);
  }
  return s;
}
// leaf and path; lo, hi = two neighbours in the leaf; returns the root
static W gtree(const WRd& w, int D, W& lo, W& hi) {
  W v[4], s1 = bitv(w.s[0]), s2 = bitv(w.s[1]);
  MUST(s1, s2, Z0);
  for (int i = 0; i < 4; i++) v[i] = nw(w.v[i]);
  W t = s1 * (v[1] - v[0]), u = s2 * (v[2] - v[0]);
  lo = v[0] + t + u;
  t = s1 * (v[2] - v[1]);
  u = s2 * (v[3] - v[1]);
  hi = v[1] + t + u;
  W x = hasht(TG_GAP, v[0], v[1], v[2], v[3]);
  for (int k = 0; k < D; k++) {
    W a = bitv(w.a[k]), c[4], b0 = bitv(w.b[2 * k]), b1 = bitv(w.b[2 * k + 1]);
    for (int i = 0; i < 4; i++) c[i] = nw(w.c[k][i]);
    W l = sel(b1, c[1], c[0]), r = sel(b1, c[3], c[2]);
    l = sel(b0, r, l);
    IFEQ(a, l, x);
    x = sel(a, hash(G_NODE, c, 4), x);
  }
  return x;
}
// g=1: lo<x<hi in the file with root rt, T and j tick
static W gread(const WRd& w, int D, int i, W g, W x, W& T, W& j, W& lo) {
  W hi, rt = gtree(w, D, lo, hi), d[2] = {x - lo - one(), hi - x - one()};
  for (int k = 0; k < 2; k++) {
    W y = big(g.v() * d[k].v(), i < 2 ? 2 : 1, i < 2 ? 7 : 8, w.hk[k]);
    MUST(g, d[k], y);
  }
  W l = nw(w.lh);
  T = sel(g, hasht(TG_FIL, T, j, rt, l), T);
  j = j + g;
  return rt;
}
static W epo2(W e, W* b, const F* h) {
  F q = can(e.v());
  b[0] = bitv(fu(q.l[0] & 1) + h[0]);
  b[1] = bitv(fu(q.l[0] >> 1 & 1) + h[1]);
  W t = e - dbl(b[1], b[0]);
  RNG(cm(t, inv(fu(4))), 18);
  return t;
}
static void sExt(const Sw& p, int n, int D) {
  auto& w = wv<WExt>(p);
  ar(-1, 0);
  sets_prod(Z0, Z0);
  W f0 = f(0), nf = one() - f0, c = nw(w.cm), mk = nw(w.mk), e = nw(w.e), T = nw(w.T), b[2], y[8], u[4], x[3], rt[3],
    lo, g = f0, j = e;
  TIE(0, 0, cm(f0, fu(T_NOTE)));
  TIE(0, NO_OK, f0);
  TIE(0, NO_CM, f0 * c);
  TIE(0, NO_MK, f0 * mk);
  W fe = f0 * e;
  TIE(0, NO_E, fe);
  TIE(0, NO_ANC, f0 * T);
  W t = epo2(e, b, w.hb), i0[2] = {mk, t}, i1[2] = {mk, ca(t, fu(4))};
  hash(G_NF, i0, 2, y);
  hash(G_NF, i1, 2, y + 4);
  for (int i = 0; i <= n; i++) u[i] = sel(b[1], y[i + 2], y[i]);
  for (int i = 0; i < n; i++) x[i] = sel(b[0], u[i + 1], u[i]);
  for (int i = 0; i < n; i++) {
    if (i) {
      W h = bitv(w.r[i].g);
      if (i > 1) MUST(h, g, h);
      else MUST(nf, one() - h, Z0);
      g = h;
    }
    W z = i ? sel(f0, x[i], x[i - 1]) : x[0];
    rt[i] = gread(w.r[i], D, i, g, z, T, j, lo);
    if (!i) IFEQ(nf, lo, c);
    if (i == 1) IFEQ(nf, rt[0], rt[1]);
  }  // no child: slot 0 shows cm in the file of e, slot 1 reads that file
  out(0, cu(T_NOTE));
  out(NO_CM, c);
  out(NO_MK, mk);
  out(NO_E0, H(0, NO_E0) + e - fe);
  out(NO_E, j);
  out(NO_ANC, T);
  out(NO_OK, one());
}
static void sSegN(const Sw& p, int n, int D) {
  auto& w = wv<WExt>(p);
  ar(-1, 0);
  sets_prod(Z0, Z0);
  W f0 = f(0), nf = one() - f0, e = nw(w.e), T = nw(w.T), b[2], o[4], s[5], t[5], x[3], g[3] = {one(), Z0, Z0}, j = e,
    lo, fe = f0 * e, fT = f0 * T;
  TIE(0, 0, cm(f0, fu(T_SEG)));
  TIE(0, SG_E1, fe);
  TIE(0, SG_NEXT, fT);
  out(0, cu(T_SEG));
  out(SG_START, H(0, SG_START) + T - fT);
  out(SG_E0, H(0, SG_E0) + e - fe);
  epo2(e, b, w.hb);
  o[3] = b[0] * b[1];
  o[2] = b[1] - o[3];
  o[1] = b[0] - o[3];
  o[0] = one() - b[0] - o[2];
  for (int i = 0; i < n; i++) {
    x[i] = nw(w.r[i].x);
    if (i) g[i] = bitv(w.r[i].g);
    if (i > 1) MUST(g[i], g[i - 1], g[i]);
    gread(w.r[i], D, i, g[i], x[i], T, j, lo);
    if (i) x[i] = g[i] * x[i];
    else out(SG_MID, hadd(0, SG_MID, nf * T));
  }
  for (int k = 0; k < 5; k++) s[k] = k < 4 ? H(0, SG_S + k) : cma(nf, tagF(TAGS[G_CH]), H(0, SG_S + 4));
  for (int i = 0; i < n; i++)
    for (int k = 1; k + i < 4; k++) s[k + i] = s[k + i] + o[k] * x[i];
  memcpy(t, s, sizeof s);
  perm5(t);
  W P = f0 * o[0];
  for (int i = 1; i < n; i++) P = P + o[4 - i] * g[i];
  for (int k = 0; k < 5; k++) s[k] = sel(P, t[k], s[k]);
  for (int i = 0; i < n; i++)
    for (int k = 4 - i; k < 5; k++) s[k + i - 4] = s[k + i - 4] + o[k & 3] * x[i];
  out(SG_E1, j);
  out(SG_NEXT, T);
  for (int k = 0; k < 5; k++) out(SG_S + k, s[k]);
}
// service clients show cm by its streamed chunk: the 4th word of T is H_leaf(list hash, r)
static void sInitN(const Sw& p) {
  auto& w = wv<WOld>(p);
  ar(1, 0);
  if (NMQ) sets_free(one());
  else sets_prod(Z0, Z0);
  W e = H(0, SG_E0), c = nw(w.cm), mk = nw(w.mk), k = nw(w.bk), sc = nw(w.sc),
    s[5] = {Z0, Z0, Z0, Z0, cst(tagF(TAGS[G_CH]))};
  TIE(0, 0, cu(T_SEG));
  W nm = NMQ ? nameh(0) : c, r = pathup(w.p, nm), bh = hash(G_LEAF, {k, r});
  TIE(0, SG_MID, hasht(TG_FIL, H(0, SG_START), e, sc, bh));
  if (NMQ) EQ(opnh(0, c), Z0);
  W tc = segd(0), te = H(0, SG_E1);
  bindc(GI, c, mk, e, e, s, tc, te, H(0, SG_NEXT));
}
static bool step_gaps(const Sw& p) {
  switch (p.id) {
    case S_EXT3: sExt(p, 3, DA); break;
    case S_EXT2: sExt(p, 2, DB); break;
    case S_SEG3: sSegN(p, 3, DA); break;
    case S_SEG2: sSegN(p, 2, DB); break;
    case S_NINIT: sInitN(p); break;
    case S_BIND: sBind(p); break;
    default: return 0;
  }
  return 1;
}
