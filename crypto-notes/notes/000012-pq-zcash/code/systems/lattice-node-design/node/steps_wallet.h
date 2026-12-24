// wallet, stretch and stamp steps
static void money_(int l, W v) {
  rng_(l, v, 64);
  rng_(l, cu(MAXM) - v, 64);
}
#define MONEY(v) money_(__LINE__, v)
static W XP_, XE_, XB_[2];
static void expiry(const F& x, const F* h) {
  XP_ = nw(x);
  if (!h) return;
  u64 v = lo64(x);
  W r = nw(fu(v & (EL - 1)) + h[0]); /* h = 0 for an honest prover */
  RNG(r, LGE);
  XE_ = cm(XP_ - r, inv(fu(EL)));
  XB_[0] = bitv(fu(v >> LGE & 1) + h[1]);
  XB_[1] = bitv(fu(v >> LGE >> 1 & 1) + h[2]);
  RNG(cm(XE_ - dbl(XB_[1], XB_[0]), inv(fu(4))), 18);
}  // version expiry x, index e=x>>LGE<2^20
static W dg(W a, W x, W y) { return hash(G_DG, {a, x, y, XP_}); }
static W gspend(const WSp& s, W e0, W& cmo, W& mko) {
  W rcm = nw(s.rcm), nk = nw(s.nk), ak = nw(s.ak), v = nw(s.v), dl = nw(s.dl), g[4], h[4];
  W bl = nw(s.bl);
  cmo = hash(G_CM, {rcm, hash(G_PK, {hash(G_OW, {ak, nk}), bl}), v, nw(s.psi)});
  mko = hash(G_MK, {rcm + bl, nk, cmo, e0});
  NZ_(one(), ak);
  MONEY(v);
  W b0 = XB_[0], b1 = XB_[1], q = XE_ - dbl(b1, b0);
  RNG(dl - XP_, LGD);
  W i0[2] = {mko, q}, i1[2] = {mko, ca(q, fu(4))};
  hash(G_NF, i0, 2, g);
  hash(G_NF, i1, 2, h);
  W u0 = sel(b1, g[2], g[0]), u1 = sel(b1, g[3], g[1]), u2 = sel(b1, h[0], g[2]), x = sel(b0, u1, u0),
    y = sel(b0, u2, u1);
  NZ_(one(), x * y);
  return dg(hash(G_ACT, {hash(G_TH, {nw(s.th0), dl}), mko, ak, v}), x, y);
}
static W gout_(const WOu& o) {
  W v = nw(o.v), au = nw(o.au), th = nw(o.th), pad = hash(G_PAD, {th, au}),
    c = hash(G_CM, {nw(o.rcm), nw(o.pk), v, pad});
  MONEY(v);
  NZ_(one(), c * pad);
  return dg(hash(G_OU, {th, c, au, v}), c, pad);
}
static W gfee(const WFe& f) {
  W rcm = nw(f.rcm), pk = nw(f.pk), cap = nw(f.cap), w = nw(f.w), fee = nw(f.fee), dl = nw(f.dl);
  RNG(dl - XP_, LGD);
  RNG(fee, 64);
  RNG(cap - fee, 64);
  RNG(w - cap, 64);
  RNG(cu(MAXM) - w, 64);
  W a = hash(G_FS, {nw(f.th), hash(G_FO, {rcm, pk, cap, dl}), nw(f.au), w}), c = hash(G_CM, {rcm, pk, w - fee, a});
  NZ_(one(), c);
  return hash(G_FEE, {a, fee, c, XP_});
}
// optional ACTS child in slot 0; each root word keeps the child's, takes one new root, or is 0
static void place(const WAct& w, W* n, int use, W anc) {
  TIE(0, 0, cm(f(0), fu(T_ACTS)));
  W a = H(0, AC_ANC);
  MUST(a, a - anc, Z0);
  out(0, cu(T_ACTS));
  out(AC_ANC, anc);
  for (int i = 0; i < 6; i++) {
    W s = Z0, r = Z0;
    n[0] = H(0, AC_R + i);
    for (int k = 0; k < 6; k++)
      if (use >> k & 1) {
        W b = bitv(w.pl[i][k]);
        s = s + b;
        r = r + b * n[k];
      }
    MUST(s, s, s);
    out(AC_R + i, r);
  }
}
static W BK_[8];
static W blkanc(const F* b) {
  for (int i = 0; i < 8; i++) BK_[i] = nw(b[i]);
  W a = hash(G_EP, BK_, 8);
  NZ_(one(), a);
  return a;
}  // block tick (prev,k,T_(k-1),T_(k-2),r_(k-1),r_k,r_(k+1),cb), k closed indices
// one spend. Child J present: a synced NOTE (NO_E = first index not excluded). Absent: the note is in column h of S3, a
// chunk of index e0>=e-1 under r_e0; same=1: in the chunk of the other spend
static W gin(const WSp& s, const WNew& n, int J, int h, int D, W same, W& e0) {
  W f1 = f(J), g = one() - f1, u = g - same, r[3], x = Z0, rt = Z0, c, k;
  for (int i = 0; i < 3; i++) {
    r[i] = bitv(n.r[i]);
    x = x + r[i];
    rt = rt + r[i] * BK_[4 + i];
  }
  EQ(x, u);
  W en = u * BK_[1] + r[2] - r[0];
  if (h && NMQ) en = en + same * e0;
  e0 = H(J, NO_E0) + en;
  W d = gspend(s, e0, c, k), he = H(J, NO_E), b = f1 * BK_[1] - he;
  TIE(J, 0, cm(f1, fu(T_NOTE)));
  TIE(J, NO_OK, f1);
  TIE(J, NO_CM, f1 * c);
  TIE(J, NO_MK, f1 * k);
  MUST(b, b, b);
  TIE(J, NO_ANC, f1 * sel(b, BK_[3], BK_[2]));
  RNG(XE_ - e0, 20);
  RNG(H(J, NO_E) + en + one() - XE_, 20);
#ifdef VALTREE
  if (CD <= D) MUST(u, pathup(n.p, u * c), rt);
  else EQ(u, Z0);
  return d;
#endif
  if (CD <= D) MUST(u, pathup(n.p, u * nameh(h)), rt);
  else EQ(u, Z0);
  MUST(u, opnh(h, c), Z0);
  if (h) MUST(same, opn3lo(), Z0);
  return d;
}
#ifdef STAMPRULE
static void sAct1(const Sw& p) {
  auto& w = wv<WAct>(p);
  ar(-1, -1);
  expiry(w.x, w.hx);
  if (NMQ) sets_free(one() - f(1));
  else sets_prod(Z0, Z0);
  W n[6], a = blkanc(w.bk), e;
  n[1] = gin(w.s, w.n[0], 1, 0, PA1, Z0, e);
  n[2] = gout_(w.o[0]);
  n[3] = gout_(w.o[1]);
  n[5] = gfee(w.f);
  place(w, n, 47, a);
  W s = stw();
  RNG(s, 6);
  RNG(sgap(s, 0, f(0)), 16);
}
#else
static void sAct1(const Sw& p) {
  auto& w = wv<WAct>(p);
  ar(-1, -1);
  expiry(w.x, w.hx);
  if (NMQ) sets_free(one() - f(1));
  else sets_prod(Z0, Z0);
  W n[6], a = blkanc(w.bk), e;
  n[1] = gin(w.s, w.n[0], 1, 0, PA1, Z0, e);
  n[2] = gout_(w.o[0]);
  n[3] = gout_(w.o[1]);
  n[5] = gfee(w.f);
  place(w, n, 47, a);
}
#endif
static void sAct2(const Sw& p) {
  auto& w = wv<WAct>(p);
  ar(-1, -1);
  expiry(w.x, w.hx);
  if (NMQ) sets_free(one() - f(0) * f(1));
  else sets_prod(Z0, Z0);
  W a = blkanc(w.bk), e, sm = Z0;
  if (NMQ) {
    sm = bitv(w.pl[0][0]);
    MUST(sm, f(0), Z0);
  }
  out(0, cu(T_ACTS));
  out(AC_ANC, a);
  out(AC_R, gin(w.s, w.n[0], 0, 0, PA1, Z0, e));
  out(AC_R + 1, gin(w.s2, w.n[1], 1, 1, PA2, sm, e));
  if (A2O) {
    W o = gout_(w.o[0]);
    out(AC_R + 2, o * bitv(w.pl[0][1]));
  }
}
#ifdef STAMPRULE
static void sActOut(const Sw& p) {
  auto& w = wv<WAct>(p);
  ar(-1, 0);
  expiry(w.x, 0);
  W n[6];
  for (int i = 0; i < 3; i++) n[2 + i] = gout_(w.o[i]);
  n[5] = gfee(w.f);
  place(w, n, 61, nw(w.prev));
  sets_prod(Z0, Z0);
  W s = stw();
  RNG(s, 6);
  RNG(sgap(s, 0, f(0)), 16);
}
#else
static void sActOut(const Sw& p) {
  auto& w = wv<WAct>(p);
  ar(-1, 0);
  expiry(w.x, 0);
  W n[6];
  for (int i = 0; i < 3; i++) n[2 + i] = gout_(w.o[i]);
  n[5] = gfee(w.f);
  place(w, n, 61, nw(w.prev));
  sets_prod(Z0, Z0);
}
#endif
static void copyh(int from = 0) {
  for (int i = from; i < 16; i++) out(i, H(0, i));
}
#ifdef STAMPRULE
static void sId(const Sw& p) {
  ar(1, 0);
  copyh();
  sets_prod(one(), Z0);
  W s = stw(), k = bitv(fu(H(0, 0).v() == fu(T_STAMP)) + wv<WGen>(p).k);
  MUST(k, hsub(0, 0, cu(T_STAMP)), Z0);
  W over = s - cu(60);
  RNG((one() - k) * over, 2);
  RNG(s, 32);
  RNG(sgap(s, 0, one()), 32);
}
static void sDrop(const Sw& p) {
  ar(1, 0);
  copyh();
  W x = hsub(0, 0, cu(T_TREE));
  for (int t = T_SEG; t < T_OK; t++) x = x * hsub(0, 0, cu(t));
  MUST(x, hsub(0, 0, cu(T_OK)), Z0);
  sets_prod(Z0, Z0);
  W s = stw();
  RNG(s - cu(60), 2);
  RNG(sgap(s, 0, one()), 16);
}
static void sStretchExt(const Sw& p) {
  auto& w = wv<WStretch>(p);
  ar(-1, 0);
  W f0 = f(0), s0 = nw(w.start), s = (one() - f0) * s0, c = s + H(0, SP_END), r[6], fl[6], ln = H(0, 3);
  TIE(0, 0, cm(f0, fu(T_STRETCH)));
  for (int i = 0; i < 6; i++) {
    for (int j = 0; j < SPT; j++) {
      W x[8] = {c}, g = bitv(w.fl[SPT * i + j]);
      for (int k = 1; k < 8; k++) x[k] = nw(w.b[SPT * i + j][k]);
      c = sel(g, hash(G_EP, x, 8), c);
      if (!j) fl[i] = g;
      ln = ln + g;
    }
    r[i] = c;
  }  // up to SPT blocks a member
  out(0, cu(T_STRETCH));
  out(SP_START, s + H(0, SP_START));
  out(SP_END, c);
  sets_prod(f0, Z0, r, fl, 6);
  EQ(fl[0], one());
  RNG(ln, 16);
  out(3, ln);
}
static void sStretchJoin(const Sw& p) {
  ar(1, 1);
  TIE(0, 0, cu(T_STRETCH));
  TIE(1, 0, cu(T_STRETCH));
  TIE(1, SP_START, H(0, SP_END));
  out(0, cu(T_STRETCH));
  out(SP_START, H(0, SP_START));
  out(SP_END, H(1, SP_END));
  auto& w = wv<WGen>(p);
  W r[2] = {H(0, SP_END), H(1, SP_END)}, b[4];
  for (int i = 0; i < 4; i++) b[i] = bitv(w.fl[i]);
  sets_prod(b[0], b[1], r, b + 2, 2);
  W u = H(0, 3), v = H(1, 3);
  RNG(u - one(), 16);
  RNG(v - one(), 16);
  RNG(u + v, 16);
  out(3, u + v);
}  // members may be thinned to the ends
#else
static void sId(const Sw& p) {
  ar(1, 0);
  copyh();
  sets_prod(one(), Z0);
}
static void sDrop(const Sw& p) {
  ar(1, 0);
  copyh();
  W x = hsub(0, 0, cu(T_TREE));
  for (int t = T_SEG; t < T_OK; t++) x = x * hsub(0, 0, cu(t));
  MUST(x, hsub(0, 0, cu(T_OK)), Z0);
  sets_prod(Z0, Z0);
}
static void sStretchExt(const Sw& p) {
  auto& w = wv<WStretch>(p);
  ar(-1, 0);
  W f0 = f(0), s0 = nw(w.start), s = (one() - f0) * s0, c = s + H(0, SP_END), r[6], fl[6];
  TIE(0, 0, cm(f0, fu(T_STRETCH)));
  for (int i = 0; i < 6; i++) {
    for (int j = 0; j < SPT; j++) {
      W x[8] = {c}, g = bitv(w.fl[SPT * i + j]);
      for (int k = 1; k < 8; k++) x[k] = nw(w.b[SPT * i + j][k]);
      c = sel(g, hash(G_EP, x, 8), c);
      if (!j) fl[i] = g;
    }
    r[i] = c;
  }  // up to SPT blocks a member
  out(0, cu(T_STRETCH));
  out(SP_START, s + H(0, SP_START));
  out(SP_END, c);
  sets_prod(f0, Z0, r, fl, 6);
}
static void sStretchJoin(const Sw& p) {
  ar(1, 1);
  TIE(0, 0, cu(T_STRETCH));
  TIE(1, 0, cu(T_STRETCH));
  TIE(1, SP_START, H(0, SP_END));
  out(0, cu(T_STRETCH));
  out(SP_START, H(0, SP_START));
  out(SP_END, H(1, SP_END));
  auto& w = wv<WGen>(p);
  W r[2] = {H(0, SP_END), H(1, SP_END)}, b[4];
  for (int i = 0; i < 4; i++) b[i] = bitv(w.fl[i]);
  sets_prod(b[0], b[1], r, b + 2, 2);
}  // members may be thinned to the ends
#endif
static W isst_(int l, W g, const F& h) {
  W k = bitv(fu(H(0, 0).v() == fu(T_STAMP)) + h);
  must_(l, k, one() - g, Z0);
  must_(l, Z0, Z0, hsub(0, 0, cma(g, fu(T_ACTS), cm(k, fu(T_STAMP - T_ACTS)))));
  unl(0, one() - k);
  return k;
}  // child 0 is ACTS or STAMP if g=1; returns [STAMP]
#ifdef STAMPRULE
static void sLift(const Sw& p) {
  ar(1, 1);
  TIE(1, 0, cu(T_STRETCH));
  W k = isst_(__LINE__, one(), wv<WGen>(p).k), a = H(0, 1), e = H(1, SP_END), off = a - H(1, SP_START);
  MUST(a * opn(2, a), off, Z0);
  NZ_(one(), e);
  out(0, H(0, 0));
  out(1, e);
  for (int i = 0; i < 6; i++) out(AC_R + i, H(0, AC_R + i));
  sets_prod(k, Z0);
  W s = stw();
  RNG((one() - k) * s, 6);
  RNG(s, 32);
  RNG(sgap(s, 0, one()), 32);
}
#else
static void sLift(const Sw& p) {
  ar(1, 1);
  TIE(1, 0, cu(T_STRETCH));
  W k = isst_(__LINE__, one(), wv<WGen>(p).k), a = H(0, 1), e = H(1, SP_END), off = a - H(1, SP_START);
  MUST(a * opn(2, a), off, Z0);
  NZ_(one(), e);
  out(0, H(0, 0));
  out(1, e);
  for (int i = 0; i < 6; i++) out(AC_R + i, H(0, AC_R + i));
  sets_prod(k, Z0);
}
#endif
static W anc2_(int l, const F& x) {
  W a = nw(x);
  for (int J = 0; J < 2; J++) {
    W h = H(J, 1);
    must_(l, h, h - a, Z0);
  }
  return a;
}
static void stamp(W a) {
  out(0, cu(T_STAMP));
  out(ST_ANC, a);
}
#ifdef STAMPRULE
static void sFlush(const Sw& p) {
  auto& w = wv<WGen>(p);
  ar(-1, -1);
  expiry(w.ex, 0);
  W f1 = f(1), r[6], fl[6], n[4] = {gout_(w.o[0]), gout_(w.o[1]), gout_(w.o[2]), gfee(w.f)};
  TIE(0, 0, cm(f(0), fu(T_ACTS)));
  TIE(1, 0, cm(f1, fu(T_STAMP)));
  for (int i = 0; i < 6; i++) {
    r[i] = H(0, AC_R + i);
    if (i > 1) r[i] = sel(bitv(w.b[i - 2]), n[i - 2], r[i]);
    fl[i] = bitv(w.fl[i]);
    NZ_(fl[i], r[i]);
  }
  stamp(anc2_(__LINE__, w.x));
  sets_prod(Z0, f1, r, fl, 6);
  W s = stw();
  RNG(s, 32);
  RNG(sgap(s, 1, f1), 32);
}
static void sMerge(const Sw& p) {
  ar(1, 1);
  TIE(0, 0, cu(T_STAMP));
  TIE(1, 0, cu(T_STAMP));
  stamp(anc2_(__LINE__, wv<WGen>(p).x));
  sets_prod(one(), one());
  W s = stw();
  RNG(s, 32);
  RNG(sgap(s, 0, one()), 32);
  RNG(sgap(s, 1, one()), 32);
}
static void sUnmerge(const Sw& p) {
  ar(1, 0);
  TIE(0, 0, cu(T_STAMP));
  stamp(H(0, 1));
  sets_div();
  NZ_(one(), opn(1, nw(wv<WGen>(p).x)));
  W s = stw();
  RNG(s, 32);
  RNG(sgap(s, 0, one()), 32);
}
static void sUnanc(const Sw& p) {
  auto& w = wv<WGen>(p);
  ar(1, 0);
  TIE(0, 0, cu(T_STAMP));
  W x[4] = {nw(w.y[0]), nw(w.y[1]), nw(w.y[2]), nw(w.y[3])}, r = hash(G_BD, x, 4), o = one();
  EQ(opn(1, r), Z0);
  stamp(Z0);
  sets_prod(Z0, Z0, &r, &o, 1);
  W s = stw();
  RNG(s, 32);
  RNG(sgap(s, 0, one()), 32);
}
#else
static void sFlush(const Sw& p) {
  auto& w = wv<WGen>(p);
  ar(-1, -1);
  expiry(w.ex, 0);
  W f1 = f(1), r[6], fl[6], n[4] = {gout_(w.o[0]), gout_(w.o[1]), gout_(w.o[2]), gfee(w.f)};
  TIE(0, 0, cm(f(0), fu(T_ACTS)));
  TIE(1, 0, cm(f1, fu(T_STAMP)));
  for (int i = 0; i < 6; i++) {
    r[i] = H(0, AC_R + i);
    if (i > 1) r[i] = sel(bitv(w.b[i - 2]), n[i - 2], r[i]);
    fl[i] = bitv(w.fl[i]);
    NZ_(fl[i], r[i]);
  }
  stamp(anc2_(__LINE__, w.x));
  sets_prod(Z0, f1, r, fl, 6);
}
static void sMerge(const Sw& p) {
  ar(1, 1);
  TIE(0, 0, cu(T_STAMP));
  TIE(1, 0, cu(T_STAMP));
  stamp(anc2_(__LINE__, wv<WGen>(p).x));
  sets_prod(one(), one());
}
static void sUnmerge(const Sw& p) {
  ar(1, 0);
  TIE(0, 0, cu(T_STAMP));
  stamp(H(0, 1));
  sets_div();
  NZ_(one(), opn(1, nw(wv<WGen>(p).x)));
}
static void sUnanc(const Sw& p) {
  auto& w = wv<WGen>(p);
  ar(1, 0);
  TIE(0, 0, cu(T_STAMP));
  W x[4] = {nw(w.y[0]), nw(w.y[1]), nw(w.y[2]), nw(w.y[3])}, r = hash(G_BD, x, 4), o = one();
  EQ(opn(1, r), Z0);
  stamp(Z0);
  sets_prod(Z0, Z0, &r, &o, 1);
}
#endif
static W COM_, FLO_;
static W h3(const char* t, W a, W b, W c) {
  W s[5] = {a, b, c, Z0, cst(tagF(t))};
  perm5(s, 1);
  return s[0];
}
static W edges(const WEd& e, W M, W k1, W k2, W& pd, W& n) {
  W g[9], fl[9], z = Z0;
  n = Z0;
  pd = bitv(e.pd);
  for (int i = 0; i < 9; i++) {
    W r = nw(e.r[i]);
    g[i] = h3(TAGS[G_FL], nw(e.s[i]), r, M);
    fl[i] = bitv(e.f[i]);
    n = n + fl[i];
    r = fl[i] * r;
    z = i < 3 ? z + r : z - r;
  }
  sets_two(k1, k2, pd, g, fl);
  unl(0, one() - k1);
  unl(1, one() - k2);
  out(PA_PD, pd);
  return z;
}
static W okchild(const WPart& w, W& m, W& mask) {
  COM_ = nw(w.com);
  FLO_ = nw(w.flo);
  W f1 = f(1);
  TIE(1, 0, cm(f1, fu(T_OK)));
  TIE(1, OK_NEED, Z0);
  m = nw(w.m);
  mask = nw(w.mask);
  TIE(1, OK_MSG, f1 * hash(G_MSG, {m, mask, COM_, FLO_}));
  return f1;
}
static W gopen(const WOp& q, const W* ak, int na, W* k, W& o, W& val) {
  W s[5];
  for (int i = 0; i < 3; i++) k[i] = bitv(q.k[i]);
  o = k[0] + k[1] + k[2];
  MUST(o, o, o);
  for (int i : {0, 1, 3}) s[i] = nw(q.x[i]);
  if (na < 2) s[2] = ak[0];
  else {
    s[2] = nw(q.x[2]);
    W d3 = s[2] - ak[3], d23 = (s[2] - ak[2]) * d3, d1 = s[2] - ak[1];
    MUST(o * (s[2] - ak[0]) * d1, d23, Z0);
  }
  NZ_(o, s[2]);
  val = (k[0] - k[1] - k[2]) * s[3];
  s[4] = cma(k[0], tagF(TAGS[G_ACT]), cma(k[1], tagF(TAGS[G_OU]), cm(k[2], tagF(TAGS[G_FS]))));
  perm5(s, 1);
  return s[0];
}  // tag by hidden one-hot
static void sPart(const Sw& p) {
  auto& w = wv<WPart>(p);
  ar(-1, -1);
  W m0, k0, ak[4], f0 = f(0), f1 = okchild(w, m0, k0), n0 = f1;
  EQ(f0 + f1, one());
  TIE(0, 0, cm(f0, fu(T_PART)));
  TIE(0, PA_OPEN, f0);
  for (int i = 0; i < 4; i++) ak[i] = hadd(0, PA_AK + i, H(1, OK_AK + i));
  W isF = Z0, m = h3(TG_SC, m0, COM_, FLO_);
  TIE(0, PA_M, f0 * m);
  W mask = hadd(0, PA_MASK, f1 * k0), n1 = hadd(0, PA_N1, n0 * nw(w.n1)), d = H(0, PA_D), pos = H(0, PA_POS),
    pw = H(0, PA_PW) + n0, cov = H(0, PA_COV), cnt = H(0, PA_CNT), val = H(0, PA_VAL);
#ifdef STAMPRULE
  for (int k = 0; k < 8; k++) {
    W en = bitv(w.en[k]), x[4] = {d}, c = Z0;
    if (!k) EQ(en, one());
    for (int i = 2; i >= 0; i--) {
      int j = 3 * k + i;
      W o, t[3], v, h = gopen(w.q[j], ak, 4, t, o, v), l = ca(pos - n1, fu(i + 1));
      MUST(t[2], l, Z0);
      NZ_(o - t[2], l);
      x[1 + i] = nw(w.a[j]);
      MUST(o, one() - en, Z0);
      IFEQ(o, h, x[1 + i]);
      c = dbl(c, o);
      isF = isF + t[2];
      cnt = cnt + o;
      val = val + v;
    }
    pos = cma(en, fu(3), pos);
    cov = cov + pw * c;
    d = sel(en, hash(G_D, x, 4), d);
    pw = pw + cm(en * pw, fu(7));
  }
#else
  for (int k = 0; k < 8; k++) {
    W en = bitv(w.en[k]), x[4] = {d}, c = Z0;
    for (int i = 2; i >= 0; i--) {
      int j = 3 * k + i;
      W o, t[3], v, h = gopen(w.q[j], ak, 4, t, o, v), l = ca(pos - n1, fu(i + 1));
      MUST(t[2], l, Z0);
      NZ_(o - t[2], l);
      x[1 + i] = nw(w.a[j]);
      MUST(o, one() - en, Z0);
      IFEQ(o, h, x[1 + i]);
      c = dbl(c, o);
      isF = isF + t[2];
      cnt = cnt + o;
      val = val + v;
    }
    pos = cma(en, fu(3), pos);
    cov = cov + pw * c;
    d = sel(en, hash(G_D, x, 4), d);
    pw = pw + cm(en * pw, fu(7));
  }
#endif
  W fin = bitv(w.fin);
  IFEQ(fin, cov, mask);
  RNG(cnt, 8);
  NZ_(fin, cnt);
  RNG(pos, 8);
  W x = pos - n1, x2 = x - cu(2), x12 = (x - one()) * x2;
  MUST(fin * x, x12, Z0);
  out(0, cu(T_PART));
  out(PA_M, m);
  out(PA_N1, n1);
  W op = one() - fin;
  for (int i = 0; i < 4; i++) out(PA_AK + i, op * ak[i]);
  out(PA_MASK, op * mask);
  out(PA_D, d);
  out(PA_PW, op * pw);
  out(PA_COV, cov);
  out(PA_CNT, cnt);
  out(PA_OPEN, op);
  out(PA_POS, op * pos);
  auto& y = wv<WPx>(p);
  W ex = bitv(y.ex), own = mask - COM_, pd, ne;
  MUST(ex * FLO_, own, Z0);
  RNG(FLO_, 52);
  W room = val + isF * (FLO_ - one());
  RNG((fin - fin * ex) * room, 64);
  W z = edges(y.e, m, Z0, Z0, pd, ne);
  MUST(pd, op, Z0);
  out(PA_VAL, val + z);
}  // flo=0: floor off; else amount+1
#ifdef STAMPRULE
static void sPMerge(const Sw& p) {
  ar(1, -1);
  W f1 = f(1), pd, ne;
  for (int J = 0; J < 2; J++) {
    TIE(J, 0, cm(J ? f1 : one(), fu(T_PART)));
    TIE(J, PA_OPEN, Z0);
  }
  out(0, cu(T_PART));
  for (int i : {PA_M, PA_N1, PA_D}) {
    TIE(1, i, f1 * H(0, i));
    out(i, H(0, i));
  }
  for (int i : {PA_COV, PA_CNT}) out(i, hadd(0, i, H(1, i)));
  RNG(hadd(0, PA_CNT, H(1, PA_CNT)), 8);
  W pd1 = H(1, PA_PD), pd0 = H(0, PA_PD), z = edges(wv<WEd>(p), H(0, PA_M), pd0, pd1, pd, ne);
  out(PA_VAL, hadd(0, PA_VAL, H(1, PA_VAL)) + z);
  RNG(f1 * (H(0, PA_CNT) - one()), 16);
  RNG(H(1, PA_CNT) - f1, 16);
  W s = stw();
  RNG(s, 6);
  W gap = sgap(s, 0, one());
  RNG((one() - f1) * gap, 16);
}
#else
static void sPMerge(const Sw& p) {
  ar(1, -1);
  W f1 = f(1), pd, ne;
  for (int J = 0; J < 2; J++) {
    TIE(J, 0, cm(J ? f1 : one(), fu(T_PART)));
    TIE(J, PA_OPEN, Z0);
  }
  out(0, cu(T_PART));
  for (int i : {PA_M, PA_N1, PA_D}) {
    TIE(1, i, f1 * H(0, i));
    out(i, H(0, i));
  }
  for (int i : {PA_COV, PA_CNT}) out(i, hadd(0, i, H(1, i)));
  RNG(hadd(0, PA_CNT, H(1, PA_CNT)), 8);
  W pd1 = H(1, PA_PD), pd0 = H(0, PA_PD), z = edges(wv<WEd>(p), H(0, PA_M), pd0, pd1, pd, ne);
  out(PA_VAL, hadd(0, PA_VAL, H(1, PA_VAL)) + z);
}
#endif
static void sPClose(const Sw& p) {
  ar(1, -1);
  W f1 = f(1), n = H(0, PA_N1), b[8], q = one();
  TIE(0, 0, cu(T_PART));
  TIE(0, PA_OPEN, Z0);
  TIE(1, 0, cm(f1, fu(T_STAMP)));
  TIE(0, PA_CNT, n);
  BITS(n, 8, b);
  RNG(cu(240) - n, 8);
  for (int i = 0; i < 8; i++) q = q * cma(b[i], fpow(fu(2), 1 << i) - F1, one());
  TIE(0, PA_COV, q - one());
#ifdef STAMPRULE
  auto& w = wv<WGen>(p);
  W m = nw(w.y[0]);
  TIE(0, PA_PD, Z0);
  W y2 = nw(w.y[2]);
  TIE(0, PA_M, h3(TG_SC, m, nw(w.y[1]), y2));
  W r = hash(G_BD, {m, H(0, PA_D), H(0, PA_VAL), n}), o = one();
  stamp(H(1, 1));
  sets_prod(Z0, f1, &r, &o, 1);
  W s = stw();
  RNG(s, 32);
  RNG(sgap(s, 1, f1), 32);
}
#else
  auto& w = wv<WGen>(p);
  W m = nw(w.y[0]);
  TIE(0, PA_PD, Z0);
  W y2 = nw(w.y[2]);
  TIE(0, PA_M, h3(TG_SC, m, nw(w.y[1]), y2));
  W r = hash(G_BD, {m, H(0, PA_D), H(0, PA_VAL), n}), o = one();
  stamp(H(1, 1));
  sets_prod(Z0, f1, &r, &o, 1);
}
#endif
static void gjoin(const WPart& w, const W* ak, int na, W m, W mask, int np, W jn, W r3, W r4) {
  W k = isst_(__LINE__, f(0), w.hk), o[27], h[24], n1 = Z0, d = Z0, val = Z0, r[6], fl[6];
  o[np] = Z0;
  for (int j = np - 1; j >= 0; j--) {
    W t[3], v;
    h[j] = gopen(w.q[j], ak, na, t, o[j], v);
    EQ(t[2], o[j] - o[j + 1]);
    n1 = n1 + o[j];
    val = val + v;
  }
  IFEQ(jn, bsum(o, np), mask);  // o is a prefix, its last position the fee slot
  for (int b = 0; 3 * b < np; b++) {
    W x[4] = {d, Z0, Z0, Z0};
    for (int i = 0; i < 3 && 3 * b + i < np; i++) x[1 + i] = o[3 * b + i] * h[3 * b + i];
    x[1] = cma(one() - o[3 * b], fu(b + 1), x[1]); /* idle calls differ */
    d = sel(o[3 * b], hash(G_D, x, 4), d);
  }
#ifdef STAMPRULE
  for (int i = 0; i < 5; i++) {
    r[i] = i < 3 ? H(0, AC_R + i) : i < 4 ? r3 : r4;
    fl[i] = bitv(w.fl[i]);
    NZ_(fl[i], r[i]);
  }
  r[5] = hash(G_BD, {m, d, val, n1});
  fl[5] = jn;
  sets_prod(k, Z0, r, fl, 6);
  W s = stw();
  RNG(s, 32);
  RNG(k * sgap(s, 0, one()), 32);
}
#else
  for (int i = 0; i < 5; i++) {
    r[i] = i < 3 ? H(0, AC_R + i) : i < 4 ? r3 : r4;
    fl[i] = bitv(w.fl[i]);
    NZ_(fl[i], r[i]);
  }
  r[5] = hash(G_BD, {m, d, val, n1});
  fl[5] = jn;
  sets_prod(k, Z0, r, fl, 6);
}
#endif
static void sJoin(const Sw& p) {
  ar(-1, 1);
  W m, k, ak[4];
  okchild(wv<WPart>(p), m, k);
  for (int i = 0; i < 4; i++) ak[i] = H(1, OK_AK + i);
  W r4 = H(0, AC_R + 4);
  gjoin(wv<WPart>(p), ak, 4, m, k, 24, one(), H(0, AC_R + 3), r4);
  stamp(H(0, 1));
}
static bool step_wal(const Sw& p) {
  static void (*const t[16])(const Sw&) = {sId,   sDrop,   sStretchExt, sStretchJoin, sAct1,  sAct2,  sActOut,  sLift,
                                           sPart, sPMerge, sPClose,     sJoin,        sFlush, sMerge, sUnmerge, sUnanc};
  if (p.id > 15) return 0;
  t[p.id](p);
  return 1;
}
