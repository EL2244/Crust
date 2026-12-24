// The steps in order. Part of LinkProver. rows holds the whole table; hint receives the slice's hints; digest(hint, out)
// gives the statement's digest. Returns the length of the proof.
template <class DG> long run(const u8 *rows, u32 *hint, DG digest, u8 *pf, long room, int keep) {
  const Slice &s = Y.s;
  int th = omp_get_max_threads(), nx = Y.nx, nf = Y.nf, nd = Y.nd;
  t0 = cpu_s();
  long words = 1L << Y.vars, o2 = (long)Y.row2 << Y.lk;
  F *W = (F *)huge(16 * words);
  u8 *dg = (u8 *)W, *T = (u8 *)(W + Y.oT), *sm = (u8 *)(W + Y.oS), *w2 = (u8 *)(W + o2);
  lb_open(&s, rows, th);
  long take = s.sparse ? s.np * (2048 / s.G) : 2048L * s.per, from = s.first * (s.sparse ? 16 : 2048);
#pragma omp parallel for
  FOR(i, held()) memcpy(T + (i << (Y.b + 4)), rows + i * s.L + from, take);
  lb_fault = FAULT;
  lb_build(dg, sm, hint);
  lap("build");
  if (FAULT == 1) hint[5] ^= 1;
  if (FAULT == 12) hint[2048 * Y.groups - 1] ^= 1;
  if (FAULT == 13) dg[5L << (pn + 22) | (s.np - 1L) << 22 | 9] ^= 128;
  if (FAULT == 2) T[77] ^= 4;
  bool digit = FAULT == 3 || FAULT == 4 || FAULT == 6 || FAULT == 9;
  if (digit) dg[5L << (pn + 22) | 9] ^= 128;
  Tr tr;
  t = &tr;
  tr_init(t, pf, room, 0);
  F st[4] = {F0, F0, uf(s.R), F0}, c[64];
  digest(hint, st);
  tr_pub(t, st, 64);
  Tree A1, A2;
  std::vector<const F *> rp;
  FOR(i, Y.rows1) rp.push_back(W + (i << Y.lk));
  A1.build(0, rp, Y.lk, RATE0);
  A1.commit(t);
  tr_lazy = LAZY == 1, tr_xof(t, G_PHI, c, 2 + a + Y.b), tr_lazy = 0;
  points.assign(c, c + 2);
  Pt r(c + 2, c + 2 + a + Y.b);
  lap("commit 1");
  long nD = 1L << (nx + nf + nd);
  u8 *Dc = (u8 *)huge(nD);
  int64_t *wq = (int64_t *)huge(24L * Y.ne * 2048);
  memset(w2, 128, 16L << Y.lk);
  lb_coded(Dc);
  lb_queries((u32 *)c, Dc, w2, wq);
  if (FAULT == 7) w2[((2L << pn) * 2048 + s.R) * 128 + 3] ^= 1;
  lap("queries");
  A2.build(1, {W + o2}, Y.lk, RATE0);
  A2.commit(t);
  tr_lazy = LAZY == 2, points = points + gchs(t, 3, G_ZETA), tr_lazy = 0;
  static Public U;
  U.first((u32 *)c, points[2], points[3], points[4]);
  std::vector<u128> wz((long)Y.ne * 2048);
  FOR(i, wz.size()) FOR(k, 3) wz[i] = padd(wz[i], pmul(U.eta[k], pint(wq[k * wz.size() + i])));
  F *J = (F *)huge(16 << 14), *J1 = (F *)huge(16 << 14), wl[4];
#pragma omp parallel for
  FOR(x, 6 * 2048 + 4) {
    int e = x < 12288 ? x >> 11 : 6 + (x >> 1 & 1), m = x < 12288 ? x & 2047 : (x & 1) << 10, g = m >> 10 ? 4096 - U.P5[m & 1023] : U.P5[m];
    u128 y = pdot(&wz[e * 2048], U.Z, g);
    (x < 12288 ? J[x] : wl[x & 3]) = uf(y);
  }
  if (FAULT == 4 || FAULT == 6) make_up(U, dg, sm, J, wl);
  FOR(i, 48) tr_send(t, J + 256 * i, 256);
  tr_send(t, wl, 4);
  tr_lazy = LAZY == 3, points.push_back(gch(t, G_XI)), tr_lazy = 0;
  if (!U.second(points[5])) return 0;
  FOR(i, 7 * 2048) J1[i] = i < 12288 ? J[i] : uf(pshl(fu(J[i - 2048]), 5));
  std::vector<F> giv(Y.values());
  hint[5] ^= GIVEN && FAULT == 1, U.tops(Y, hint, giv.data()), hint[5] ^= GIVEN && FAULT == 1;
  u8 *given = pf + t->n;
  tr_raw(t, giv.data(), 16 * (Y.ne + Y.groups + 1));
  F ci = giv[Y.ne + Y.groups];
  lap("values");
  // the forests over bytes
  u8 *slab = (u8 *)huge(1L << (pn + 22)), *yb = (u8 *)huge(1L << (pn + 18));
#pragma omp parallel for
  FOR(x, 2048L << pn) {
    FOR(h, 8) memcpy(slab + 2048 * x + 64 * h, sm + 64 * x, 64);
    FOR(h, 4) {
      const u8 *p = w2 + ((h << (pn + 11)) + x) * 128;
      memcpy(slab + 2048 * x + 512 + 128 * h, p, 128);
      FOR(d, 32) yb[((h << pn | x >> 11) * 32 + d) * 2048 + (x & 2047)] = p[d / 8 * 32 + d % 8] ^ 128;
    }
  }
  std::vector<Nib> nl(4096), ny(128), nr(2L << a);
  FOR(i, 2048) {
    F w[8] = {U.y[i]};
    FOR(u, 7) w[u + 1] = gs(w[u]);
    nib_make(&nl[2 * i], w);
  }
  FOR(i, 64) {
    F w[8];
    FOR(u, 8) w[u] = U.E[turn_u(u) << 6 | i];
    nib_make(&ny[2 * i], w);
  }
  ByteForest FL{11, pn + 3, 11, keep}, FY{11, pn + 3, 5, 2}, FD{nx, nf, nd, keep};
  FL.row = FL.all = [&](long f, long d) -> const u8 * {
    return (f & (P - 1)) >= s.np && f >> pn < 7 ? 0 : (f >> pn < 7 ? dg + (f << 22) : slab + ((f & (P - 1)) << 22)) + 2048 * d;
  };
  FL.nib = [&](long, long d) { return &nl[2 * d]; };
  FY.row = FY.all = [&](long f, long d) -> const u8 * {
    long h = f >> pn & 3, v = f & (P - 1);
    return d > 23 || d % 8 == 7 || !h || h == 1 && v > 7 || h > 1 && ((h & 1) << pn | v) >> Y.jb ? 0 : yb + ((h << pn | v) * 32 + d) * 2048;
  };
  FY.nib = [&](long f, long d) { return &ny[2 * (2 * d + (f >> (pn + 2)))]; };
  FY.build();
  E8 *YY = reindex(FY.top(), pn + 14, [](long i) { return i; });
  auto rowY = [&](long i, int sg) { return e8get(YY, (long)sg << (pn + 13) | 2L << (pn + 11) | i); };
#pragma omp parallel for
  FOR(i, s.R) {
    F w[8] = {rowY(i, 0)};
    FOR(u, 6) w[u + 1] = gs(w[u]);
    w[7] = gfrob(rowY(i, 1), 7);
    nib_make(&nr[2 * i], w);
  }
  const u32 *pos = 0;
  const u8 *ex;
  if (s.sparse) lb_code(&pos, &ex);
  auto rev = [&](long d) { return (long)(__builtin_bswap32(rev8(d)) >> (32 - a)); };
  auto line = [&](long f, long d) { return s.sparse ? (long)pos[f << nd | d] : rev(d); };
  FD.all = [&](long f, long d) -> const u8 * { return Dc + ((s.sparse ? f << nd | d : rev(d) << pn | f) << nx); };
  FD.row = [&](long f, long d) -> const u8 * { return line(f, d) < s.R ? FD.all(f, d) : 0; };
  FD.nib = [&](long f, long d) { return &nr[2 * line(f, d)]; };
  FL.build();
  lap("limbs up");
  FD.build();
  lap("table up");
  int nL = pn + 14, w_ = nx - pn;
  E8 *LT = reindex(FL.top(), nL, [](long i) { return i; });
  F cc = ginv(ci);
  FOR(i, 1L << (nL - 3)) LT[i] = g8m(LT[i], e8b(cc));
  E8 *B1 = reindex(LT, nL, [&](long i) { return i >> (pn + 11) << (pn + 11) | (i & (P - 1)) << 11 | (i >> pn & 2047); });
  E8 *B2 = reindex(LT, pn + 10, [&](long i) { return 7L << (pn + 11) | (i & (P - 1)) << 11 | (i >> pn & 7) << 7 | i >> (pn + 3); });
  E8 *B3 = reindex(FD.top(), pn + 11, [&](long x) {
    long v = x & (P - 1), i = x >> pn;
    return s.sparse ? (i >> w_) << nx | v << w_ | (i & ((1 << w_) - 1)) : v << 11 | i;
  });
  E8 *B7 = reindex(YY, 15, [&](long x) { return (1L << pn | (x >> 1 & 7)) << 11 | x >> 4; });
  u128 C[1024];
  memcpy(C, U.C, sizeof C);
  FOR(l, 12) C[l] = pshl(fu(wl[2 * (l / 3 % 2) + (l < 6)]), W_DIGIT[l % 3]);
  auto e1 = [&](long x) { return fu(J1[x]); };
  auto e2 = [&](long x) { return C[(x & 7) << 7 | x >> 3]; };
  auto e3 = [&](long x) { return U.Z[x]; };
  auto e7 = [&](long x) { return U.signed_row((x & 1) + 2 * ((x >> 2 & 3) == 3), x >> 4); };
  Forest F1_(pn, 21, power_leaves(B1, nL, [&](long x) { return e1(x >> pn); }));
  Forest F2(pn + 3, 14, power_leaves(B2, pn + 10, [&](long x) { return e2(x >> pn); }));
  Forest F3(pn, 18, power_leaves(B3, pn + 11, [&](long x) { return e3(x >> pn); }));
  E8 *B6 = tab(14);
  FOR(x, 1 << 14) e8put(B6, x, U.x[x >> 4]);
  auto e6 = [&](long x) { return fu(J[(x >> 1 & 7) << 11 | (x & 1) << 10 | x >> 4]); };
  Forest F6(4, 17, power_leaves(B6, 14, e6)), F7(4, 18, power_leaves(B7, 15, e7));
  if (FAULT == 9) e8put(F3.level[0], 0, ginv(gm(gm(F1_.top(0), F2.top(0)), F2.top(4 * P))));
  if (GIVEN && FAULT == 7) _mm_storeu_si128((F *)given + 8, F2.top(6 * P));
  send_tops(F3, 0, P), send_tops(F1_, 0, P), send_tops(F2, 0, 5 * P), send_tops(F6, 0, 12);
  if (SENT == 43) send_tops(F7, 0, 12);
  if (SENT == 44) send_tops(F7, 12, 4);
  if (SENT == 45) send_tops(F2, 5 * P, 3 * P);
  Claims cl, cg, cy;
  Pt p, q, pub[6], pJ1, pJ2;
  F v, be, om, vJ1, vJ2, vpub[6];
  auto leaf = [&](E8 *b, E8 *o, Pt &x, F *pb, F *po, bool weight = false) {
    int n = x.size();
    leaf_rounds(t, v, b, o, x, pb, po, weight);
    untab(b, n), untab(o, n);
  };
  p = gchs(t, pn), v = top_at(F1_, p);
  F1_.down(t, &v, p);
  pJ1 = sub(p, pn, 21), p.resize(pn);
  leaf(bit_table(14, e1), power_weights(B1, nL, pn, p), pJ1, &vJ1, &om);
  powers(cl, B1, p + sub(pJ1, 0, 14), sub(pJ1, 0, 11) + p + sub(pJ1, 11, 3), 0);
  p = gchs(t, pn + 3), v = top_at(F2, p);
  F2.down(t, &v, p);
  q = sub(p, pn, 17), p.resize(pn);
  leaf(bit_table(10, e2), power_weights(B2, pn + 10, pn, p), q, &be, &om);
  powers(cl, B2, p + sub(q, 0, 10), sub(q, 3, 7) + sub(q, 0, 3) + Pt{F0} + p, 7L << (pn + 11));
  pub[5] = sub(q, 3, 7) + sub(q, 0, 3) + Pt{F0} + sub(q, 10, 7) + Pt{F1, F1, F1};
  lap("powers");
  v = gm(merge(cl, LT, nL, p), ci);
  FL.down(t, &v, p);
  q = sub(p, nL, 14);
  {
    E8 *o = tab(14);
    FOR(i, 2048) FOR(u, 8) e8put(o, turn_u(u) << 11 | i, gfrob(U.y[i], u) ^ F1);
    F vL_;
    leaf(FL.bits(p, false), o, q, &vL_, &vpub[3]);
    be = vL_;
  }
  F vL = be;
  Pt pL = sub(p, 0, nL) + q;
  pub[3] = q + Pt{F0, F0, F0, F0, F1, F0, F1};
  lap("limbs down");
  p = gchs(t, pn), v = top_at(F3, p);
  F3.down(t, &v, p);
  q = sub(p, pn, 18), p.resize(pn);
  leaf(bit_table(11, e3), power_weights(B3, pn + 11, pn, p), q, &vpub[0], &om, LIE != 35);
  pub[0] = q + Pt{F0, F1, F0};
  powers(cg, B3, p + sub(q, 0, 11), s.sparse ? sub(q, 0, w_) + p + sub(q, w_, 11 - w_) : sub(q, 0, 11) + p, 0, om, &q[11]);
  v = merge(cg, FD.top(), pn + 11, p);
  FD.down(t, &v, p);
  int fix = s.sparse ? nx : nx + nf, nq = p.size() - fix;
  q = sub(p, fix, nq);
  {
    E8 *o = tab(nq);
#pragma omp parallel for
    FOR(g, 1L << (nq - 6)) FOR(h, 8) {
      long x = 8 * g + h, i = s.sparse ? line(x & ((1 << nf) - 1), x >> nf) : rev(x);
      if (i < s.R) FOR(u, 8) {
        const Nib &n = nr[2 * i + u / 4];
        int k = 1 << u % 4;
        e8put(o, (long)turn_u(u) << (nq - 3) | x, _mm_set_epi64x(((u64 *)&n.h0)[k], ((u64 *)&n.l0)[k]) ^ F1);
      }
    }
    leaf(FD.bits(p, s.sparse), o, q, &be, &om);
  }
  p.resize(fix);
  unhuge(Dc, nD);
  lap("table down");
  Pt u = sub(q, nq - 3, 3), z = sub(p, 0, s.sparse ? 4 : 11) + Pt{u[2], u[1], u[0]}, pw_ = sub(p, s.sparse ? 4 : 11, Y.lp), yz(Y.nz), yi(a), late;
  v = be ^ seven(u, 0);
  E8 *A = tab(a + 1), *Bq = tab(a + 1);
  if (s.sparse) sparse_rounds(&v, T, sub(q, nf, nd) + sub(q, 0, nf), z, pw_, yz, A, Bq);
  else exact_rounds(&v, T, Pt(q.rend() - a, q.rend()), z, pw_, sub(p, 11 + Y.lp, Y.lj), yz, A, Bq);
  F ga = gch(t), e8_[8];
  v ^= gm(ga, om ^ F1);
  geq(u.data(), 3, e8_, F1);
#pragma omp parallel for
  FOR(g, 1L << (a - 3)) FOR(h, 8) {
    long i = 8 * g + h;
    F x = rowY(i, 0), y = gm(e8_[7], gfrob(rowY(i, 1), 7)) ^ F1;
    FOR(k, 7) y ^= gm(e8_[turn_u(k)], x), x = gs(x);
    e8put(Bq, (1L << a) + i, y), e8put(A, (1L << a) + i, gm(ga, e8get(A, (1L << a) + i)));
  }
  for (int m = a; m; m--) yi[m - 1] = round_rows(t, &v, A, Bq, 1, 1L << a, m, 0, 0);
  F m2[2] = {e8get(Bq, 0), e8get(Bq, 1L << a) ^ F1}, b8[8];
  if (past(36)) { // v = o2 m0 + ga o1 (m1 + 1)
    F o[2] = {e8get(A, 0), e8get(A, 1L << a)}, z = v ^ gm(o[0], m2[0]) ^ gm(o[1], m2[1] ^ F1);
    m2[LIE == 34] ^= gm(z, ginv(o[LIE == 34]));
  }
  tr_send(t, m2, 2);
  if (s.sparse) late = sub(q, nf, nd) + sub(q, 0, nf) + yi + z + yz;
  F vT = m2[0] ^ yz.back(), fin = v;
  Pt pT = sub(yz, 0, Y.nz - 1) + pw_ + yi;
  FOR(k, 8) {
    long off = (long)(k == 7) << (pn + 13) | 2L << (pn + 11);
    b8[k] = mle(YY + off / 8, frob(yi, -k)), cy.c.push_back({off, frob(yi, -k), b8[k]});
  }
  tr_send(t, b8, 8);
  lap("code");
  p = gchs(t, 4), v = top_at(F6, p);
  F6.down(t, &v, p);
  q = sub(p, 4, 17), p.resize(4);
  {
    E8 *b = tab(17), *o = tab(17);
    F e[16];
    geq(p.data(), 4, e, F1);
#pragma omp parallel for
    FOR(g, 128) FOR(h, 8) {
      long j = 8 * g + h;
      F x = U.x[j];
      FOR(k, 128) {
        F y = F0;
        FOR(i, 12) if (k < 127 && e6(j << 4 | i) >> k & 1) y ^= e[i];
        e8put(b, k << 10 | j, y), e8put(o, k << 10 | j, x ^ F1), x = gs(x);
      }
    }
    leaf(b, o, q, &vJ2, &vpub[1]);
  }
  pJ2 = sub(q, 10, 7) + sub(q, 0, 10) + p, pub[1] = sub(q, 0, 10) + Pt{F0} + sub(q, 10, 7) + Pt{F0, F0, F1};
  p = gchs(t, 4), v = top_at(F7, p);
  F7.down(t, &v, p);
  q = sub(p, 2, 20), p.resize(2);
  {
    E8 *b = tab(20);
#pragma omp parallel for
    FOR(g, 1024) FOR(h, 8) {
      long x = 8 * g + h;
      u128 y0 = e7(4 * x), y1 = e7(4 * x + 1);
      FOR(k, 127) e8put(b, k << 13 | x, (y0 >> k & 1 ? p[0] ^ F1 : F0) ^ (y1 >> k & 1 ? p[0] : F0));
    }
    leaf(b, power_weights(B7, 15, 2, p), q, &vpub[2], &om);
  }
  pub[2] = sub(q, 2, 18) + Pt{p[0], gm(q[0], q[1]), F0};
  powers(cy, B7, p + sub(q, 0, 13), sub(q, 2, 11) + Pt{p[1], q[0], q[1]}, 1L << (pn + 11));
  v = merge(cy, YY, pn + 14, p);
  FY.down(t, &v, p);
  q = sub(p, pn + 14, 8);
  {
    E8 *o = tab(8);
    FOR(i, 256) e8put(o, i, U.E[2 * i] ^ gm(p[pn + 13], U.E[2 * i] ^ U.E[2 * i + 1]) ^ F1);
    leaf(FY.bits(p, false), o, q, &be, &vpub[4]);
  }
  F vY = be ^ seven(q, 5);
  Pt pY = Pt{q[7], q[6], q[5], q[0], q[1], q[2], F0, F0, q[3], q[4]} + sub(p, 0, pn + 13);
  pub[4] = Pt{p[pn + 13]} + q + Pt(10, F0) + Pt{F1, F1};
  {
    Pt g = gchs(t, 3), y(21);
    F e[8];
    geq(g.data(), 3, e, F1);
    E8 *tb = U.table(), *o = tab(21);
    v = F0;
    FOR(i, 6) add_eq(o, 0, pub[i], e[i]), v ^= gm(e[i], mle(tb, pub[i]));
    if (GIVEN) v ^= gm(e[0], vpub[0] ^ mle(tb, pub[0]));
    rounds(t, &v, o, tb, 21, 21, 0, y.data());
    points = points + y + late;
    F *x = &giv[Y.ne + Y.groups + 1];
    x[0] = GIVEN ? gm(v, ginv(e8get(o, 0))) : e8get(tb, 0);
    if (s.sparse) code_forms(Y, late.data(), x + 1);
    if (s.sparse && GIVEN) x[2] = gm(fin ^ gm(gm(ga, x[1]), m2[1] ^ F1), ginv(m2[0]));
    tr_raw(t, x, s.sparse ? 48 : 16);
    untab(tb, 21), untab(o, 21);
  }
  lap("small trees");
  unhuge(slab, 1L << (pn + 22)), unhuge(yb, 1L << (pn + 18)), unhuge(wq, 24L * Y.ne * 2048);
  for (auto x : {std::make_pair(LT, nL), {B1, nL}, {B2, pn + 10}, {B3, pn + 11}, {B6, 14}, {B7, 15}, {YY, pn + 14}, {A, a + 1}, {Bq, a + 1}}) untab(x.first, x.second);
  finish(W, J, J1, r, pL, vL, pT, vT, pY, vY, sub(pJ1, 14, 7) + sub(pJ1, 0, 14), vJ1, pJ2, vJ2, A1, A2);
  long n = t->n;
  tr_free(t);
  lb_close();
  unhuge(W, 16 * words), unhuge(J, 16 << 14), unhuge(J1, 16 << 14);
  return n;
}
// changes np of the values sent in step 3, so that (b) holds at zeta in spite of the false digit
void make_up(Public &U, const u8 *dg, const u8 *sm, F *J, F *wl) {
  int n = Y.s.np;
  std::vector<std::vector<u128>> M(n, std::vector<u128>(n + 1));
  FOR(v, n) FOR(k, n) FOR(i, 2048) {
    int64_t d = dg[((long)v * 2048 + i) * 2048 + k] - 128;
    const u8 *x = sm + (v * 2048 + i) * 64 + (k & 1 ? SM_A : SM_B) + 3 * (k / 2);
    if (FAULT == 6) d = x[0] - 128 + 4 * (x[1] - 128) + 512 * (x[2] - 128);
    M[v][k] = padd(M[v][k], pmul(pint(d), U.Z[i]));
  }
  M[0][n] = pmul(pint(dg[5L << (pn + 22) | 9] < 128 ? 128 : -128), fu(J[5 * 2048 + 9]));
  FOR(k, n) {
    int p = k;
    while (!pred(M[p][k])) p++;
    std::swap(M[p], M[k]);
    u128 z = ppow(M[k][k], P127 - 2);
    FOR(v, n) if (v != k) {
      u128 y = pmul(M[v][k], z);
      FOR(j, n + 1) M[v][j] = psub(M[v][j], pmul(y, M[k][j]));
    }
  }
  FOR(k, n) { F &x = (FAULT == 4 ? J : wl)[k]; x = uf(pred(padd(fu(x), pmul(M[k][n], ppow(M[k][k], P127 - 2))))); }
}
static u32 rev8(u32 x) {
  x = (x >> 1 & 0x55555555) | (x & 0x55555555) << 1, x = (x >> 2 & 0x33333333) | (x & 0x33333333) << 2;
  return (x >> 4 & 0x0f0f0f0f) | (x & 0x0f0f0f0f) << 4;
}
void finish(F *W, F *J, F *J1, const Pt &r, Pt pL, F vL, Pt pT, F vT, Pt pY, F vY, Pt pJ1, F vJ1, Pt pJ2, F vJ2, Tree &A1, Tree &A2) {
  struct Part {
    int g;
    const F *w; // words, of which used may be nonzero
    long used, o;
    Pt k, p; // factors of the weight, and the point on bits
  };
  Pt g = gchs(t, 5), m = sub(pL, 0, 11), nu = sub(pL, 11, pn), ka = sub(pL, 11 + pn, 3), i_ = sub(pL, 14 + pn, 11);
  Pt lo{pL[pn + 27], pL[pn + 26], pL[pn + 25], m[0], m[1], m[2], m[3]}, k7 = Pt{g[0], m[10] ^ F1} + ka;
  long o2 = (long)Y.row2 << Y.lk;
  std::vector<Part> ps{{0, W, 7L << (pn + 18), 0, {g[0]}, lo + sub(m, 4, 7) + i_ + nu + ka},
                       {0, W + Y.oS, 1L << (pn + 13), Y.oS, k7 + Pt{m[9] ^ F1}, lo + sub(m, 4, 2) + i_ + nu},
                       {0, W + o2, 1L << Y.lk, o2, k7 + Pt{m[9]}, lo + sub(m, 4, 3) + i_ + nu + sub(m, 7, 2)},
                       {1, W + Y.oT, held() << Y.b, Y.oT, {g[1]}, pT},
                       {2, W + o2, 1L << Y.lk, o2, {g[2]}, pY},
                       {3, J1, 1 << 14, -1, {g[3]}, pJ1},
                       {4, J, 1 << 14, -1, {g[4]}, pJ2}};
  Poly all = plift(gm(g[0], vL) ^ gm(g[1], vT) ^ gm(g[2], vY) ^ gm(g[3], vJ1) ^ gm(g[4], vJ2));
  for (auto &x : ps) {
    Poly y = lift_sum((const u8 *)x.w, 16 * x.used, x.p);
    for (F k : x.k) y = pmulx(y, plift(k));
    paddx(all, y);
  }
  all = pquot(all);
  all.resize(2 * Y.quotient());
  tr_send(t, (F *)all.data(), Y.quotient());
  tr_lazy = LAZY == 4;
  F th = tr_ch(t, G_THETA), s[5][128] = {};
  tr_lazy = 0;
  Pt low[5];
  lap("field");
  for (auto &x : ps) {
    F k = F1;
    for (F y : x.k) k = fm(k, peval((u64 *)&y, 2, th));
    x.k = {k};
    for (F &y : x.p) y = peval((u64 *)&y, 2, th);
    low[x.g] = sub(x.p, 0, 7), x.p = sub(x.p, 7, x.p.size() - 7);
    switch_sums(s[x.g], x.w, x.used, x.p, k);
  }
  if (past(37)) { // the verifier's value at theta, less the sum of the true values
    F y = gm(g[0], vL) ^ gm(g[1], vT) ^ gm(g[2], vY) ^ gm(g[3], vJ1) ^ gm(g[4], vJ2), e[128], one = F1;
    Poly m{3, 1ULL << 63};
    y = peval((u64 *)&y, 2, th) ^ fm(peval(all.data(), all.size(), th), peval(m.data(), 2, th));
    FOR(h, 5) feq(low[h].data(), 7, e, F1), y ^= fdot(e, s[h], 128), one = h == (LIE == 38 ? 3 : 1) ? e[0] : one;
    s[LIE == 38 ? 3 : 1][0] ^= fm(y, finv(one));
  }
  FOR(h, 5) tr_send(t, s[h], 128);
  long words = 1L << Y.vars;
  F *a_ = (F *)huge(16 * words), val = F0, sg[12], ej[128], eh[8], w[5][128], x[5];
  {
    int lo_ = Y.b;
    std::vector<F> e(1L << lo_), f(1L << a);
    feq(r.data(), lo_, e.data(), F1), feq(r.data() + lo_, a, f.data(), F1);
    FOR(i, held()) val ^= fm(f[i], fdot(e.data(), W + Y.oT + (i << lo_), 1 << lo_));
    if (FAULT == 5) val ^= F1;
    export_point = r, export_value = val;
    tr_send(t, &val, 1);
    tr_xof(t, 0, sg, 10);
    feq(sg, 7, ej, F1), feq(sg + 7, 3, eh, F1);
    F we = fm(eh[5], ej[0]);
#pragma omp parallel for
    FOR(i, 1L << a) {
      F c = fm(we, f[i]);
      FOR(j, 1L << lo_) a_[Y.oT + (i << lo_) + j] = fm(c, e[j]);
    }
    val = fm(val, we);
  }
  FOR(h, 5) {
    x[h] = F0;
    FOR(j, 128) {
      F y = F0;
      FOR(c, 128) y ^= fm(s[h][c], uf((u128)1 << c)), s[h][c] = fs(s[h][c]);
      x[h] ^= fm(w[h][j] = fm(eh[h], ej[j]), y);
    }
  }
  { // the clear part: alpha_1 J' + alpha_2 J, as one sum over both tables side by side
    F *c = (F *)huge(16 << 15), *d = (F *)huge(16 << 15), v = x[3] ^ x[4];
    FOR(h, 2) switch_weights(c + (h << 14), 1 << 14, ps[5 + h].p, ps[5 + h].k[0], w[3 + h]), memcpy(d + (h << 14), ps[5 + h].w, 16 << 14);
    for (long n = 1 << 13; n; n /= 2) {
      F q[2] = {F0, F0};
      FOR(h, 2) FOR(i, n) {
        long z = (h << 14) + i;
        q[0] ^= fm(c[z], d[z]), q[1] ^= fm(c[z] ^ c[z + n], d[z] ^ d[z + n]);
      }
      tr_send(t, q, 2);
      F y = tr_ch(t, 0);
      FOR(h, 2) FOR(i, n) {
        long z = (h << 14) + i;
        c[z] ^= fm(y, c[z] ^ c[z + n]), d[z] ^= fm(y, d[z] ^ d[z + n]);
      }
    }
    unhuge(c, 16 << 15), unhuge(d, 16 << 15);
  }
  FOR(i, 5) switch_weights(a_ + ps[i].o, i ? 1L << ps[i].p.size() : ps[i].used, ps[i].p, ps[i].k[0], w[ps[i].g]);
  lap("switch");
  tr_lazy = LAZY == 5, open_prove(t, Y.open, {&A1, &A2}, a_, W, x[0] ^ x[1] ^ x[2] ^ val), tr_lazy = 0;
  A1.drop(), A2.drop();
  unhuge(a_, 16 * words);
  lap("opening");
}
