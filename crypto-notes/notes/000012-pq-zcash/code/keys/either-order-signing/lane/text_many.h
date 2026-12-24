// Steps 1 and 2 for the many-message scheme, as members of Text.
  // [s eq(a, c)]
  V epair(const V &s, Word a, Word c) { auto u = split({s}, a); return emix(u.first, u.second, c).v; }
  // [Z] for Z = sum eq(m) eq(d) zeta(m, d), where zeta is the weight of shift t if d = m + 64 t, and its negative if d = m + 64 t - 256
  V shifts(const Sg *rho, Word n7, const Word *m, const Word *d) {
    Sg c[4];
    V both[4][2]; // each weight with either sign
    std::tie(c[0], c[1]) = split(rho[6], n7), std::tie(c[2], c[3]) = split(rho[7], n7);
    for (int t = 0; t < 4; t++) both[t][c[t].neg] = c[t].v, both[t][!c[t].neg] = pw(c[t].v, cw(M - 1));
    SV col;
    for (int i = 0; i < 4; i++) { SV u; for (int j = 0; j < 4; j++) u.push_back({both[i - j & 3][odd(i) ^ odd(j) ^ (j > i)], odd(i) != odd(j)}); col.push_back(efold(u, m + 6)); }
    V s = efold(col, d + 6).v;
    for (int i = 0; i < 6; i++) s = epair(s, m[i], d[i]);
    return s;
  }
  V ring_top() {
    Head h = head();
    V v = h.v;
    Sg *rho = h.rho;
    Word *rn = h.rn, rm[8], rd[8], rp[4], rj[16], rw[8], tau = name(b.coin(2));
    if (R) R->begin_m(num(tau));
    for (auto &r : rm) { r = eround(v, 2, [&](u128 *o) { R->coef_m(o); }); if (R) R->fold_m(num(r)); }
    if (R) R->begin_d();
    for (auto &r : rd) { r = eround(v, 2, [&](u128 *o) { R->coef_d(o); }); if (R) R->fold_d(num(r)); }
    if (R) R->begin_j();
    for (auto &r : rp) { r = eround(v, 2, [&](u128 *o) { R->coef_j(o); }); if (R) R->fold_j(num(r)); }
    LV as = b.recv(3, [&](u128 *o) { R->opened(o); });
    Word al = name(as[0]), be = name(as[1]), th = name(as[2]), mu = name(b.coin(3));
    V Al = pw(g(), al), t = pw(pw(g(), th), mu);
    t = pw(mul(t, pw(g(), be)), mu);
    v = mul(v, pw(mul(Al, t), mu));
    if (R) R->begin_rows(num(mu));
    for (int i = 0; i <= L; i++) { rj[i] = eround(v, 3, [&](u128 *o) { R->coef_rows(o); }); if (R) R->fold_rows(num(rj[i])); }
    auto last = [&](int i) { return sent(R ? R->T[i][0] : 0); };
    Word fz = last(0), ft = last(1), fl = last(2), fx = last(3), fA = last(5), fC = last(7);
    for (int k = 0; k < 8; k++) rw[k] = opened(rho[k], R ? R->rho[k] : 0);
    tab[AT_M] = eeq8(rm), tab[AT_D] = eeq8(rd), tab[AT_2].assign(256, one());
    for (int i = 0; i < 64; i++) tab[AT_2][i] = b.con(kfrob(2, i));
    SV ej = eeq(rp, 4), J(&ej[0], &ej[10]);
    u128 H = R ? R->H : 0, c0 = R ? R->c0 : 0, ed = R ? R->ed : 0, rt = 0;
    Word wc = opened(ej[0], c0), wd = opened(tab[AT_D][0], ed);
    V Hx = carries(rn, rm, rd), Hc = pw(Hx, wc), lam = pw(g(), fl), Xx = pw(g(), fx), td = pw(tab[AT_D][0], tau), Mu = pw(g(), mu), pc = pw(pw(Mu, mu), mu);
    J.push_back({Mu});
    if (R) { KV u(&R->rho[0], &R->rho[6]); u.resize(8); for (int i = 1; i < 4; i++) Ring::fold(u, num(rj[i])); rt = u[0]; }
    Word wr = opened(efold(SV(rho, rho + 6), rj + 1), rt);
    V pa = pw(pw(efold(J, rj + 4), mu), wr);
    for (int i = 0; i < 7; i++) pc = epair(pc, rn[i], rj[1 + i]);
    pa = pw(pa, fA);
    V ps = mul(pa, pw(pc, fC)), zt = pw(pw(b.frob(Hc, 9), ~fz), ft), xx = pw(pw(td, fx), fx);
    for (int i = 0; i <= L; i++) if (!i || i > 7) ps = mul(ps, pw(ps, ~rj[i]));
    same(mul(times_e(h, rj, mul(mul(zt, lam), xx)), ps), v, "rows");
    Word la = name(b.coin(4));
    t = pw(mul(pw(g(), fC), b.con(gpow(C_OFF))), la);
    t = pw(mul(t, mul(pw(g(), fA), b.con(gpow(A_OFF)))), la), t = pw(mul(t, Xx), la), t = pw(mul(t, pw(g(), ft)), la), t = pw(mul(t, pw(g(), fz)), la);
    v = mul(lam, t);
    LV La{g()};
    KV l{1};
    for (int i = 1; i < 6; i++) La.push_back(pw(La.back(), la)), l.push_back(pmul(l.back(), num(la)));
    V a = one();
    for (int k = 0; k < 6; k++) a = mul(a, pw(ej[10 + k], rw[k]));
    u128 wx = R ? padd(R->X[0][0], l[3]) : 0;
    a = mul(Al, pw(a, wd));
    Word wh = opened(Hx, H), xw = opened(mul(pw(a, wh), La[3]), wx);
    KV q{num(rp[0]), num(rp[1]), num(rp[2]), num(rp[3])}, e4 = peq(&q[0], 4);
    V lo = one(), hi = one();
    for (int j = 0; j < 16; j++) { V y = pw(ej[j], xw), &s = j < 10 ? lo : hi; s = mul(s, y), both(P_X + j, y, pmul(wx, e4[j]), rj[0]); }
    V Z = pw(pw(shifts(rho, rn[7], rm, rd), wc), th);
    Z = mul(mul(Z, pw(Hc, be)), La[1]);
    u128 wz = R ? padd(pmul(c0, padd(pmul(H, R->beta), pmul(R->Z, R->theta))), l[1]) : 0, k0 = pmul(pmul(c0, H), ed);
    again(P_ZTOP, P_Z, both(P_Z, Z, wz, rj[0]), M - 8);
    V K = pw(Hc, wd), Kg = pw(K, cw(GAM)), su = one();
    for (int k = 0; k < 6; k++) both(P_T + k, pw(La[2], rw[k]), pmul(l[2], num(rw[k])), rj[0]), both(P_W + k, pw(Kg, ~rw[k]), pneg(pmul(pmul(k0, GAM), num(rw[k]))), rj[0]);
    for (int k = 0; k < 2; k++) { V y = pw(K, ~rw[6 + k]); u128 w = pneg(pmul(k0, num(rw[6 + k]))); su = mul(su, y), again(P_STOP + k, P_S + k, both(P_S + k, y, w, rj[0]), S_TOP); }
    V N = pw(pw(pw(tab[AT_M][0], wc), wd), tau);
    both(P_N, N, R ? R->wn : 0, rj[0]);
    pword[P_A] = opened(La[4], l[4]), pword[P_C] = opened(La[5], l[5]);
    su = pw(su, cw(T1));
    v = mul(mul(v, mul(b.frob(lo, 16), b.frob(hi, 17))), mul(su, pw(N, cw(B2))));
    if (R) { KV two(256); for (int i = 0; i < 64; i++) two[i] = (u128)1 << i; KV e[3] = {two, R->wm, R->wd}; bases(e); }
    return v;
  }
  u128 ring_plain() {
    Clear h = clear_head();
    u128 &v = h.v, *rho = h.rho, *rn = h.rn, rm[8], ri[12], rj[16];
    if (R) R->begin_m(0);
    for (auto &r : rm) { r = round(v, 2, [&](u128 *o) { R->coef_m(o); }); if (R) R->fold_m(r); }
    u128 u0 = pcut(b.recv(1, [&](u128 *o) { R->begin_norm(), *o = R->norm(); })[0]), u = u0;
    for (auto &r : ri) { r = round(u, 2, [&](u128 *o) { o[0] = o[1] = o[2] = 0, R->coef_norm(1, o); }); if (R) R->fold_norm(r); }
    u128 et = pcut(b.coin(3));
    v = padd(v, pmul(et, padd(u, pmul(et, u0))));
    if (R) R->begin_rows(et);
    for (int i = 0; i <= L; i++) { rj[i] = round(v, 3, [&](u128 *o) { R->coef_rows(o); }); if (R) R->fold_rows(rj[i]); }
    LV f = b.recv(4, [&](u128 *o) { for (int i = 0; i < 4; i++) o[i] = R->T[i][0]; });
    for (auto &a : f) a = pcut(a);
    b.zero(v != pmul(pmul(at(KV(h.e1, h.e2), rj + 6), at(KV(h.e2, rho), rj)), padd(padd(pmul(f[0], f[1]), f[2]), pmul(et, pmul(f[3], f[3])))), "rows");
    u128 la = pcut(b.coin(3)), l2 = pmul(la, la), l3 = pmul(l2, la);
    v = padd(padd(f[2], pmul(la, f[0])), padd(pmul(l2, f[1]), pmul(l3, f[3])));
    Ring w(PLAIN, A, 0, 0);
    w.rn.assign(rn, rn + 8), w.rm.assign(rm, rm + 8), w.rho.assign(rho, rho + 8), w.eta = folded_eta(rn, rm);
    Ring::columns(A, rho, w.Ab), Ring::waves(A, rn, rho, w.Tb, w.ct), w.weights(et);
    KV wi = peq(ri, 12);
    for (int i = 0; i < 4096; i++) wi[i] = padd(pmul(l3, wi[i]), i < 2560 ? w.wx[i] : w.wl[i - 2560]), v = padd(v, pmul(wi[i], i < 2560 ? 1 << 16 : 1 << 17));
    for (int i = 0; i < 512; i++) v = psub(v, pmul(w.wl[1536 + i], T1));
    v = padd(v, pmul(w.wn, B2));
    h_.assign(1 << BITS, 1);
    const Layout &Y = LAY[PLAIN];
    for (int s = 0; s < ROWS; s++) {
      u128 sg = s ? rj[0] : psub(1, rj[0]);
      auto put = [&](u128 k, int n, auto pos) { u128 a = gpow(pmul(k, sg)); for (int t = 0; t < n; t++, a = kmul(a, a)) h_[pos(t)] = a; };
      for (int i = 0; i < 256; i++) {
        for (int j = 0; j < 16; j++) put(wi[256 * j + i], j < 10 ? 17 : 18, [&](int t) { return Y.x(s, j, i, t); });
        for (int k = 0; k < 6; k++) put(pmul(w.wl[256 * k + i], M - GAM), 8, [&](int t) { return Y.w1(s, k, i, t); }), put(pmul(pmul(la, rho[k]), w.wm[i]), 14, [&](int t) { return Y.t1(s, k, i, t); });
        u128 a = padd(w.wz[i], pmul(l2, w.wc[i]));
        put(a, 3, [&](int t) { return Y.z0(s, i, t); }), put(pmul(a, M - 8), 1, [&](int) { return Y.z0(s, i, 3); });
        for (int k = 0; k < 2; k++) { a = pneg(w.wl[1536 + 256 * k + i]); put(a, 17, [&](int t) { return Y.s(s, k, i, t); }), put(pmul(a, S_TOP), 1, [&](int) { return Y.s(s, k, i, 17); }); }
      }
      put(w.wn, 64, [&](int t) { return Y.slack(s, t); });
    }
    y = peq(rj + 1, L);
    if (R) S->h = h_;
    return v;
  }
