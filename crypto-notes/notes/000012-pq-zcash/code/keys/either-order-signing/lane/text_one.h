// Steps 1 and 2 for the one-message scheme, as members of Text.
  V ring_top() {
    Head h = head();
    V v = h.v;
    Sg *rho = h.rho;
    Word rm[8], rd[8], rj[16], al[7], rw[8];
    if (R) R->begin_m();
    for (auto &r : rm) { r = eround(v, 2, [&](u128 *o) { R->coef_m(o); }); if (R) R->fold_m(num(r)); }
    if (R) R->begin_d();
    for (auto &r : rd) { r = eround(v, 2, [&](u128 *o) { R->coef_d(o); }); if (R) R->fold_d(num(r)); }
    LV as = b.recv(7, [&](u128 *o) { R->alphas(o); });
    Word mu = name(b.coin(4));
    V t = one();
    for (int j = 7; j--;) t = pw(mul(t, pw(g(), al[j] = name(as[j]))), mu);
    v = mul(v, t);
    if (R) R->begin_rows(num(mu));
    for (int i = 0; i <= L; i++) { rj[i] = eround(v, 3, [&](u128 *o) { R->coef_rows(o); }); if (R) R->fold_rows(num(rj[i])); }
    Word fa = sent(R ? R->X[0][0] : 0), fb = sent(R ? R->X[1][0] : 0), fl = sent(R ? R->X[2][0] : 0), fA = sent(R ? R->As[0] : 0);
    for (int k = 0; k < 8; k++) rw[k] = opened(rho[k], R ? R->rho[k] : 0);
    V H = carries(h.rn, rm, rd), lam = pw(g(), fl);
    SV mus{{pw(g(), mu)}};
    for (int j = 1; j < 7; j++) mus.push_back({pw(mus.back(), odd(j) ? ~mu : mu), odd(j)});
    Word wr = opened(efold(SV(rho, rho + 8), rj + 1), R ? at(R->rho, KV{num(rj[1]), num(rj[2]), num(rj[3])}.data()) : 0);
    V ps = pw(efold(mus, rj + 4), wr);
    for (int i = 0; i <= L; i++) if (!i || i > 6) ps = mul(ps, pw(ps, ~rj[i]));
    ps = pw(ps, fA);
    same(mul(times_e(h, rj, mul(pw(pw(b.frob(H, 13), ~fa), fb), lam)), ps), v, "rows");
    Word la = name(b.coin(3));
    t = pw(mul(pw(g(), fA), b.con(gpow(A_OFF))), la), t = pw(mul(t, pw(g(), fb)), la), v = mul(lam, pw(mul(t, pw(g(), fa)), la));
    tab[AT_M] = eeq8(rm), tab[AT_D] = eeq8(rd);
    u128 l1 = num(la), e0 = R ? pmul(R->H, R->wc[0]) : 0;
    V K = pw(H, opened(tab[AT_D][0], R ? R->wc[0] : 0)), La = pw(g(), la), sz = one(), su = one();
    for (int j = 0; j < 7; j++) {
      V y = pw(H, al[j]);
      u128 w = R ? pmul(R->H, R->al[j]) : 0;
      sz = mul(sz, y), again(P_ZTOP + j, P_Z + j, both(P_Z + j, y, w, rj[0]), Z_TOP);
    }
    for (int k = 0; k < 8; k++) {
      V y = pw(K, ~rw[k]);
      u128 w = pneg(pmul(e0, num(rw[k])));
      auto u = both(P_U + k, y, w, rj[0]);
      su = mul(su, y), again(P_UTOP + k, P_U + k, u, U_TOP), again(P_W + k, P_U + k, u, TWO_GAMMA2);
      both(P_T + k, pw(La, rw[k]), pmul(l1, num(rw[k])), rj[0]);
    }
    V L2 = pw(La, la);
    both(P_C, L2, pmul(l1, l1), rj[0]), pword[P_C + 1] = ~pword[P_C], pword[P_ROW + P_C + 1] = ~pword[P_ROW + P_C];
    pword[P_A] = opened(pw(L2, la), pmul(l1, pmul(l1, l1)));
    sz = pw(sz, cw(ZB));
    v = mul(v, mul(sz, pw(su, cw(UB - 1))));
    if (R) { KV e[3] = {{}, R->wm, R->wc}; bases(e); }
    return v;
  }
  u128 ring_plain() {
    Clear h = clear_head();
    u128 &v = h.v, *rho = h.rho, *rn = h.rn, rm[8], rj[16];
    if (R) R->begin_m();
    for (auto &r : rm) { r = round(v, 2, [&](u128 *o) { R->coef_m(o); }); if (R) R->fold_m(r); }
    if (R) R->begin_rows(0);
    for (int i = 0; i <= L; i++) { rj[i] = round(v, 3, [&](u128 *o) { R->coef_rows(o); }); if (R) R->fold_rows(rj[i]); }
    LV f = b.recv(3, [&](u128 *o) { for (int i = 0; i < 3; i++) o[i] = R->X[i][0]; });
    for (auto &u : f) u = pcut(u);
    b.zero(v != pmul(pmul(at(KV(h.e1, h.e2), rj + 6), at(KV(h.e2, rho), rj)), padd(pmul(f[0], f[1]), f[2])), "rows");
    u128 la = pcut(b.coin(3));
    v = padd(f[2], pmul(la, padd(f[0], pmul(la, f[1]))));
    Ring w(PLAIN, A, 0, 0); // the weights of the integers
    w.rn.assign(rn, rn + 8), w.rho.assign(rho, rho + 8), w.eta = folded_eta(rn, rm), w.Ab.resize(1792);
    for (int i = 0; i < 1792; i++) { PSum s; for (int k = 0; k < 8; k++) s.add(rho[k], A.at(k, i / 256)[i % 256]); w.Ab[i] = s.get(); }
    w.rm.assign(rm, rm + 8), w.weights();
    h_.assign(1 << BITS, 1);
    const Layout &Y = LAY[PLAIN];
    for (int i = 0; i < 1792; i++) v = padd(v, pmul(w.wz[i], ZB));
    for (int i = 0; i < 2048; i++) v = padd(v, pmul(w.wl[i], UB - 1));
    for (int s = 0; s < ROWS; s++) {
      u128 sg = s ? rj[0] : psub(1, rj[0]);
      auto put = [&](u128 k, int n, auto pos) { u128 u = gpow(pmul(k, sg)); for (int t = 0; t < n; t++, u = kmul(u, u)) h_[pos(t)] = u; };
      for (int i = 0; i < 256; i++) {
        for (int j = 0; j < 7; j++) put(w.wz[256 * j + i], 19, [&](int t) { return Y.z(s, j, i, t); }), put(pmul(w.wz[256 * j + i], Z_TOP), 1, [&](int) { return Y.z(s, j, i, 19); });
        for (int k = 0; k < 8; k++) {
          u128 u = w.wl[256 * k + i];
          put(u, 19, [&](int t) { return Y.u(s, k, i, t); }), put(pmul(u, U_TOP), 1, [&](int) { return Y.u(s, k, i, 19); });
          put(pmul(u, TWO_GAMMA2), 4, [&](int t) { return Y.w1(s, k, i, t); }), put(pmul(pmul(la, rho[k]), w.wm[i]), 10, [&](int t) { return Y.t1(s, k, i, t); });
        }
        u128 u = pmul(pmul(la, la), w.wc[i]);
        put(u, 1, [&](int) { return Y.ch(s, i, 0); }), put(pneg(u), 1, [&](int) { return Y.ch(s, i, 1); });
      }
    }
    y = peq(rj + 1, L);
    if (R) S->h = h_;
    return v;
  }
