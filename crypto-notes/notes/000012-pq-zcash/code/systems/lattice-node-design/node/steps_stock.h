// stock signer. lin(i,e): e=0 in linear row i of the lower half (1,920 rows). Include after steps_authority.h;
// step_stock runs BEFORE step_auth (it takes over S_SIG).
#if SJN
#error the stock signer needs -DSJN=0
#endif
static_assert(T_KEC == 10);
static W kp(int i) { return mac(sk::MP[0] + i); }
static W kl(int l, int r) { return lane(K0 + l, r); }
static F p2(int n) { return fpow(fu(2), n); }
static void sKec(const Sw& p) {
  using namespace sk;
  kprep();
  ar(0, 0);
  sets_prod(Z0, Z0);
  W ph = nw(wv<WKec>(p).ph), x[19];
  MUST(ph, ph, ph);
  for (int i = 0; i < 1920; i++) lin(i, mac(ME + i));
  for (int j = 0; j < 9; j++) {
    F a = F0, b = F0;
    kconst(0, j, a.l);
    kconst(1, j, b.l);
    W y = kl(lB, rC + j);
    EQ(y, ca(cm(ph, (b - a) * R2), a * R2));
  }
  {
    W a = kp(pZ), b = kp(pZ + 1);
    EQ(a + b, Z0);
  }
  {
    u8 b[18] = {0, 16};
    memcpy(b + 2, CTX, 16);
    W a = kp(pCt);
    MUST(ph, ca(a, -bitsF(b, 0, 144)), Z0);
    a = kp(pCp);
    W c = kp(pTl);
    MUST(ph, ca(cma(a, p2(180), c), -p2(177) - fu(124)), Z0);
  }
  for (int i = 0; i < 7; i++) {
    W a = kp(pOut + i), b = kp(pIn + i);
    x[i] = sel(ph, a, b);
  }
  out(0, cu(T_KEC));
  out(KE_PH, ph);
  out(KE_SD, hash(G_SD, x, 7));
  for (int i = 0; i < 19; i++) x[i] = kp(pW + i);
  out(KE_WD, hash(G_WD, x, 19));
  out(KE_MSG, kp(pMs));
  for (int i = 0; i < 3; i++) out(KE_TR + i, kp(pTr + i));
  // SampleInBall: accept/reject/over per byte, compaction by nibbles, then 60 reads and writes on four 64-digit limbs
  W n = cst(-fu(60)), ac[2] = {Z0, Z0}, S[4] = {Z0, Z0, Z0, Z0};
  for (int k = 0; k < 128; k++) {
    W r = kl(lT, bR + k), o = kl(lT, bO + k), b[2] = {kp(pN + 2 * k), kp(pN + 2 * k + 1)}, d = kp(pD + k),
      a = one() - r - o, z = cma(b[1], fu(16), b[0]);
    z = cma(one() + r, fu(256), n) - z - o - d;
    MUST(cm(o, fu(1024)), n, z);
    for (int h = 0; h < 2; h++) ac[h] = ac[h] + a * cma(ac[h], fu(15), b[h]);
    n = n + a;
  }
  EQ(n, Z0);
  for (int h = 0; h < 2; h++) {
    W s = Z0;
    for (int t = 0; t < 60; t++) s = cma(s, fu(16), kp(pJ + 2 * t + h));
    EQ(s, ac[h]);
  }
  static F c4[6];
  if (c4[0] == F0)
    for (int b = 0; b < 6; b++) c4[b] = p2(2 << b);
  W top = cst(p2(126));
  F c63 = p2(63), c126 = p2(126);
  for (int t = 0; t < 60; t++) {
    W j[8], w;
    F v = F1;
    for (int b = 0; b < 8; b++) j[b] = kl(lT, bJ + 8 * t + b);
    for (int b = 0; b < 6; b++) {
      W g = ca(cm(j[b], F1 - c4[b]), c4[b]);
      w = b ? w * g : g;
      if (j[b].v() != F0) v *= c4[b];
    }
    W iv = nw(v);
    MUST(w, iv, top);
    W a = sel(j[6], S[1], S[0]), b = sel(j[6], S[3], S[2]), y = kp(pY + t), g[4];
    a = sel(j[7], b, a);
    for (int i = 0; i < 4; i++) g[i] = kl(lG, qR + 4 * t + i);
    W gl = cma(g[1], c63, g[0]);
    MUST(a, w, cma(cma(cma(g[3], c63, g[2]), fu(4), y), c126, gl));
    W s = kl(lO, t), d = (one() + s - y) * iv, d1 = j[7] * d, d0 = d - d1, u = j[6] * d0, z = j[6] * d1;
    S[0] = S[0] + d0 - u;
    S[1] = S[1] + u;
    S[2] = S[2] + d1 - z;
    S[3] = cma(y, p2(8 + 2 * t), S[3] + z);
  }
  for (int i = 0; i < 4; i++) out(KE_C + i, S[i]);
}
static void sAlg(const Sw& p) {
  using namespace sk;
  auto& w = wv<WSig>(p);
  ar(1, 1);
  sets_prod(Z0, Z0);
  for (int J = 0; J < 2; J++) {
    TIE(J, 0, cu(T_KEC));
    TIE(J, KE_PH, J ? Z0 : one());
  }
  TIE(1, KE_SD, H(0, KE_SD));
  sigalg();
  for (int q = 0; q < 4; q++) {
    W a = mac(MP[1] + pLc + q), b = mac(MP[1] + pLc + 4 + q);
    TIE(1, KE_C + q, dbl(b, a));
  }
  for (int J = 0; J < 2; J++) {
    W x[19];
    for (int g = 0; g < 19; g++) {
      x[g] = Z0;
      for (int j = 0; j < 4; j++)
        if (J || j || g > 7) x[g] = cma(mac(MP[1] + 19 * (4 * J + j) + g), p2(!J && !j && g == 8 ? 32 : 60 * j), x[g]);
    }
    TIE(J, KE_WD, hash(G_WD, x, 19));
  }
  W k[4] = {sigkey()}, t, idx;
  for (int i = 0; i < 3; i++) k[1 + i] = H(0, KE_TR + i);
  W alg = cu(ALG_S), ak = sigpol(w, hash(G_KS, k, 4), alg, t, idx), nd = abits(au::bN, 4);
  EQ(t, nd + one());
  out(0, cu(T_OK));
  W g = nw(w.msg);
  TIE(0, KE_MSG, hash(G_MS, {g, ak}));
  out(AO_MSG, g);
  out(AO_AK, ak);
  out(AO_NEED, nd);
  out(AO_LAST, idx + one());
  out(AO_NEW, one());
}
// add the single signer of child 1 to child 0: n=0 continues ak1, n=1 opens a new policy
static void sOj(const Sw& p) {
  ar(1, 1);
  sets_prod(Z0, Z0);
  TIE(0, 0, cu(T_OK));
  TIE(1, 0, cu(T_OK));
  TIE(1, AO_NEW, one());
  W m = H(0, AO_MSG), n = nw(wv<WOj>(p).n), c = one() - n, a = H(0, AO_NEED), ak = H(1, AO_AK), l = H(1, AO_LAST), h[4];
  TIE(1, AO_MSG, m);
  MUST(n, n, n);
  for (int i = 0; i < 4; i++) h[i] = H(0, AO_AK + i);
  MUST(c, h[0] - ak, Z0);
  MUST(n, a, Z0);
  W a1 = a - one(), nd = sel(n, H(1, AO_NEED), a1);
  RNG(nd, 4);
  RNG(c * (l - H(0, AO_LAST) - one()), 4);
  out(0, cu(T_OK));
  out(AO_MSG, m);
  out(AO_AK, ak);
  for (int i = 1; i < 4; i++) out(AO_AK + i, sel(n, h[i - 1], h[i]));
  out(AO_NEED, nd);
  out(AO_LAST, l);
}
static bool step_stock(const Sw& p) {
  if (p.id == S_KEC) sKec(p);
  else if (p.id == S_SIG) sAlg(p);
  else if (p.id == S_SJOIN) sOj(p);
  else return 0;
  return 1;
}
