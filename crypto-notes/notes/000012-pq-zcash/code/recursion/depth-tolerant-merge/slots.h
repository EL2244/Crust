// The claims of the two kinds of slot, as the program evaluates them. Terms whose weights are
// all own weights enter through oROW and oCOEF; weights.h says what these collect.
enum NodeExp {
  eT = 1,      // the fold of the commitments
  eY,          // of the values at r
  eV,          // of the denominator tests
  eTAB,        // the tables
  eSYM,        // the symbol
  eBIT,        // the bit test (shared)
  ePRE = 7,    // prehashes of five pages
  eB2 = 12,    // B_2 in three rounds
  eB3 = 15,    // B_3 in three rounds
  eWP = 18,    // word tests on p,
  eWO,         // on o_n
  eWE,         // and on e_n
  eOUT,        // hash outputs against the digests
  eG = 24,     // ranges of the child's g, two to a claim
  eSL = 36,    // bounds on the child's norms
  eVR = 60,    // ranges of the child's v
  eAC = 76,    // autocorrelations
  eX = 83,     // the bases X
  eGATE = 84,  // ab = c in two wire columns
  eONE = 86    // I_one = 1
};
enum LeafExp {
  kT,        // (L3), commitments
  kU,        // (L3), combinations
  kF,        // (L3), quadratic form
  kL4,       // (L4)
  kPRE1,     // bits of A' M_{<384}
  kPRE2,     // bits of A' M
  kACP,      // autocorrelation of the page
  kAC2,      // and of the leaf's rows of Z_2
  kB2 = 10,  // B_2 in two rounds
  kB3 = 12,  // B_3 in two rounds
  kWP = 14,  // word tests on p,
  kWO = 16,  // on o_n
  kWE = 18,  // and on e_n
  kOUT = 20  // nine words of the digests
};
static inline int leaf_exp(int n, int k) { return 64 * (n + 1) + k; }

template <class B> void Describe<B>::node(int z) {
  const int j0 = 12 * z;
  V one = own(oONE), X[NX], mx[NGEO], t, c, u;
  for (int x = 0; x < NX; x++) X[x] = b.copied_base(*this, z, x);
  if (B::scalar)
    for (int k : {0, 2}) {  // (V1)
      V a = X[COPIED[k]];
      for (int i = 0; i < (k ? 7 : 4); i++) a = b.mul(a, a);
      b.zero(a - X[COPIED[k + 1]], 1);
    }
  auto geo = [&](int base, int e, int n, int st) {
    if constexpr (B::scalar)
      return b.div(by(X[e], oRINV, -1, st * n) - one, by(X[base], oRINV, -1, st) - one);
    else return b.geo(X[base], n, st);
  };
  auto ker = [&](const V& v, const V& e, int n, int g) {
    if constexpr (B::scalar)
      return one + b.div(by(v, oRHO, -1, g, n) - by(e, oRHO, -1, g, 1), own(oRHO, -1, g, 1) - v);
    else return b.kernel(v, n, g);
  };
  for (int y = gXI; y < NGEO; y++) mx[y] = geo(GEO[y].b, GEO[y].e, GEO[y].n, GEO[y].stride);
  for (int y = 0; y < gXI; y++) mx[y] = b.mul(mx[gXI], geo(bSG, GEO[y].e2, GEO[y].n2, 128));
  V nu648 = b.mul(X[bNU324], X[bNU324]), num = b.mul(nu648, nu648);
  V x32 = b.mul(X[bXI16], X[bXI16]), x64 = b.mul(x32, x32);

  // (b), (c): the fold, the tables and the symbol
  V zx = Y(j0, gXIK) + Y(j0 + Z1, gXIK) * K(64), C[P], psi;
  t = b.mul(ker(X[bR], X[bRM], M, 0), tau(zx, eY, 1) + tau(Tall, eTAB, 1));
  for (int a = 0; a < 16; a++) psi = psi + by(mc(sRING, z, row_psi1(a)), oL16, -1, a);
  t = t + b.mul(b.mul(psi, mc(sC81, z)), tau(zx, eV));
  if (!b.sealed) {
    int y = gSYM + z;
    u = b.mul(Y(j0 + MC, y) + Y(j0 + M2, y) * TT[1] + Y(j0 + M3, y) * TT[2], X[bA128M]);
    u = u + Y(j0, y) + Y(j0 + Z1, y) * K(64) + Y(j0 + MA, y) * TT[1] + Y(j0 + MB, y) * TT[2];
    t = t + b.mul(ker(X[bA], X[bAM], M, 0), tau(u, eSYM, 1));
  }
  V st, sy[2];
  for (int j = 0; j < P; j++) {
    C[j] = mc(sRING, z, row_c(j));
    st = st + b.mul(C[j], YF(j0 + MA + j / 16, j % 16));
    sy[j % 2] = sy[j % 2] + b.mul(C[j], YF(j0 + M3, j / 2));
  }
  t = t + by(st, oCOEF, z, cFT) + by(sy[0], oCOEF, z, cFY0) + by(sy[1], oCOEF, z, cFY1);

  // (d)-(f): bit columns
  u = by(T[T_B2], oROW, z, rS2) + by(T[T_B3], oROW, z, rS3) + own(oROW, z, rA0);
  t = t + b.mul(u, Y(j0 + B0, gXIK)) + by(Y(j0 + B1, gXIK), oROW, z, rA1);
  t = t + by(fix(P3, (j0 + B0) / 2, 0, fBITS), oROW, z, rSL);

  // (g): sites of the child's program on its page M_c
  V kx, knu = ker(X[bNU], num, M, 0) - by(X[bLNU], oLROW, -1, NONCE_ROW, 1), sx, snu;
  if constexpr (B::scalar) {
    V top = by(X[bR], oBASE, -1, bRM), low = by(X[bRM], oBASE, -1, bR), k[24];
    for (int e = 0; e < 24; e++)
      k[e] = one + b.div(top * K(om[e]) - low, own(oBASE, -1, bR) - X[bR] * K(om[e]));
    kx = horner(k, 24, X[bSG]);
  } else kx = b.shift_kernel(X[bR], X[bSG]);
  V k81[2] = {ker(X[bR16], X[bRM], 81, 0), ker(X[bR16], X[bRM], 81, 1)};
  V k81hi = b.mul(k81[1], x64);
  for (int s = 0; s < 2; s++) {
    V g[4];
    for (int n = 0; n < 4; n++) {
      int pos = 4 * s + n;
      g[n] = Y(j0 + MC, gLANE16 + z, 16 * pos);
      snu = snu + by(g[n], oSITE, z, sMB, pos);
      sx = sx + by(g[n], oSITE, z, sXS, pos) + by(Ycell(j0 + MC, 16 * pos + 14), oSITE, z, sXB, pos);
    }
    u = own(oROW, z, rLO + s) + by(x64, oROW, z, rHI + s);
    u = u + by(k81[0], oSITE, z, sC81, s, 0) + by(k81hi, oSITE, z, sC81, s, 1);
    t = t + b.mul(u, horner(g, 4, X[bXI16]));
  }
  t = t + b.mul(kx, sx) + b.mul(knu, snu);
  // sites on the other pages, one product for each group
  for (int y = -1; y < NGEO; y++) {
    u = V();
    for (auto& g : GROUPS)
      if (g.first[2] == y) {
        int pg = g.first[0], la = g.first[1];
        u = u + by(YF(j0 + page_column(pg, la), la % 16), oCOEF, z, pg, la, y);
      }
    t = t + (y < 0 ? u : b.mul(u, mx[y]));
  }
  // wires
  V I = b.sealed ? b.public_copy() : YK(j0 + U0, 9);
  for (int k = 0; k < 2; k++) {
    V wa = YK(j0 + U0 + k, 0), wb = YK(j0 + U0 + k, 3), wc = YK(j0 + U0 + k, 6);
    t = t + by(wa, oROW, z, rWa + k) + by(wb, oROW, z, rWb + k) + by(wc, oROW, z, rWc + k);
    t = t + by(b.mul(wa, wb) - wc, oROW, z, rGATE + k);
    if (k == 0) {
      t = t + by(b.mul(I, wa) + b.mul(wc, wb), oSITE, z, sHL);
      u = b.mul(wa, wa - one + b.mul(X[bSG], wb) * K(2));
      t = t + by(b.mul(u, ker(X[bNU], X[bNU324], 324, 0)), oSITE, z, sQH);
    } else t = t + by(b.mul(b.mul(wa, wa - one), ker(X[bNU], nu648, 648, 0)), oSITE, z, sQB);
  }
  t = t + by(I, oROW, z, rI);
  // (a): autocorrelations, and the constants
  for (int n = 0; n < 7; n++) t = t + tau(b.mul(Y(j0 + n, gXIK), Y(j0 + n, gXINVK)), eAC + n);
  if (B::scalar) {
    V g[7], p[5], m[4];
    for (int n = 0; n < 7; n++) g[n] = acorr(12 * z + n);
    for (int n = 0; n < 5; n++) p[n] = geo_site(PA, j0 + MA + n, 0, gT3);
    V tv = own(oTAU, -1, 1);
    c = tau(horner(g, 7, tv), eAC) + tau(horner(p, 5, tv), ePRE) + own(oCONST, z);
    c = c + tau(geo_site(PA, j0, 0, gT8) + geo_site(PA, j0 + Z1, 0, gT8) * K(64), eT);
    c = c + tau(geo_site(PA, x_lane(z), 0, gXNX), eX);
    for (int n = 0; n < 4; n++) m[n] = mc(sMB, 4 * z + n);
    b.zero(I + by(horner(m, 4, own(oTHETA)), oTHETA) - own(oFP, -1, 4 * z), 2);
  }
  finish(z, t, c);
}

template <class B> void Describe<B>::leaf(int z) {
  const int j0 = 12 * z;
  auto row = [&](const V& x, int k) { return by(x, oROW, 2, k); };
  V one = own(oONE), t, c, u, tv = own(oTAU, -1, 1);
  V y[4], yi[4];
  for (int n = 0; n < 4; n++) y[n] = Y(j0 + n, gXIK), yi[n] = Y(j0 + n, gXINVK);
  V zx = y[0] + y[1] * K(32) + y[2] * K(1024), zi = yi[0] + yi[1] * K(32) + yi[2] * K(1024);
  V onz = own(oROW, 2, lZ) + row(TA, lTA), onx = own(oROW, 2, lERR);  // weights on Z and on Z_x
  V quad, withB, withV, per[4], pages[4], acp[4], cst[4];
  for (int n = 0; n < 4; n++) {
    int pos = 4 * z + n, la = x_lane(z, n), o = x_off(n, 0), pc = j0 + PG + n;
    V X[27], C[5], sum, a, s, v = one;
    for (int x = 0; x < 27; x++) X[x] = fix(PA, la, o + 3 * x, fEXT);
    for (int j = 1; j <= 4; j++) {
      C[j] = geo_site(PA, la, x_off(n, j), gXI);
      sum = sum + C[j];
      V cn = b.mul(C[j], X[X_NUINV + j - 1]);
      v = v + cn, a = a + (j == 1 ? cn : b.mul(C[j], X[X_A + j - 2])), s = s + b.mul(C[j], X[X_S + j - 1]);
    }
    // lambda^* and (sigma lambda' - J)^* at xi, as geometric quotients
    V rho = by(X[X_XI], oXI, -1, -1);
    V lam = b.div(by(X[X_XI115], oXI, -1, -115) - rho, rho - one);
    V all = b.div(by(X[X_XI128], oXI, -1, -128) - one, rho - one);
    V mu_ = b.mul(X[X_SIGMA], all - lam) - own(oXI, -1, 0, 1);
    // the weight k_i: a selector for the step times a geometric quotient
    V sel[8], geo;
    for (int l = 0; l < 8; l++) sel[l] = own(oL36, -1, 4 * l + n);
    V H = horner(sel, 8, X[X_TAU]), S = b.mul(H, X[X_TAU]);
    if constexpr (B::scalar)
      geo = b.div(by(X[X_KAPPA36], oRHO, -1, n, 36) - one, by(X[X_KAPPA], oRHO, -1, n, 1) - one);
    else geo = b.row_geo(X[X_KAPPA], n);
    V e2 = own(oTAU, -1, leaf_exp(n, kF)), kw = b.mul(b.mul_low(S, geo), e2), al = b.mul(b.mul(a, lam), e2);
    quad = quad + kw, withB = withB + b.mul(S, al), withV = withV + b.mul(H, al);
    onz = onz + b.mul(kw, b.mul(sum, mu_)) + row(s, lSIGN + n);
    onz = onz + row(mc(sXS, pos) + by(mc(sXB, pos), oXI, -1, 0, 2), lXS + n);
    u = b.mul(v - by(C[1], oXI, -1, -64), T[T_U]) + b.mul(C[2] - by(C[3], oXI, -1, -64), T[T_U + 1]);
    onx = onx + row(TAx + tau(u + b.mul(C[4], T[T_U + 2]), kF), lSX + n);
    // the messages on the page
    V F[16], br = own(oROW, 2, lW), l4 = own(oROW, 2, lL4);
    for (int k = 0; k < 16; k++) F[k] = YF(pc, k);
    V G = horner(F, 16, own(oBASE, -1, bXI));
    for (int i = 1, p = 0; i <= 4; i++) {
      u = own(oROW, 2, lW + i);
      for (int j = i; j <= 4; j++) u = u + row(C[j], lH + p++);
      br = br + b.mul(C[i], u), l4 = l4 + row(X[X_NU + i - 1], lL4 + i);
    }
    per[n] = b.mul(G, br) + b.mul(F[0], l4);
    t = t + row(G, lWIN + n);
    int qc = j0 + U0 + n / 2, q0 = 8 * (n % 2);
    for (int k = 0; k < 5; k++) per[n] = per[n] + by(YF(qc, q0 + k), oCOEF, 2, k);
    per[n] = per[n] + by(YK(qc, q0 + 5), oCOEF, 2, 5);
    pages[n] = Y(pc, gXIK);
    per[n] = per[n] + tau(b.mul(pages[n], Y(pc, gXINVK)), kACP);
    if (B::scalar) {
      V w[9], f[6];
      for (int k = 0; k < 9; k++) w[k] = fix(PA, la, o + 3 * X_DIG + k, fONE);
      V low[5] = {X[X_L4], V(), geo_site(PA, pc, 0, gT3), acorr(12 * z + 4 + n), acorr(12 * z + 8 + n)};
      cst[n] = tau(low[0], kL4) + tau(horner(low + 2, 3, tv), kPRE2) + tau(horner(w, 9, tv), kOUT);
      f[0] = geo_site(PA, la, o, gXI), f[5] = mc(sMB, pos);
      for (int j = 1; j <= 4; j++) f[j] = C[j];
      b.zero(horner(f, 6, own(oTHETA)) - own(oFP, -1, pos), 2);
    }
  }
  V t64 = own(oTAU, -1, 64);
  t = t + b.mul(horner(per, 4, t64), t64) + b.mul(row(TAp, lPRE), horner(pages, 4, t64));
  t = t + b.mul(onz + b.mul(withB, T[T_B]) + row(withV, lV) + b.mul(quad, zi), zx);
  t = t + b.mul(onx + row(yi[ZX], lACX), y[ZX]) + b.mul(row(yi[Z2], lAC2), y[Z2]);
  for (int n = 0; n < 2; n++) {
    t = t + tau(b.mul(y[n], yi[n]), 1 + n);
    u = row(T[T_B2], lS2 + n) + row(T[T_B3], lS3 + n) + own(oROW, 2, lA + n);
    t = t + b.mul(u, Y(j0 + B0 + n, gXIK));
  }
  if (B::scalar) {
    V g[4];
    for (int n = 0; n < 4; n++) g[n] = acorr(12 * z + n);
    c = b.mul(horner(g, 4, tv), tv) + b.mul(horner(cst, 4, t64), t64) + own(oCONST, 2);
  }
  finish(z, t, c);
}
