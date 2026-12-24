// the node verifier as a circuit (run on values it is also the native verifier)
// The order of calls numbers the wires, and so fixes vk. C++ leaves open which operand it evaluates first, so in the
// circuit and the steps no operator or call has two operands that add wires: temporaries hold those that come first.
#pragma once
#include "circuit.h"
#include <algorithm>
#include "lane.h"
struct Out {
  W f, cnt, hdr, name, mb;
};
static W Lf(W r, W x) {
  W z = r * x;
  return W1 - r + z;
}
static W mul2(W a, W b, W c, W d) {
  W z = c * d;
  return a * b + z;
}  // ab+cd
static W pwm(const W* r, const W* x, int n, W* pre = 0) {
  W p = Lf(r[0], x[0]);
  if (pre) pre[1] = p;
  for (int b = 1; b < n; b++) {
    p = p * Lf(r[b], x[b]);
    if (pre) pre[b + 1] = p;
  }
  return p;
}
static W eqm(const W* a, const W* b, int n) {
  W p = W0;
  for (int i = 0; i < n; i++) {
    W t = dbl(a[i] * b[i], W1) - a[i] - b[i];
    p = i ? p * t : t;
  }
  return p;
}
static void sqs(W x, W* o, int n) {
  o[0] = x;
  for (int i = 1; i < n; i++) o[i] = o[i - 1] * o[i - 1];
}
static void pws(W x, W* o, int n) {
  o[0] = W1;
  o[1] = x;
  for (int i = 2; i < n; i++) o[i] = o[i - 1] * x;
}
static void eqt(const W* r, int n, W* o) {
  o[0] = W1 - r[0];
  o[1] = r[0];
  for (int b = 1; b < n; b++)
    for (int i = 0; i < 1 << b; i++) {
      o[i + (1 << b)] = o[i] * r[b];
      o[i] = o[i] - o[i + (1 << b)];
    }
}
static W horner(const W* c, int n, W x) {
  W s = c[n - 1];
  for (int i = n - 2; i >= 0; i--) s = s * x + c[i];
  return s;
}
static W scround(Sp<W>& sp, const F* m, int dg, W& cl, W sg, W ex = W0) {
  W c[7], a[7];
  a[dg] = ex;
  W s = W0;
  for (int i = 0; i < dg; i++) {
    a[i] = nvar(m[i]);
    c[i ? i + 1 : 0] = a[i];
    s = s + a[i];
  }
  c[1] = cl - s - a[0];
  sp.ab(a, dg + 1);
  W r = sp.sq() + sg;
  cl = horner(c, dg + 1, r);
  return r;
}
static W bitsum(const W* b, int n) {
  W s = b[n - 1];
  for (int i = n - 2; i >= 0; i--) s = dbl(s, b[i]);
  return s;
}
static W rdel(const W* V) {
  F c = fu(256);
  W s = V[31];
  for (int i = 30; i >= 0; i--) s = cma(s, c, V[i]);
  return cm(s, raw(1));
}
static W rd16(const W* V) {
  F c = fu(16);
  W s = V[63];
  for (int i = 62; i >= 0; i--) s = cma(s, c, V[i]);
  return cm(s, raw(1));
}
static void xab(Sp<W>& sp, const W* t, W ma, int n) {
  Sp<W> q = sp;
  for (; n--; t += 11) q.ab(t, 11);
  for (int i = 0; i < PW; i++) sp.s[i] = sp.s[i] + ma * (q.s[i] - sp.s[i]);
}
static void mubeta(W x, const W* mu, const W* be, W& a, W& b) {
  W p[33];
  B.pin++;
  pws(x, p, 33);
  B.pin--;
  W c[5] = {ip(mu, p, 32), ip(mu + 32, p, 32), ip(mu + 64, p, 32), ip(mu + 96, p, 32),
            SM > 136 ? ip(mu + 128, p, SM - 128) : horner(mu + 128, SM - 128, x)},
    d[2] = {ip(be, p, 32), ip(be + 32, p, 32)};
  a = horner(c, 5, p[32]);
  b = horner(d, 2, p[32]);
}
extern F C5_96;
extern int8_t CH[2][NCE * 96];
static W HW[2][16];
static Out verify(int I, const Obj& o, W f, W vk, W ma, const W* T1) {
  B.tag = I;
  static W g1[8192], g3[4096], ch[K][64], vh[K][64];
  int X = 1024 * I;
  for (int e = 0; e < SG + NSG; e++) {
    int x = gpos(e);
    g1[e] = evar(3 * I + (x >> 12), x & 4095, o.G1[x]);
  }
  for (int e = TO; e < TO + NID; e++) g1[e] = evar(3 * I + 1, e & 4095, o.G1[e]);
  memcpy(HW[I], g1 + HO, 64);
  const W* pa = g1 + PA;
#ifndef NOPAD
  for (int e = PA; e < PS; e++) g1[e] = evar(3 * I + 1, e & 4095, o.G1[e]);
  for (int c = 0; c < 3; c++)
    for (int i = 0; i < 8; i++) {
      int e = i + (c > 1 ? O0 + 320 : c ? PS : RZ);
      musteq(C_PIN, evar(3 * I + c, e & 4095, c < 2 ? o.G1[e] : o.G3[e]), W0);
    }
#endif
  for (int e = 0; e < O0 + 320; e++) g3[e] = evar(3 * I + 2, e, o.G3[e]);
  W uy[256], T[256], Z[192];
  for (int e = 0; e < 256; e++) uy[e] = evar(6, X + X_Y + e, o.Uy[e]);
  for (int e = 0; e < 256; e++) T[e] = I ? T1[e] : evar(6, X + X_T + e, o.T[e]);
  const W *ms[2] = {g1 + MO, g1 + MO + 64}, *V = g3, *mu = g3 + 64 * K, *be = mu + SM, *sg = g1 + SG, mb = ms[0][M_MB],
          nb = W1 - mb;
  must(C_MODE, f * mb, nb, W0);
  {
    W s = W0;
    for (int i = TO; i < TO + NID; i++) {
      must(C_TB, g1[i], g1[i], g1[i]);
      s = s + g1[i];
    }
    must(C_TS, f, s - nb, W0);
  }
  Sp<W> sp(ma);
  sp.abT(T);
  sp.abT(T + 64);
  if (!I) xab(sp, T1 + 256, ma, 2);
  F h[NZ];
  W hw[NZ];
  for (int e = 0; e < NZ; e++) {
    hw[e] = sp.sq();
    h[e] = hw[e].v();
  }
  HOOK_IN(IN_ZWORDS, h, 0);
  u64 ze[3 * DD];
  zbits(h, ze);
  {
    F c62 = fu(1ULL << 62), c4 = fu(4);
    W l = lohi(786 + 3 * I, 0, fbits(h[34], 192, 62));
    for (int i = 1; i >= 0; i--) l = cma(l, c62, lohi(784 + 3 * I + i, 0, fbits(h[34], 68 + 62 * i, 62)));
    for (int e = 33; e >= 0; e--) {
      W a[4], b[4];
      for (int i = 0; i < 4; i++) {
        int q = 4 * e + i, w = zrow(I, q);
        a[i] = lohi(w, 0, ze[q] & (~0ULL >> 2));
        b[i] = lohi(w, 1, ze[q] >> 62);
      }
      W s = cma(cma(b[2], c4, b[1]), c4, b[0]);
      for (int i = 3; i >= 0; i--) s = cma(s, c62, a[i]);
      musteq(C_ZBITS, cm(s, raw(1)), hw[e]);
      l = cma(l, c4, b[3]);
    }
    musteq(C_ZBITS, cm(l, raw(1)), hw[34]);
  }
  sp.abT(T + 128);
  W eta = sp.sq() + sg[0], tau = sp.sq() + sg[1], ga = sp.sq() + sg[2];
  {
    F z[192];
    zeval(ze, eta.v(), z);
    HOOK_IN(IN_ZETA, z, 0);
    for (int e = 0; e < 64; e++) Z[e] = evar(6, X + X_Z + e, z[e]);
  }
  W ga1 = ga * ga, ga2 = ga1 * ms[0][M_F], ga3 = ga1 * ga * ms[1][M_F],
    cl = on(C_REG1) ? mul2(ga2, ms[0][M_V], ga3, ms[1][M_V]) : W0, rx[LX], r[LN], sc[32], gx;
  for (int i = 0; i < 32; i++) sc[i] = nvar(o.sc[i]);
  for (int b = 0; b < LX; b++) rx[b] = scround(sp, o.m1[b], 6, cl, sg[3 + b], b < 11 ? sc[21 + b] : W0);
  sp.ab(sc, 21);
  W al = sp.sq() + sg[18], g = sp.sq() + sg[19], t2 = sp.sq() + sg[20];
  {
    W tq[LX];
    sqs(tau, tq, LX);
    tq[14] = tq[14] * nb;
    W hi = pwm(rx + 5, tq + 5, 10), lo = pwm(rx, tq, 5);
    W d2 = sc[0] * sc[0], z = ga * (sc[4] * sc[5] - sc[6]), y = sc[1] * sc[2],
      e = hi * (lo * (d2 * d2 * sc[0] + y - sc[3]) + z);
    if (on(C_REG1))
      for (int J = 0; J < 2; J++) {
        z = horner(sc + 7 + 7 * J, 7, ms[J][M_AL]);
        e = e + (J ? ga3 : ga2) * eqm(ms[J] + M_RX, rx, LX) * z;
      }
    gx = HOOK_KEEP(LAST_GX, cl - e);
  }
  W gp[17], e[65], q[13];
  pws(g, gp, 17);
  gp[16] = gp[16] * nb;
  gp[13] = gp[13] * nb;
  gp[14] = gp[14] * nb;
  for (int i = 1; i < 5; i++) gp[i] = gp[i] * ms[~i & 1][M_F];
  gp[7] = gp[7] * nb;
  gp[8] = gp[8] * nb;
  pws(eta, e, 65);
  for (int b = 0; b < 7; b++) q[b] = e[1 << b];
  for (int b = 7; b < 13; b++) q[b] = q[b - 1] * q[b - 1];
  W e768 = q[9] * q[8], e1280 = q[10] * q[8], oV[2] = {q[11], q[12]}, e960 = e768 * (q[7] * q[6]), zV[2][64],
    nu0 = W1 - nb * ms[0][kpos(U_0)], o0f = q[11] * ms[0][M_F] * nu0, nu1 = W1 - ms[0][kpos(U_1)],
    o1f = q[12] * ms[1][M_F] * nu1,
    nl = W1 - ms[0][kpos(F_L)] * nb, mq[2] = {ms[0][kpos(Q_M0)] * nb, ms[0][kpos(Q_M1)]};
  F c256 = fu(256);
  auto ev = [&](const W* u) {
    W c[8];
    for (int i = 0; i < 8; i++) c[i] = ip(u + 32 * i, e, 32);
    return horner(c, 8, e[32]);
  };
  W e2560 = q[11] * q[9], e5632 = q[12] * q[10] * q[9];
  W la[2] = {ms[0][M_F], mb + nb * ms[1][M_F]}, oL[2] = {oV[0] * la[0], oV[1] * la[1]}, qL = q[10] * la[1], lN = nb;
  auto gN = [&](W x) { return LANY & 16 ? lN * x : x; };
  for (int i = 0; i < NID; i++)
    if (LUSE[i] & 16) lN = lN - g1[TO + i];
  e5632 = gN(e5632);
  {
    W rhs = W0, x[2] = {W0, W0}, s[3][2];
    for (int J = 0; J < 2; J++) {
      W u[256];
      if (on(C_REC)) {
        for (int i = 0; i < 256; i++) u[i] = cma(g1[512 * J + 256 + i], c256, g1[512 * J + i]);
        x[J] = ev(u);
      }
      {
        int n0 = on(C_MSG) ? 0 : 32;
        for (int i = 0; i < 64; i++) u[i] = i >> 1 == 24 ? W0 : ms[J][i];
        if (!J) u[M_ONE] = W1;
        B.pin++;
        W t = e960 * ip(u + n0, e + n0, 64 - n0);
        B.pin--;
        rhs = rhs + (J ? t * q[10] : t);
      }
      if (on(C_PLINK)) {
        W z = e768 * ev(g1 + 256 * (jG + 3 * J + 2)), y = q[8] * ev(g1 + 256 * (jG + 3 * J + 1));
        rhs = rhs + oL[J] * (ev(g1 + 256 * (jG + 3 * J)) + y + z);
      }
    }
    for (int i = 0; i < 6; i++) s[i / 2][i & 1] = ev(g1 + 256 * (jS + i));
    W nn = s[2][0] + q[8] * s[2][1], rp = x[1] * ms[1][M_F],
      rb = on(C_REC) ? cma(s[0][1], fu(1 << 20), cma(s[0][0], fu(1 << 16), cm(x[1], fu(16)))) : W0;
    if (on(C_SLINK)) {
      W q0 = q[8] + mq[0] * (W1 - q[8]), q1 = q[8] + mq[1] * (W1 - q[8]),
        z = o1f * mul2(nl, s[1][0], q1, s[1][1]);
      rp = rp + o0f * mul2(nl, s[0][0], q0, s[0][1]) + z;
      rb = rb + q[10] * oV[0] * nn;
    }
    rp = rp * q[10];
    W z = mb * (rb - rp);
    rhs = rhs + x[0] * la[0] + rp + z;
    if (on(C_NLINK)) rhs = rhs + e5632 * nn;
    W a[16], b[16];
    int n = 0;
    if (on(C_FIN1)) {
      a[n] = gp[11];
      b[n++] = gx;
    }
    if (on(C_RM)) {
      a[n] = gp[12];
      b[n++] = sc[24];
    }
    for (int J = 0; J < 2; J++) {
      if (on(C_REG2)) {
        a[n] = gp[1 + J];
        b[n++] = horner(sc + 7 + 7 * J, 7, al);
      }
      if (on(C_REGB)) {
        a[n] = gp[3 + J];
        b[n++] = ms[J][M_VB];
      }
    }
    a[n] = gp[5];
    b[n++] = rhs;
    if (on(C_SETY))
      for (int i = 0; i < 3; i++) {
        a[n] = gp[7 + i];
        b[n++] = sc[21 + i];
        a[n] = gp[13 + i];
        b[n++] = sc[25 + i];
      }
    if (on(C_UV)) {
      a[n] = gp[16];
      b[n++] = horner(sc + 28, 4, g);
    }
    z = ip(a, b, n);
    cl = horner(sc, 7, al) + z;
  }
  for (int b = 0; b < LN; b++) r[b] = scround(sp, o.m2[b], 3, cl, sg[21 + b]);
  if (!I) xab(sp, T1 + 278, ma, 1);
#ifdef NOCAP
  W no = nvar(o.nonce);
  sp.abT(T + 192, &no);
  W rho = sp.sq() + sg[32];
  W *cd = ch[0], two = W1 + W1;
  for (int x = 0; x < NCE; x++) {
    W hq = sp.sq() + sg[33 + x], s = W0, tb[31];
    F hv = hq.v();
    HOOK_IN(IN_CWORD, &hv, 0);
    u64 t;
    int8_t* d = CH[I] + 96 * x;
    cdig(hv, d, t);
    for (int i = 95; i >= 0; i--) {
      W b0 = nbit(d[i] == 1 || d[i] > 2), b1 = nbit(d[i] > 1), b2 = nbit(d[i] == 4), w = dbl(b1, b0 + b2);
      s = m5(s, w);
      d[i] -= 2;
      if (96 * x + i < 64 * K) cd[96 * x + i] = w - two;
    }
#else
  W no = nvar(o.nonce);
  sp.abT(T + 192, &no);
  W rho = sp.sq() + sg[32];
  W *cd = ch[0], two = W1 + W1, wa[K + 1] = {}, wb[K + 1] = {};
  for (int x = 0; x < NCE; x++) {
    W hq = sp.sq() + sg[33 + x], s = W0, tb[31];
    F hv = hq.v();
    HOOK_IN(IN_CWORD, &hv, 0);
    u64 t;
    int8_t* d = CH[I] + 96 * x;
    cdig(hv, d, t);
    for (int i = 95; i >= 0; i--) {
      int j = (96 * x + i) >> 6;
      W b0 = nbit(d[i] > 2), b1 = nbit(d[i] > 3), b2 = nbit(d[i] < 2 && W1.v() != F0),
        b3 = nbit(d[i] < 1 && W1.v() != F0), w = b0 + b1;
      w = w - b2;
      w = w - b3;
      s = m5(s, w);
      d[i] -= 2;
      if (j < K) {
        cd[96 * x + i] = w;
        wa[j] = wa[j] + b0;
        wa[j] = wa[j] + b2;
        wb[j] = wb[j] + b1;
        wb[j] = wb[j] + b3;
      }
    }
    static const F c2 = (C5_96 - F1) * inv(fu(2));
    s = ca(s, c2);
#endif
    int top = t >> 31 != 0;
    if (top) t -= MT - (1ULL << 31);
    for (int i = 0; i < 31; i++) tb[i] = nbit(t >> i & 1);
    W tl = bitsum(tb, 31), tt = cma(nbit(top), fu(MT - (1ULL << 31)), tl);
    musteq(C_CBITS, cm(cma(tt, C5_96, s), raw(1)), hq);
  }
#ifndef NOCAP
  for (int j = 0; j < K; j++) {
    W w = cma(wb[j], fu(3), wa[j]), b[8];
    u64 v = CCAP - (w.v() * raw(1)).l[0];
    for (int i = 0; i < 8; i++) b[i] = nbit(v >> i & 1 && W1.v() != F0);
    W cap = cm(W1, fu(CCAP));
    musteq(C_LC, bitsum(b, 8) + w, cap);
  }
#endif
  // closing equation of the row sumcheck
  {
    W E[S], ES[12], a[32], b[32], lo[64], hi[32], pe[12];
    int n = 0;
#ifdef NOPAD
    auto up = [&](W x, const W*) { return x; };
#else
    W th[4] = {W1, r[0], W0, W0};
    for (int t = 1; t < LN; t++) {
      u64 m = 1ULL << t;
      F c1 = fu(m), c2 = fu(m * (m - 1) / 2), c3 = fu(m * (m - 1) * (m - 2) / 6);
      W x = cma(th[2], c1, cma(th[1], c2, cm(W1, c3)));
      th[3] = th[3] + r[t] * x;
      x = cma(th[1], c1, cm(W1, c2));
      th[2] = th[2] + r[t] * x;
      th[1] = cma(r[t], c1, th[1]);
    }
    auto up = [&](W x, const W* y) {
      x = x - y[0];
      for (int i = 1; i < 4; i++) x = x - y[i] * th[i];
      return x;
    };
#endif
    for (int s = 0; s < SE; s++) {
      E[s] = up(rdel(V + 64 * jG + 32 * s), pa + 4 * s);
      E[s] = cB[s] < 0 ? E[s] * nb : E[s] + mb * (rd16(V + 64 * cB[s]) - E[s]);
    }
    for (int u = 0; u < 64; u++) E[SE + u] = V[64 * jQ + u];
    for (int s = 0; s < 12; s++) ES[s] = rdel(V + 64 * jS + 32 * s);
    for (int J = 0; J < 2; J++)
      for (int u = 0; u < 64; u++) zV[J][u] = cma(V[128 * J + 64 + u], c256, V[128 * J + u]);
    for (int u = 0; u < 64; u++)
      zV[0][u] =
          zV[0][u] + mb * cma(V[64 * jS + 64 + u], fu(1 << 20), cma(V[64 * jS + u], fu(1 << 16), cm(zV[1][u], fu(16))));
    eqt(r, 6, lo);
    eqt(r + 6, 5, hi);
    pwm(r, q + 1, LN, pe);
    W n10 = W1 - r[10];
    auto add = [&](W x, W y) {
      a[n] = x;
      b[n++] = y;
    };
    auto sub = [&](W x, W y) {
      a[n] = W0 - x;
      b[n++] = y;
    };
    W wio = pe[10] * n10;  // rows of the IO block; a link switched off removes its aligned rows from the weight
    {
      auto cut = [&](int c, int e0, int lg) {
        if (on(c)) return;
        for (int J = 0; J < 2; J++) {
          int x = 1024 * J + e0;
          W s = lg > 1 ? pe[lg - 1] : W1;
          for (int t = lg - 1; t < LN; t++) s = s * ((x >> (t + 1) & 1) ? r[t] * q[t + 1] : W1 - r[t]);
          wio = wio - s;
        }
      };
      cut(C_REC, X_U, 8);
      cut(C_YLINK, X_Y, 8);
      cut(C_EVAL, X_V, 6);
      cut(C_Z, X_Z, 6);
      cut(C_PRE, X_T, 6);
      cut(C_PRE, X_T + 64, 7);
      cut(C_PRE, X_T + 192, 6);
      cut(C_MSG, X_S, 5);
      cut(C_NORM, X_S + M_NU, 1);
      cut(C_OPEN, X_O, 4);
    }
    if (on(C_NPRE)) wio = wio + e2560 * pe[6] * hi[16];
    add(wio, E[12] + eta * E[13]);
    W r01 = r[0] * r[1], p8 = pwm(r + 2, q, 8);
    if (on(C_CANON)) {
      W s = W0;
      for (int J = 0; J < 2; J++) {
        const W* v = V + 64 * (jP + 2 * J) + 62;
        s = s + la[J] * (v[0] + v[1] + v[64] + v[65]);
      }
      {
        const W* v = V + 64 * jN;
        W t = cm(W1, fu(61));
        for (int u = 0; u < 62; u++) t = t - v[u];
        s = s + gN(v[62] * t + v[62] + v[63]);
      }
      add(e2560 * q[7] * r01, s);
    }
    W w1 = cma(r[1], fpow(fu(2), 128) - F1, W1), wp = cma(r[0], fpow(fu(2), 64) - F1, W1) * w1 * p8, pk[5], ph[5][2],
      l10 = Lf(r[10], q[8]), bh[2] = {ip(be, e, 32), ip(be + 32, e, 32)};
    for (int j = 0; j < 5; j++) {
      const W* v = V + 64 * (j < 4 ? jP + j : jN);
      pk[j] = cm(bitsum(v, 64), raw(1));
      for (int x = 0; x < 2; x++) ph[j][x] = ip(v + 32 * x, e, 32);
    }
    {
      W s = W0, z;
      if (on(C_PLINK)) {
        z = mul2(oL[0], pk[1], oL[1], pk[3]);
        z = r[10] * e768 * z;
        s = l10 * mul2(oL[0], pk[0], oL[1], pk[2]) + z;
      }
      if (on(C_YLINK)) {
        z = mul2(la[0], pk[1], qL, pk[3]);
        s = s - n10 * q[8] * z;
      }
      if (on(C_NLINK)) s = s + l10 * e5632 * pk[4];
      add(wp, s);
      if (on(C_NLINK)) sub(cm(r01 * p8 * l10 * e5632, inv(fu(2))), V[64 * jN + 62]);
    }
    W l64 = Lf(r[10], e[64]);
    if (on(C_NPRE)) {
      W z = mul2(bh[0], ph[4][0], bh[1], ph[4][1]);
      sub(gN(e2560) * l64, z);
    }
    if (on(C_PRE)) {
      W kt = q[9] * q[7] * q[6] * l64;
      for (int x = 0; x < 2; x++) {
        W z = qL * (ph[2][x] + q[7] * ph[3][x]);
        z = la[0] * (ph[0][x] + q[7] * ph[1][x]) + z;
        sub(kt * bh[x], z);
      }
    }
    if (on(C_Z)) {
      W c[2][2], e576 = q[9] * e[64];
      for (int J = 0; J < 2; J++) {
        W x1[10], x9[8], tl = W0;
        B.pin++;
        sqs(ms[J][M_ETA], x1, 10);
        sqs(x1[3] * x1[0], x9, 8);
        B.pin--;
        for (int i = 0; i < 8; i++) tl = tl + lo[8 * J + i];
        tl = tl * hi[12];
        for (int l = 0; l < 2; l++) {
          W *x = l ? x9 : x1 + 2, pr[8];
          pwm(r, x, 7, pr);
          W z = x[7] * pr[3] * tl;
          c[l][J] = pr[7] * (hi[8 + 2 * J] + hi[9 + 2 * J]) + z;
        }
      }
      for (int l = 0; l < 2; l++) {
        W z = ip(V + 64 * jQ + 32 * l, e + 32 * l, 32);
        sub(e576 * (c[l][0] + q[10] * c[l][1]), z);
      }
    }
    if (on(C_NORM)) {
      W z = ip(zV[1], zV[1], 64);
      z = q[10] * nb * z;
      z = ip(zV[0], zV[0], 64) + z;
      sub(e960 * e[M_NU], z);
    }
    auto sv = [&](int i, const W* x) { return ES[2 * i] + x[0] * ES[2 * i + 1]; };
    {
      if (on(C_SLINK)) {
        W wa = pe[8] * (hi[20] + hi[21] + hi[22] + hi[23]), wl = pe[7] * (hi[20] + hi[21]),
          x0 = o0f * (E[2] + eta * E[3]), x1 = o1f * (E[8] + eta * E[9]), y = mq[0] * x0;
        y = y + mq[1] * x1;
        W x = x0 + x1;
        add((wa - (W1 - nl) * wl) * q[10], x);
        add((wl + wl - wa) * q[10], y);
      }
      if (on(C_OPEN)) {
        W k0 = q[9] * q[7] * nb;
        for (int t = 0, i = 0; t < 3; t++) {
          W xa[12], c[6], w = t ? k0 * e[i] : k0;
          int m = 0;
          sqs(ms[0][OPM[t]], xa, 12);
          while (i < 12 && OPT[i] == t) c[m++] = sv(OPC[i++], xa);
          w = w * pwm(r, xa + 1, LN);
          sub(w, horner(c, m, eta));
        }
      }
    }
    W io = ip(a, b, n);
    n = 0;
    add(gp[5], io);
    W g5e = gp[5] * q[9], zh[2] = {ip(zV[0], e, 64), nb * ip(zV[1], e, 64)}, R = lo[63] * hi[31];
    for (int J = 0; J < 2; J++) {
      W x, y, s = W0;
      mubeta(ms[J][M_RHO], mu, be, x, y);
      if (on(C_REG2)) s = gp[1 + J] * x;
      if (on(C_REGB)) s = s + gp[3 + J] * y;
      if (on(C_EVAL)) s = s - (J ? g5e * q[10] : g5e) * ms[J][M_F] * zh[J];
      B.pin++;
      x = eqm(ms[J] + M_R, r, LN);
      B.pin--;
      add(x, s);
    }
    W pw = pwm(r, q, LN);
    if (on(C_UV)) {
      W x[4] = {ES[0], ES[1], ES[4], ES[5]}, y = gp[16] * pw;
      add(y, horner(x, 4, g));
    }
    if (on(C_PROJ)) {
      W yb[YM], l4[32], h2[16], tp = R;
      for (int u = 0; u < YM; u++) yb[u] = V[64 * jY + u];
      yb[YM - 1] = W0 - yb[YM - 1];
      W yB = bitsum(yb, YM);
      yb[YB - 1] = W0 - yb[YB - 1];
      W yP = bitsum(yb, YB);
      for (int t = 0; t < 32; t++) l4[t] = lo[2 * t] + lo[2 * t + 1];
      tp = tp * e[63];
      for (int b = 6; b < 11; b++) tp = tp * q[b];
      W l0 = Lf(r[0], q[6]), z = ip(hi, Z + 32, 32);
      z = l0 * ip(l4, Z, 32) * z * zh[0];
      W y = rd16(V + 64 * jM);
      y = (pw - tp) * y;
      W tb = pw * yB - y - z;
      for (int t = 0; t < 16; t++) {
        l4[t] = l4[2 * t] + l4[2 * t + 1];
        h2[t] = hi[2 * t] + hi[2 * t + 1];
      }
      W a0 = ip(l4, Z, 16), a1 = ip(l4, Z + 16, 16);
      z = ip(h2, Z + 48, 16) * zh[1];
      z = ip(h2, Z + 32, 16) * zh[0] + z;
      y = a0 + r[6] * (a1 - a0);
      z = l0 * Lf(r[1], q[7]) * y * z;
      W ta = pw * yP - z;
      add(gp[6], ta + mb * (tb - ta));
    }
    if (on(C_FIN1)) {
      W t[LX], s0 = W0, sl = W0;
      for (int b = 0; b < LX; b++) {
        W x2 = rx[b] * rx[b];
        t[b] = rx[b] * (lo[4 * b] + x2 * (lo[4 * b + 1] + x2 * lo[4 * b + 2]));
        s0 = s0 + t[b];
        sl = sl + lo[4 * b] + lo[4 * b + 1] + lo[4 * b + 2];
      }
      sl = cm(sl, inv(fu(2)));
      W z = E[LA + 1] * (ip(t, rx, LX) - sl);
      z = E[LA] * (s0 - sl) + z;
      add(gp[11] * hi[31], z);
    }
    if (on(C_RM)) add(gp[12], E[14] + R * (E[LA] + R * E[LA + 1]));
    if (on(C_SETY))
      for (int i = 0; i < 3; i++)
        for (int c = 0; c < 2; c++) {
          W w = gp[7 + 6 * c + i] * pe[11];
          add(w, sv(2 * i + c, q));
        }
#ifdef STOCK
    W TT[6][64], KX[6];
    if (!on(C_BOOL))
      for (int j = 0; j < 6; j++)
        for (int u = 0; u < 64; u++) TT[j][u] = V[64 * lcol(j) + u] * e[u];
    if (on(C_BOOL)) {
      W c[NB], tq[LN], t[64], s[64];
      for (int j = 0; j < NB; j++) {
        const W* v = V + 64 * (j < 4 ? jP + j : jN + j - 4);
        int nl = j < NB - 1 ? 64 : YM;
        for (int u = 0; u < nl; u++) {
          t[u] = u ? v[u] * e[u] : v[0];
          s[u] = t[u] - e[u];
          if (j < 6) TT[j][u] = t[u];
        }
        W z = j < NB - 1 ? W0 : mb * ip(t + YB, s + YB, YM - YB);
        c[j] = ip(t, s, j < NB - 1 ? 64 : YB) + z;
      }
      B.pin++;
      sqs(t2, tq, LN);
      W y = pwm(r, tq, LN);
      B.pin--;
      W z = horner(c, NB, q[7]);
      add(gp[10] * y, z);
    }
    {
      W s = ip(g1 + TO, mu + S, 32);
      for (int i = 32; i < NID; i++) s = s + g1[TO + i] * mu[S + i];
      add(s, E[15]);
    }
    if (KID >= 0) kecver(KX, TT, V, zh, e, q[7], g1[HO + 1]);
    for (int id = 0; id < NID; id++)
      if (LUSE[id]) {
        W s = W0;
        for (int l = 0; l < NXL; l++)
          if (LN_[l].id == id) {
            W x = W0;
            for (int u = 0; u < 64; u++)
              if (LN_[l].w[u] != F0) x = cma(V[64 * lcol(LN_[l].col) + u], LN_[l].w[u], x);
            if (kcu(l)) x = KX[l - K0];
            s = s + mu[S + NID + l] * x;
          }
        if (s.i) add(g1[TO + id], s);
      }
    W z = ip(mu, E, S);
    must(C_FIN2, f, HOOK_KEEP(LAST_GAP, cl - ip(a, b, n) - z), W0);
  }
#else
    if (on(C_BOOL)) {
      W c[NB], tq[LN], t[64], s[64];
      for (int j = 0; j < NB; j++) {
        const W* v = V + 64 * (j < 4 ? jP + j : jN + j - 4);
        int nl = j < NB - 1 ? 64 : YM;
        for (int u = 0; u < nl; u++) {
          t[u] = u ? v[u] * e[u] : v[0];
          s[u] = t[u] - e[u];
        }
        W z = j < NB - 1 ? W0 : mb * ip(t + YB, s + YB, YM - YB);
        c[j] = ip(t, s, j < NB - 1 ? 64 : YB) + z;
      }
      B.pin++;
      sqs(t2, tq, LN);
      W y = pwm(r, tq, LN);
      B.pin--;
      W z = horner(c, NB, q[7]);
      add(gp[10] * y, z);
    }
    {
      W s = ip(g1 + TO, mu + S, 32);
      for (int i = 32; i < NID; i++) s = s + g1[TO + i] * mu[S + i];
      add(s, E[15]);
    }
    for (int id = 0; id < NID; id++)
      if (LUSE[id]) {
        W s = W0;
        for (int l = 0; l < NXL; l++)
          if (LN_[l].id == id) {
            W x = W0;
            for (int u = 0; u < 64; u++)
              if (LN_[l].w[u] != F0) x = cma(V[64 * lcol(LN_[l].col) + u], LN_[l].w[u], x);
            s = s + mu[S + NID + l] * x;
          }
        if (s.i) add(g1[TO + id], s);
      }
    W z = ip(mu, E, S);
    must(C_FIN2, f, HOOK_KEEP(LAST_GAP, cl - ip(a, b, n) - z), W0);
  }
#endif
  {
    if (on(C_APP)) {
      W a[15], b[15];
      apprel(ms[0], sc, W1, eta, q[12], on(C_TAU) ? tau : W1, a, b);
      if (ipv(a, b, 15) != F0) B.nfail[I][C_APP]++;
      rowg(a, b, 15, W0);
    }
    must(C_ONE, ms[0][kpos(C_O0)], sc[23] - W1, W0);
  }
  // fold, in NTT slots
  for (int j = 0; j < K; j++) {
    nttT(ch[j]);
    memcpy(vh[j], V + 64 * j, sizeof vh[j]);
    nttT(vh[j]);
  }
  {
    F vs[64], us[256];
    W a[K + 1], b[K + 1], vo[64], v0[64];
    memcpy(v0, g3 + O0 + 256, sizeof v0);
    nttT(v0);
    for (int s = 0; s < 320; s++) {
      Acc t;
      t.mac(F1, (s < 256 ? g3[O0 + s] : v0[s - 256]).v());
      for (int j = 0; j < K; j++)
        t.mac(ch[j][s & 63].v(), (s >= 256 ? vh[j][s - 256] : j == jY ? uy[s] : g1[256 * j + s]).v());
      (s < 256 ? us[s] : vs[s - 256]) = t.red();
    }
    extern void intt64(F*);
    intt64(vs);
    HOOK_IN(IN_FOLDU, us, 0);
    HOOK_IN(IN_FOLDV, vs, 0);
    for (int u = 0; u < 64; u++) vo[u] = evar(6, X + X_V + u, vs[u]);
    nttT(vo);
    for (int s = 0; s < 320; s++) {
      for (int j = 0; j < K; j++) {
        a[j] = ch[j][s & 63];
        b[j] = s >= 256 ? vh[j][s - 256] : j == jY ? uy[s] : g1[256 * j + s];
      }
      a[K] = W1;
      b[K] = s < 256 ? g3[O0 + s] : v0[s - 256];
      W c = s < 256 ? evar(6, X + X_U + s, us[s]) : vo[s - 256];
      int ck = s < 256 ? C_FOLDU : C_FOLDV;
      if (on(ck)) rowg(a, b, K + 1, c);
    }
  }
  W ou[31];
  for (int i = 0; i < LN; i++) ou[i] = r[i];
  for (int i = 0; i < LX; i++) ou[M_RX + i] = rx[i];
  ou[M_AL] = al;
  ou[M_RHO] = rho;
  mubeta(rho, mu, be, ou[M_V], ou[M_VB]);
  ou[M_ETA] = eta;
  for (int i = 0; i < 31; i++)
    musteq(C_OUT, evar(6, X + X_S + i, HOOK_VALUE(IN_CLAIMS, ou[i].v(), 64 * I + i)), ou[i]);
  return Out{f, f * ms[0][M_CNT], ms[0][M_VK], W0, mb};
}
// whole circuit: two children and the step. nu: norms
static const F* ST_[3];
static F opn(int, const F&);
static F OW[12], OUT0[3];
static W rngb(u64 x, int n) {
  W b[64];
  for (int i = 0; i < n; i++) b[i] = nbit(x >> i & 1);
  return bitsum(b, n);
}
static W rng40(u64 x) {
  W b[40];
  for (int i = 0; i < 40; i++) b[i] = nbit(x >> i & 1);
  return bitsum(b, 40);
}
#include "step_table.h"
static bool VSK;  // skip the all-zero verifier of an empty slot
// only=0: Ver of child 0; only=1: the rows that mode B keeps. md = own mode bit
static void circuit(const Obj* o[2], const F f[2], const App& p, const F& vkv, const u64 nu[2], const F* T4,
                    int only = -1, int md = 0) {
  B.start();
  bool sk[2] = {VSK && !B.rec && f[0] == F0, VSK && !B.rec && f[1] == F0};
  if (sk[0] || sk[1]) memset(B.E, 0, 32 * NR * SE);
  B.tag = 2;
  evar(6, X_S + M_ONE, F1);
  W vk = evar(6, X_S + M_VK, vkv), mb = evar(6, X_S + M_MB, fu(md)), T1[322], u[7], fl[2];
  static Out c[2];
  for (int i = 0; i < 7; i++) {
    B.up[i] = B.nw[0];
    u[i] = nvar(HOOK_VALUE(IN_U0, F0, i));
  }
  B.inj = u[0].i;
  B.tag = 1;
  for (int e = 0; e < 256; e++) T1[e] = evar(6, 1024 + X_T + e, (md ? o[0]->Tx : o[1]->T)[e]);
  B.tag = 0;
  for (int i = 0; i < 3; i++) pk3(T1 + 64 * (i + i / 2), T1 + 289 + 11 * i);
  for (int i = 256; i < 289; i++) T1[i] = nvar(mb.v() * T1[i + 33].v());
  for (int I = 0; I < 2; I++) {
    static int sn[2][8];
    int* cp[8] = {&B.nn, &B.nq, &B.ov, B.nw, B.r14 + I, B.ns + I, B.n1 + I, B.ng + I};
    B.hf = I;
    B.tag = 2;
    fl[I] = evar(6, 1024 * I + X_S + M_F, f[I]);
    must(C_FLAG, fl[I], fl[I], fl[I]);
    auto late = [&] {
      B.tag = I;
      must(C_VK, fl[I], vk, c[I].hdr);
      if (!I)
        for (int i = 256; i < 289; i++) row1(mb, T1[i + 33], T1[i]);
    };
    if (sk[I]) {
      memset(B.v + B.nn, 0, 32 * (sn[I][0] - B.nn));
      memset(B.tD + HF * I, 0, 32 * PR);
      memset(B.tC + HF * I, 0, 32 * PR);
      for (int i = 0; i < 8; i++) *cp[i] = sn[I][i];
    } else {
      W1 = fl[I];
      c[I] = verify(I, *o[I], fl[I], vk, I ? W0 : mb, T1);
      W1.i = 1;
    }
    for (int i = 0; i < 8; i++) sn[I][i] = *cp[i];
    B.lo1[I] = B.n1[I];
    B.log[I] = B.ng[I];
    late();
    if (only == 0) return;
    W b[43];
    u64 nv = nu[I] >> 42 ? (nu[I] - BZX) | 1ULL << 42 : nu[I];
    for (int i = 0; i < 43; i++) {
      B.pin++;
      b[i] = nvar(nv >> i & 1 ? F1 : F0);
      B.pin--;
      must(C_NUR, b[i], b[i], b[i]);
    }
    W norm = cma(b[42], fu(BZX), bitsum(b, 42));
    musteq(C_NUR, evar(6, 1024 * I + X_S + M_NU, fu(nu[I])), norm);
    if (only == 1) {
      OUT0[0] = c[0].cnt.v();
      OUT0[1] = F0;
      OUT0[2] = c[0].name.v();
      if (c[0].mb.v() != F0 && on(C_ID)) B.nfail[2][C_ID]++;
      return;
    }
  }
  B.tag = 2;
  if (B.ns[1] != NP1) abort();
  B.ns[1] = NPS;
  must(C_U0, W0, W0, u[0]);
  row1(u[1], u[2], u[3]);
  rowg(u + 4, u + 5, 1, u[6]);
#ifdef STAMPRULE
  W cw = evar(6, X_S + M_CNT, fu(p.cnt));
#else
  u64 k[2] = {(c[0].cnt.v() * raw(1)).l[0], (c[1].cnt.v() * raw(1)).l[0]}, n = p.cnt ? p.cnt : std::max(k[0], k[1]);
  W cw = evar(6, X_S + M_CNT, fu(n));
  musteq(C_CNT, cw, W0);
  musteq(C_CNT, cw, rng40(n));
  for (int I = 0; I < 2; I++) {
    W d = rng40(n - k[I]);
    musteq(C_CNT, cw - c[I].cnt, d);
  }
#endif
  W hw[16];
  memset(SRC, 0, sizeof SRC);
  memcpy(SRC + I_H, HW, 128);
  SRC[I_ST] = cw;
  for (int I = 0; I < 2; I++) {
    SRC[I_F + I] = fl[I];
    SRC[I_ST + 1 + I] = c[I].cnt;
  }
  for (int i = 0; i < 12; i++) SRC[I_W + i] = evar(6, X_O + i, OW[i]);
  {
    W t[128];
    for (int i = 0; i < 128; i++) t[i] = evar(6, 2048 + i, T4[i]);
    pk3(t, SRC + I_NM);
    pk3(t + 64, SRC + I_NM + 11);
  }
  steps(p, fl, hw);
#ifdef STOCK
  B.hf = 0;
  if (KID >= 0)
    for (int i = 0; i < 1920; i++) B.hf = i < 116, row1(W0, W0, xnode(XK + i));
  for (int i = 0; i < 16; i++) must(C_ID, mb, hw[i] - HW[0][i], W0);
  must(C_ID, mb, cw - c[0].cnt, W0);
  must(C_ID, mb, W1 - fl[0], W0);
  must(C_ID, mb, c[0].mb, W0);
#else
  B.hf = 0;
  for (int i = 0; i < 16; i++) must(C_ID, mb, hw[i] - HW[0][i], W0);
  must(C_ID, mb, cw - c[0].cnt, W0);
  must(C_ID, mb, W1 - fl[0], W0);
  must(C_ID, mb, c[0].mb, W0);
#endif
  if (B.rec) {
    B.NN = B.nn;
    B.NS0 = PR;
    B.N10 = B.n1[0];
    B.NS = HF + PR;
    B.N1 = B.n1[1];
    B.NG = B.ng[1] + 512;
  }
  B.rec = false;
}
