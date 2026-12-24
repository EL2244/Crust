// planted mode, extractor, cheaters
#include "proof.h"
const double aa = 16. / C, hs = 2.33 * 16; // hs narrows the probe on every class but that of the responses
double qU, lq;
const int DD = 2.6 * C / 16;
P *ltb, *plb;
void tern(double *x, int n, RG &r) {
  for (int i = 0; i < n; i++) x[i] = (int)(r.u() % 3) - 1;
}
// w -= pre(v)
void fix(P &v, P *w) {
  P *gd = new P[4], *t = new P(v);
  intt(*t);
  digs(*t, 37, 4, gd);
  for (int j = 0; j < 4; j++) {
    mac(w[0], gd[j], tR[j + 1]);
    add(w[j + 1], gd[j], -1);
  }
  delete[] gd;
  delete t;
}
void ltr(P *lt, P *pk) {
  alignas(64) static double rw[D];
  vector<vector<int>> iv(NW, vector<int>(D));
  for (int j = 0; j < NW; j++)
    for (int i = 0; i < D; i++) iv[j][Lp[j][i]] = i;
  for (int s = 0; s < D; s++) {
    int e = s < D / 2 ? e5[s] : 2 * D - e5[s - D / 2];
    bool d = 0;
    for (int j = 0; j < NW; j++) {
      int i = iv[j][s];
      if (pk[j % NK].v[0][i] == 0) continue;
      if (!d)
        for (int t = 0; t < D; t++) rw[t] = omt[(i64)e * t % (2 * D)];
      d = 1;
      K3 c;
      FK
        c.v[k] = pk[j % NK].v[k][i];
      c = c * cst((i64)Lc[j][i]) * ipp;
      FK
        FV
          ST(lt[j].v[k] + i, red(LD(lt[j].v[k] + i) + mulm(LD(rw + i), S1(c.v[k]), VP(k)), VP(k)));
    }
  }
}
double pw_(int c) { return exp2(lq) / qU / bet[c] / (c == 3 ? 3.28 : 2.1) / (c < 4 ? hs : 1) / sqrt(2 * M_PI); }
void plant(u64 sd, bool full, int dr = -1, i64 dl = 0) {
  if (!pl) {
    pl = new Pl;
    pl->ps = new P[NROW];
    for (int t = 0; t < 2 * I; t++) pl->w[t / I][t % I] = new P[R];
    pl->pay2 = new P[L];
    pl->pay1 = new P[NW + L + I + 1];
    pl->sA = new P;
    pl->sB = new P;
    pl->sC = new P;
    pl->sCc = (double *)al(8 * D);
    for (D2 **p : {&pl->S2, &pl->S2c, &pl->S3, &pl->S3c}) *p = (D2 *)al(2048 * R2);
    RG r(4242);
    plb = new P[NK];
    ltb = new P[NW];
    for (int b = 0; b < NK; b++) gaup(plb[b], r, pw_(3));
    FK
      memset(plb[0].v[k], 0, 64);
    ltr(ltb, plb);
  }
  pl->sd = sd;
  pl->u = 0;
  RG r(sd, 1);
  P *ps = pl->ps, *v = new P, *t = new P, *hc = new P[L], *lt = new P[NW], *pk = new P[NK];
  for (int j = 0; j < rK; j++) gaup(ps[j], r, pw_(cls(j)));
  gaup(pk[0], r, pw_(3));
  FK
    memset(pk[0].v[k] + 8, 0, 8 * (D - 8));
  if (dr >= 0)
    FK (dr < rK ? ps[dr] : pk[0]) .v[k][0] += dl;
  memcpy(lt, ltb, sizeof(P) * NW);
  ltr(lt, pk);
  for (int b = 0; b < NK; b++) {
    ps[rK + b] = plb[b];
    add(ps[rK + b], pk[b]);
  }
  for (int j = 0; j < NROW; j++) ntt(ps[j]);
  for (int n = 0; n < L; n++) cjn(hc[n], h[n]);
  gaup(*v, r, pw_(4));
  ntt(*v);
  for (int n = 0; n < L; n++) mac(*v, hc[n], ps[rE + n]);
  fix(*v, ps + rE);
  gaup(*v, r, pw_(4));
  ntt(*v);
  for (int j = 0; j < NW; j++) {
    ntt(lt[j]);
    add(lt[j], ps[j]);
    cjn(*t, a[j]);
    mac(*v, *t, lt[j]);
  }
  for (int n = 0; n < L; n++) {
    axp(*v, ps[rE + n], p2(30 * n) * ipp);
    mac(*v, hc[n], ps[rE + L + n]);
  }
  fix(*v, ps + rE + L);
  for (P *s : {pl->sA, pl->sB, pl->sC}) {
    tern(pl->sCc, D, r);
    sm(*s, pl->sCc);
    ntt(*s);
  }
  for (int lv = 0; lv < 2; lv++)
    for (int b = 0; b < I; b++) {
      P *w = pl->w[lv][b];
      gaup(*v, r, exp2(46.2));
      K3 c = GW[1] * p2(30) * cst(b & 1 ? BB : 1);
      if (b < 2)
        FK
          v->v[k][0] -= c.v[k];
      ntt(*v);
      if (b >= 2) axp(*v, lv ? *pl->sB : *pl->sA, c);
      for (int n = 0; n < R; n++) {
        gaup(w[n], r, exp2(46.2));
        ntt(w[n]);
        mac(*v, hc[n], w[n]);
      }
      fix(*v, w);
    }
  P *p1 = pl->pay1, *p2_ = pl->pay2;
  memset(p1, 0, sizeof(P) * (NW + L + I + 1));
  memset(p2_, 0, sizeof(P) * L);
  for (int j = 0; j < NS; j++) {
    for (int n = 0; n < L; n++) {
      cjn(*t, g[j * L + n]);
      mac(p2_[n], *t, ps[rS + j]);
    }
    sc(*v, ps[rS + j], ipp);
    cjn(*t, a[tri[j][0]]);
    mac(p1[tri[j][1]], *t, *v);
    cjn(*t, a[tri[j][1]]);
    mac(p1[tri[j][0]], *t, *v);
    cjn(*t, a[tri[j][2]]);
    mac(p1[NW + L + I], *t, *v, -1);
  }
  for (int n = 0; n < L; n++) add(p1[NW + n], p2_[n], -1);
  for (int b = 0; b < I; b++)
    for (int n = 0; n < R; n++) axp(p1[NW + L + b], pl->w[0][b][n], cst(-1) * p2(30 * n) * ipp);
  if (full) {
    for (int j = 0; j < NK1; j++) {
      int kb;
      P *s;
      K3 f = cst(1);
      if (j < NW)
        kb = stk[0], s = ps + j;
      else if (j < NW + 4 * L)
        kb = (j - NW) & 1 ? 28 : 44, s = ps + rE + (j - NW) / 2;
      else if (j < kX)
        s = ps + j - 2 * L, kb = stk[cls(j - 2 * L)], f = GW[1];
      else {
        int x = j - kX;
        s = pl->w[x / I / R][x % I] + x / I % R;
        kb = stk[4];
        f = GW[1] * cst(-1);
      }
      gaup(K1B[j], r, 3.2);
      ntt(K1B[j]);
      sc(K1B[j], K1B[j], inv(p2(kb)));
      mac(K1B[j], K1A[j], *pl->sC);
      cjn(*t, *s);
      axp(K1B[j], *t, f);
    }
    for (int j = 0; j < R2; j++) {
      tern(pl->S2c[j], 256, r);
      memcpy(pl->S2[j], pl->S2c[j], 2048);
      N2.fwd(pl->S2[j]);
      tern(pl->S3c[j], 256, r);
      memcpy(pl->S3[j], pl->S3c[j], 2048);
      N3.fwd(pl->S3[j]);
    }
    k3keys();
  }
  delete v;
  delete t;
  delete[] hc;
  delete[] lt;
  delete[] pk;
}
double xval(St &s, P *u) {
  kk(s, 0);
  kk(s, 1);
  P *ac = new P, *t = new P, *y = new P;
  for (int r = 0; r < NROW; r++) {
    *y = pl->ps[r];
    int n = r - rE;
    if (cls(r) == 1)
      for (int b = 0; b < I; b++) mac(*y, s.be[n / L * I + b], pl->w[n / L][b][n % L], -1);
    cjn(*t, *y);
    mac(*ac, *t, u[r]);
  }
  intt(*ac);
  double f[3];
  FK
    f[k] = ac->v[k][0];
  delete ac;
  delete t;
  delete y;
  return frac(f);
}
int scan(P *v, int n, int mx, double bd, double un) {
  int bad = 0, nb = n * D / 8;
  for (int d = 1; d <= mx; d++) {
    int c;
    for (c = 0; c < nb; c++) {
      int b = (bad + c) % nb;
      P &y = v[b / (D / 8)];
      int i = b % (D / 8) * 8;
      V x0, x1, x2;
      garner(mulm(LD(y.v[0] + i), S1(d), VP(0)), mulm(LD(y.v[1] + i), S1(d), VP(1)), mulm(LD(y.v[2] + i), S1(d), VP(2)),
             x0, x1, x2);
      V f = x0 + S1(N[0].p) * (x1 + S1(N[1].p) * x2);
      int m = _mm512_cmp_pd_mask(_mm512_abs_pd(f), S1(bd), _CMP_GT_OQ);
      if (un) {
        f = f / S1(un);
        m |= _mm512_cmp_pd_mask(_mm512_abs_pd(f - rnd(f)), S1(.06), _CMP_GT_OQ);
      }
      if (m) {
        bad = b;
        break;
      }
    }
    if (c == nb) return d;
  }
  return 0;
}
int ext(St &s, int (*w)[D]) {
  P *v = new P, *t = new P, *ph = new P[NW];
  cjn(*t, tR[3]);
  *v = s.tf[rE + L + 3];
  mac(*v, *t, s.tf[rE + L], -1);
  intt(*v);
  int d = scan(v, 1, DD, 0x1p118, 0x1p74);
  if (!d) return -1;
  sc(*v, *v, cst(d));
  alignas(64) static double y[D];
  real(y, *v);
  FV
    ST(y + i, rnd(LD(y + i) * S1(0x1p-74)));
  sm(*v, y);
  ntt(*v);
  for (int j = 0; j < NW; j++) {
    sc(ph[j], s.tf[j], cst(d));
    mac(ph[j], a[j], *v, -1);
    intt(ph[j]);
  }
  int e = scan(ph, NW, DD / d, 0x1p72, 0);
  if (!e) return -2;
  i64 di = pw(d * e, pp - 2, pp);
  for (int j = 0; j < NW; j++) {
    sc(ph[j], ph[j], cst(e));
    gdig(ph[j], *t);
    for (int i = 0; i < D; i++) y[i] = cenp(((i64)t->v[0][i] + (i128)PR[0] * (i64)t->v[1][i]) % pp * di, pp);
    Np.fwd(y);
    for (int i = 0; i < D; i++) w[j][i] = ((i64)y[sl2n[i]] + pp) % pp;
  }
  delete v;
  delete t;
  delete[] ph;
  for (int j = 0; j < NS; j++)
    for (int i = 0; i < D; i++)
      if (((i64)w[tri[j][0]][i] * w[tri[j][1]][i] - w[tri[j][2]][i]) % pp) return -3;
  static int ta[NK][D];
  mktau(w, ta);
  return memcmp(ta, s.tau, sizeof ta) ? -4 : d * e;
}
template <int d> void fphi(P *x) {
  RG r(d, 9);
  P *t = new P;
  for (int j = 0; j < NW; j++) {
    gaup(*t, r, 3);
    axp(x[2 + j], *t, cst(pp) * inv(cst(d)));
  }
  delete t;
}
template <int d> void fall(P *x) {
  fphi<d>(x);
  for (int j = 0; j < 2; j++) sc(x[j], x[j], inv(cst(d)));
  for (int j = 0; j < 2 * L; j++) sc(x[2 + NW + j], x[2 + NW + j], cst(d));
}
template <int j, int m> void off(P *x) {
  K3 c = m == 0 ? ipp : m == 1 ? inv(cst(2)) : p2(m) * cst(j == 2 ? pp : 1);
  FK
    x[j].v[k][1] = cenp((i64)x[j].v[k][1] + (i64)c.v[k], PR[k]);
}
struct Cs {
  const char *n;
  int bad;
  Ch ch;
} cs[] = {{"honest", 0, 0},
          {"valid phi+p/2", 0, fphi<2>},
          {"valid S,phi/3", 0, fall<3>},
          {"valid e1+q/2", 0, off<2 + NW + 2, 1>},
          {"valid /40000", 0, fphi<40000>},
          {"non-bit", 1, 0},
          {"non-bit /2", 1, fphi<2>},
          {"non-bit all/5", 1, fall<5>},
          {"product false", 3, 0},
          {"link false", 2, 0},
          {"link false /3", 2, fphi<3>},
          {"phi/50000(>D)", 0, fphi<50000>},
          {"phi+1/p", 0, off<2, 0>},
          {"phi+2^52p", 0, off<2, 52>},
          {"e1+1/p", 0, off<2 + NW + 2, 0>},
          {"e2+2^52", 0, off<2 + NW + L + 4, 52>},
          {"s1+2^43", 0, off<0, 43>},
          {"s2+2^43", 0, off<1, 43>}};
int w[NW][D], w2[NW][D];
P S[2];
P *mk(St &s, Cs &c) {
  RG r(5);
  wit(w, r);
  if (c.bad == 1) w[3][77] = 2;
  if (c.bad == 3) w[NW - 1][5] ^= 1;
  mktau(w, s.tau);
  if (c.bad == 2) s.tau[0][0] = cenp(s.tau[0][0] + 1, pp);
  stmt(s, w, r, S, c.ch);
  P *u = new P[NROW], *z = new P[2];
  allrows(s, z, -1, [&](int r, P &A) {
    u[r] = A;
    ntt(u[r]);
  });
  delete[] z;
  return u;
}
bool good(double x, double a_) {
  long double y = (long double)x * C;
  return fabsl(y - rintl(y)) <= a_ && rintl(y) != 0;
}
int main(int ac, char **av) {
  const char *usage = "usage: planted 0 G draws, or planted 1 G case\n";
  if (ac != 4) return fputs(usage, stderr), 2;
  int mode = atoi(av[1]), nc = sizeof cs / sizeof *cs;
  G = atoi(av[2]);
  int ci_ = atoi(av[3]);
  if (mode == 0 ? ci_ < 1 : mode != 1 || ci_ < 0 || ci_ >= nc) return fputs(usage, stderr), 2;
  params();
  lq = log2(PR[0]) + log2(PR[1]) + log2(PR[2]);
  double t = log(10 / aa);
  qU = 1.1 * sqrt(1 + 2 * sqrt(t) + 2 * t) * C / 4 / sqrt(2 * M_PI);
  setup(1);
  k0v.resize(256);
  RG r(11 + ci_);
  for (auto &x : k0v) x = r.u() % C;
  setbuf(stdout, 0);
  if (mode == 0) {
    plant(1, 0);
    for (int c = 0; c < nc; c++) {
      St s;
      P *u = mk(s, cs[c]);
      double t0 = now();
      int e = ext(s, w2);
      t0 = now() - t0;
      int g = 0;
      double mx = 0;
      for (int n = 0; n < ci_; n++) {
        plant(100 + n, 0);
        double x = xval(s, u);
        g += good(x, 1 / 32.);
        if (e > 0) {
          x *= e;
          x -= rint(x);
          x *= e * (c == 3 ? 2 : 1);
          mx = max(mx, fabs(x - rint(x)));
        }
      }
      printf("%-16s Ext %d (%.2fs, w ok %d) Pr[good, a'=1/32]/a' = %.2f (%d/%d) max|dx| 2^%.1f\n", cs[c].n, e, t0,
             e > 0 && !memcmp(w, w2, sizeof w), g * 32. / ci_, g, ci_, log2(mx));
      delete[] u;
    }
    return 0;
  }
  // Mode 1 forces the reduction's rare good event: one coordinate of the probe is shifted by dl until the phase
  // lands in a nonzero window. The search uses den, the denominator of the phase in each case.
  St s;
  P *u = mk(s, cs[ci_]);
  printf("gop 2^%.2f case %s, Ext %d\n", log2(gop), cs[ci_].n, ext(s, w2));
  int dr = cs[ci_].bad == 1 ? rS + 3 : cs[ci_].bad == 3 ? rS + NBIT : rK;
  plant(71, 0);
  double x0 = xval(s, u);
  plant(71, 0, dr, 1);
  double dx = xval(s, u) - x0;
  int den = pp * (ci_ == 6 ? 4 : ci_ == 7 ? 25 : ci_ == 10 ? 9 : 1);
  i64 k0_ = llrint(x0 * den), k1_ = llrint(dx * den), dl = 0;
  while (!good(cenp(k0_ + (i128)dl * k1_, den) / den, aa * .98)) dl++;
  double x;
  for (;; dl++) {
    if (!good(cenp(k0_ + (i128)dl * k1_, den) / den, aa * .98)) continue;
    plant(71, 1, dr, dl);
    x = xval(s, u);
    if (good(x, aa)) break;
    printf("retry\n");
  }
  pl->u = ((-llrint(x * C)) % C + C) % C;
  printf("planted: shift %ld, x C = %.7f (a=%.1e), u=%ld\n", dl, x * C, aa, pl->u);
  vector<i64> c(G), c1(G);
  vector<int> z((size_t)2 * G * D), salt(NSALT * 256);
  alignas(64) static double y[D];
  for (double n = 1e99; sqrt(n) > c2;) {
    n = 0;
    for (auto &v : c) v = cenp(r.u() % C, C), n += 1. * v * v;
  }
  for (int j = 0; j < 2 * G; j++) {
    r.gau(y, D, sy * 1.02);
    for (int i = 0; i < D; i++) z[(size_t)j * D + i] = y[i];
  }
  for (int t = 0; t < NSALT; t++) {
    r.gau(y, 256, ssalt);
    for (int i = 0; i < 256; i++) salt[t * 256 + i] = y[i];
  }
  vector<Rs> rs(G);
  Ct ct;
  pass(s, z.data(), c.data(), rs, 0, 0, ct);
  tail(ct, salt.data(), c1.data());
  while (resn > RHO) {
    salt[r.u() % 999]++;
    tail(ct, salt.data(), c1.data(), 1);
  }
  BW o;
  ser(o, s, z.data(), c.data(), salt.data(), rs);
  if (G <= 8) {
    bool k = verify(o, s.tau);
    printf("cheater with guessed c: verify %d why %d\n", k, why);
  }
  double *b = (double *)al(8 * n4()), *k = (double *)al(8 * n4());
  for (int j = 0; j < G; j++)
    k0v[j] =
        ((k0v[j] + c[j] - c1[j]) % C + C) % C; // the cheater sets k0 after the hash (this stands for a SIS solution)
  bool ok = verify(o, s.tau);
  printf("false statement accepted: %d (why %d) norms %.3f %.3f %.3f %.3f %.3f\n", ok, why, nr_[0], nr_[1], nr_[2],
         nr_[3], nr_[4]);
  bits(lastval, b);
  double hv[NH], n2 = 1, e2 = 0, lv[5] = {0};
  for (int i = 0; i < NH; i++) hv[i] = lastval[i];
  int sis = 1, pred = 0;
  for (int i = 0; i < n4(); i++) n2 += b[i];
  auto fr = [](double v) { return v - rint(v); };
  for (int j = 0; j < G; j++) {
    i64 F = lastval[NH + j] - (i64)phs(hv, pl->S3c, R3, j), er = cenp(F - pl->u * c[j], C);
    k4row(k, j, 1);
    sis &= cenp(er + (i64)dot(k, b, n4()) + pl->u * k0v[j], C) == 0;
    e2 += er * er;
    pred += llabs(er) <= 60;
    double q[5] = {fr(-(double)((long double)c[j] * x + (long double)(pl->u * c[j] % C) / C)),
                   fr(pl->ph[0][j] + c[j] * x), fr(pl->ph[1][j] - pl->ph[0][j]), fr(pl->ph[2][j] - pl->ph[1][j]),
                   fr(1. * F / C - pl->ph[2][j])};
    for (int t = 0; t < 5; t++) lv[t] += q[t] * q[t] * C * C / G;
  }
  printf("u c predicted from F dv within 60/C: %d/%d; rms err %.2f; per level (units 1/C) window %.3f probe+X+K1 %.4f "
         "K2 %.4f K3 %.4f round %.2f; [I|A'|a0]v=0: %d, |v|=%.1f\n",
         pred, G, sqrt(e2 / G), sqrt(lv[0]), sqrt(lv[1]), sqrt(lv[2]), sqrt(lv[3]), sqrt(lv[4]), sis, sqrt(e2 + n2));
}
