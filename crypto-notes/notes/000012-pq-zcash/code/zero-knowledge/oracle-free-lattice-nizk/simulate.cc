// zero-knowledge simulator, salt trapdoor, statistics, leak controls
#include "proof.h"
typedef complex<double> cx;
enum { M1_ = 24, M2 = 120, KG = 10, RK = 12 };
const double sg = 2.25 * 32.02;
D2 *Rn;
cx (*Rf)[256], E[512], Lc_[256][M1_][M1_];
double s1R, Bq[KG][KG], Gs[KG][KG], gn[KG];
void dft(const double *x, cx *o) {
  for (int f = 0; f < 256; f++) {
    cx s = 0;
    for (int i = 0; i < 256; i++) s += x[i] * E[(2 * f + 1) * i & 511];
    o[f] = s;
  }
}
void idft(const cx *y, double *x) {
  for (int i = 0; i < 256; i++) {
    cx s = 0;
    for (int f = 0; f < 256; f++) s += y[f] * conj(E[(2 * f + 1) * i & 511]);
    x[i] = s.real() / 256;
  }
}
V vp2, vi2;
void mac2(double *o, const double *a, const double *b, double s) {
  for (int i = 0; i < 256; i += 8) ST(o + i, red(LD(o + i) + S1(s) * mulm(LD(a + i), LD(b + i), vp2, vi2), vp2, vi2));
}
void trap(u64 sd) {
  vp2 = S1(N2.p);
  vi2 = S1(N2.pi);
  for (int i = 0; i < 512; i++) E[i] = polar(1., M_PI * i / 256);
  SK = (double *)al(2048 * RK * NSALT);
  Rn = (D2 *)al(2048 * M1_ * M2);
  Rf = (cx(*)[256])al(4096 * M1_ * M2);
  RG r(sd, 3);
  for (int t = 0; t < M1_; t++) col(N2, R2, 300000 + t, 0, 0, 0, 0, 0, 0, SK + t * 256 * RK);
  for (int i = 0; i < M1_ * M2; i++) {
    r.gau(Rn[i], 256, 3.19);
    dft(Rn[i], Rf[i]);
    N2.fwd(Rn[i]);
  }
  for (int c = 0; c < M2; c++) {
    double *k = SK + (M1_ + c) * 256 * RK;
    fill(k + c / KG * 256, k + c / KG * 256 + 256, ldexp(1, 5 * (c % KG)));
    for (int t = 0; t < M1_; t++)
      for (int u = 0; u < RK; u++) mac2(k + u * 256, SK + (t * RK + u) * 256, Rn[t * M2 + c], -1);
  }
  double s2 = ssalt * ssalt, f = sg * sg * s2 / (s2 - sg * sg);
  s1R = 0;
  for (int q = 0; q < 256; q++) {
    cx A[M1_][M1_], v[M1_], w[M1_];
    for (int i = 0; i < M1_; i++)
      for (int j = 0; j < M1_; j++) {
        cx s = 0;
        for (int c = 0; c < M2; c++) s += Rf[i * M2 + c][q] * conj(Rf[j * M2 + c][q]);
        A[i][j] = s;
      }
    double n = 1;
    for (auto &x : v) x = 1;
    for (int it = 0; it < 300; it++) {
      n = 0;
      for (int i = 0; i < M1_; i++) {
        w[i] = 0;
        for (int j = 0; j < M1_; j++) w[i] += A[i][j] * v[j];
        n += norm(w[i]);
      }
      n = sqrt(n);
      for (int i = 0; i < M1_; i++) v[i] = w[i] / n;
    }
    s1R = max(s1R, sqrt(n + 1));
    auto &Lq = Lc_[q];
    for (int i = 0; i < M1_; i++)
      for (int j = 0; j <= i; j++) {
        cx s = (i == j ? s2 : 0.) - f * A[i][j];
        for (int k = 0; k < j; k++) s -= Lq[i][k] * conj(Lq[j][k]);
        if (i == j) {
          if (s.real() <= 0) {
            puts("not PSD");
            exit(1);
          }
          Lq[i][i] = sqrt(s.real());
        } else
          Lq[i][j] = s / Lq[j][j];
      }
  }
  for (int i = 0; i < KG - 1; i++) Bq[i][i] = 32, Bq[i][i + 1] = -1;
  for (int i = 0; i < KG; i++) Bq[KG - 1][i] = PR[0] >> 5 * i & 31;
  for (int i = 0; i < KG; i++) {
    memcpy(Gs[i], Bq[i], 80);
    for (int j = 0; j < i; j++) {
      double d = 0;
      for (int k = 0; k < KG; k++) d += Bq[i][k] * Gs[j][k];
      for (int k = 0; k < KG; k++) Gs[i][k] -= d / gn[j] * Gs[j][k];
    }
    for (int k = 0; k < KG; k++) gn[i] += Gs[i][k] * Gs[i][k];
  }
}
void pre(const double *v, int *salt, RG &r, int pert = 1) {
  static D2 *p = (D2 *)al(2048 * NSALT), *zz = (D2 *)al(2048 * M2);
  static cx pf[M2][256], gf[M1_][256];
  alignas(64) double t[RK * 256], x[256], g[16];
  double s2 = ssalt * ssalt;
  for (int c = 0; c < M2; c++) {
    r.gau(p[M1_ + c], 256, sqrt(s2 - sg * sg) * pert);
    dft(p[M1_ + c], pf[c]);
  }
  for (int i = 0; i < M1_; i++) {
    r.gau(x, 256, pert, 0);
    dft(x, gf[i]);
  }
  for (int i = 0; i < M1_; i++) {
    cx y[256];
    for (int q = 0; q < 256; q++) {
      cx s = 0, m = 0;
      for (int j = 0; j <= i; j++) s += Lc_[q][i][j] * gf[j][q];
      for (int c = 0; c < M2; c++) m += Rf[i * M2 + c][q] * pf[c][q];
      y[q] = s - sg * sg / (s2 - sg * sg) * m;
    }
    idft(y, p[i]);
    for (int k = 0; k < 256; k++) p[i][k] = rint(p[i][k]);
  }
  memcpy(t, v, sizeof t);
  for (int c = 0; c < NSALT; c++) {
    for (int i = 0; i < 256; i++) x[i] = -p[c][i];
    col(N2, R2, 0, x, t, 0, 0, 0, 0, SK + c * 256 * RK);
  }
  for (int u = 0; u < RK; u++) {
    inv2(N2, t + u * 256);
    for (int i = 0; i < 256; i++) {
      u64 w = t[u * 256 + i] < 0 ? t[u * 256 + i] + PR[0] : t[u * 256 + i];
      double d[KG];
      for (int k = 0; k < KG; k++) d[k] = w >> 5 * k & 31;
      r.gau(g, 16, 1, 0);
      for (int j = KG - 1; j >= 0; j--) {
        double c = 0;
        for (int k = 0; k < KG; k++) c += d[k] * Gs[j][k];
        double z = rint(c / gn[j] + g[j] * sqrt(sg * sg / gn[j] - 1 / 12.));
        for (int k = 0; k < KG; k++) d[k] -= z * Bq[j][k];
      }
      for (int k = 0; k < KG; k++) zz[u * KG + k][i] = d[k];
    }
  }
  for (int c = 0; c < M2; c++) {
    for (int i = 0; i < 256; i++) salt[(M1_ + c) * 256 + i] = p[M1_ + c][i] + zz[c][i];
    N2.fwd(zz[c]);
  }
  for (int j = 0; j < M1_; j++) {
    memset(x, 0, 2048);
    for (int c = 0; c < M2; c++) mac2(x, Rn[j * M2 + c], zz[c], 1);
    inv2(N2, x);
    for (int i = 0; i < 256; i++) salt[j * 256 + i] = p[j][i] + x[i];
  }
}
void sstat(const int *s, double *o) {
  static cx f[NSALT][256];
  double x[256];
  for (int c = 0; c < NSALT; c++) {
    for (int i = 0; i < 256; i++)
      x[i] = s[c * 256 + i], o[c >= M1_] += x[i] * x[i] / ssalt / ssalt / 256 / (c < M1_ ? M1_ : M2);
    dft(x, f[c]);
  }
  double ip = 0, n = 0, q2 = 0, qn = 0;
  for (int q = 0; q < 256; q++) {
    for (int i = 0; i < M1_; i++) {
      cx m = 0;
      for (int c = 0; c < M2; c++) m += Rf[i * M2 + c][q] * f[M1_ + c][q];
      ip += (m * conj(f[i][q])).real();
      n += norm(m);
    }
    for (int c = 0; c < M2; c++) {
      cx m = 0;
      for (int i = 0; i < M1_; i++) m += conj(Rf[i * M2 + c][q]) * f[i][q], qn += norm(Rf[i * M2 + c][q]);
      q2 += norm(m);
    }
  }
  o[2] += ip / sqrt(n * 256) / ssalt;
  o[3] += q2 / qn / 256 / ssalt / ssalt;
}
void sim(BW &o, int (*tau)[D], u64 coin) {
  St s;
  memcpy(s.tau, tau, sizeof s.tau);
  RG r(coin, 1);
  do {
    for (int j = 0; j < NW + 2 * L; j++) unip(s.tf[j], r.u(), j);
    star(s);
    kk(s, 0);
    kk(s, 1);
  } while (max(beop[0], beop[1]) > BEOP);
  Ct ct;
  alignas(64) static double out[RK * 256], y[D], S[2][D];
  vector<i64> c(G);
  double *b = (double *)al(8 * n4()), *k = (double *)al(8 * n4());
  for (resalt = 0;; resalt++) {
    r.uni(out, RK * 256, N2.p);
    k3(ct, out, lastval);
    if (resn > RHO) continue;
    bits(lastval, b);
    double cn = 0;
    for (int j = 0; j < G; j++) {
      k4row(k, j);
      c[j] = cenp((i64)dot(k, b, n4()) + k0v[j], C);
      cn += 1. * c[j] * c[j];
    }
    if (sqrt(cn) <= c2) break;
  }
  fake = (double *)al(8 * D * rS);
  for (int j = 0; j < rS; j++) r.gau(fake + j * D, D, j < rE ? 6.506 * pp : 6.5);
  r.gau(S[0], 2 * D, 6.5);
  vector<int> z((size_t)2 * G * D), salt(NSALT * 256);
  for (int j = 0; j < 2 * G; j++) {
    r.gau(y, D, sy);
    for (int i = 0; i < D; i++) z[(size_t)j * D + i] = y[i] + c[j / 2] * S[j & 1][i];
  }
  i64 *eta = (i64 *)al(8 * D * NROW);
  vector<Rs> rs(G);
  pass(s, z.data(), c.data(), rs, eta, coin, ct);
  free(fake);
  fake = 0;
  for (auto &q : rs) {
    size_t m = q.h.size();
    for (auto &p : q.p) {
      int cl = cls(p.ix / D);
      i128 T = p.T;
      if (cl >= 2) T = (T - (i64)cenp(T, PR[0])) / (i128)PR[0];
      int f = (T + ((i128)1 << (stk[cl] - 1))) >> stk[cl];
      if (f) q.h.push_back(p.ix << 3 | (4 - f));
    }
    inplace_merge(q.h.begin(), q.h.begin() + m, q.h.end());
  }
  k2(ct);
  memcpy(y, ct.bd, 2048);
  N2.fwd(y);
  for (int i = 0; i < RK * 256; i++)
    out[i] = cenp((i64)out[i] - (i64)ct.acc[i] - (i >= R2 * 256 ? (i64)y[i & 255] : 0), PR[0]);
  pre(out, salt.data(), r);
  o = BW();
  ser(o, s, z.data(), c.data(), salt.data(), rs);
}
int w[NW][D], tau[NK][D];
void stats(const char *n, BW &o, int real_) {
  cacc = (double *)al(8 * D * NROW);
  bool ok = verify(o, tau);
  double cn = 0, v[5] = {0}, cs = 0, co = 0;
  for (auto c : Cs_) cn += 1. * c * c;
  int nr[4] = {NW, 2 * L, NS, NK};
  alignas(64) static double m[D];
  for (int r = 0; r < NROW; r++) {
    int c = cls(r);
    if (!c) enc(m, w[r]);
    for (int i = 0; i < D; i++) {
      double x = cacc[r * D + i];
      v[c] += x * x / cn / nr[c] / D / (sig[c] * sig[c] + stp[c] * stp[c] / 12);
      if (!c) cs += cos(2 * M_PI * (x / cn + m[i]) / pp);
    }
  }
  for (int i = 0; i < 2 * D; i++) {
    double x = 0;
    for (int j = 0; j < G; j++) x += 1. * Cs_[j] * Zs[(size_t)j * 2 * D + i];
    v[4] += x * x / cn / 2 / D / sy / sy;
    double l = 6.5 * 6.5 / (sy * sy + 6.5 * 6.5 * cn);
    co += pow(x * l - Sx[i / D][i % D], 2) / 2 / D;
  }
  double q[4] = {0};
  sstat(Ss.data(), q);
  printf("%s: verify %d why %d MB %.3f |c|/c2 %.3f resalt %d; var along c w %.4f e %.4f star %.4f link %.4f z %.3f "
         "(pred z %.3f); hint dens %.5f %.5f %.5f %.5f slope in c^2 %.4f %.4f %.4f %.4f; mu-test %.2f sigma; salt var "
         "%.3f %.3f cross %.2f sig, RR %.3f",
         n, ok, why, sz[3] / 8e6, sqrt(cn) / c2, resalt, v[0], v[1], v[2], v[3], v[4], 1 + cn / c2 / c2, hc_[0], hc_[1],
         hc_[2], hc_[3], hcor[0], hcor[1], hcor[2], hcor[3], cs / sqrt(NW * D / 2.), q[0], q[1], q[2], q[3]);
  if (real_) printf("; posterior std of S %.2f", sqrt(co));
  puts("");
  free(cacc);
  cacc = 0;
}
int main(int ac, char **av) {
  int mode = ac == 4 ? atoi(av[1]) : -1;
  if (mode < 0 || mode > 3) return fputs("usage: simulate 0|1|2|3 G seed\n", stderr), 2;
  G = atoi(av[2]);
  int sd = atoi(av[3]);
  setbuf(stdout, 0);
  params();
  setup(0);
  k3keys();
  RG r(5 + sd);
  k0v.resize(256);
  for (auto &x : k0v) x = r.u() % C;
  trap(sd);
  BW o;
  wit(w, r);
  mktau(w, tau);
  if (mode == 0) {
    printf("s1([R;I]) %.0f, need ssalt >= %.0f; max GS %.2f\n", s1R, sg * s1R, sqrt(*max_element(gn, gn + KG)));
    for (int pt = 1; pt >= 0; pt--) {
      double q[4] = {0};
      vector<int> s(NSALT * 256);
      alignas(64) static double v[RK * 256], a_[RK * 256];
      int bad = 0;
      Ct ct;
      for (int n = 0; n < G; n++) {
        r.uni(v, RK * 256, N2.p);
        pre(v, s.data(), r, pt);
        salted(ct, s.data(), a_);
        for (int i = 0; i < RK * 256; i++) bad += cenp((i64)a_[i] - (i64)v[i], PR[0]) != 0;
        sstat(s.data(), q);
      }
      printf("perturb %d, %d preimages: wrong %d var %.4f %.4f cross %.2f sigma RR %.4f\n", pt, G, bad, q[0] / G,
             q[1] / G, q[2] / sqrt(G), q[3] / G);
    }
  }
  if (mode == 1) {
    prove(o, w, tau, sd);
    printf("accp %.3g ", accp);
    stats("honest", o, 1);
  }
  if (mode == 2) {
    for (int i = 0; i < D; i++) tau[0][i] = cenp(r.u() % pp, pp);
    sim(o, tau, sd);
    stats("simulated (no witness, random tau)", o, 0);
    SK = 0;
    bool k = verify(o, tau);
    printf("same proof under the uniform crs: %d why %d\n", k, why);
  }
  if (mode == 3) {
    prove(o, w, tau, sd, 1);
    verify(o, tau);
    auto z = Zs;
    auto c = Cs_;
    k0v[0] = (k0v[0] + 1) % C;
    prove(o, w, tau, sd, 1);
    verify(o, tau);
    int ok = 0;
    for (int i = 0; i < 2 * D; i++) ok += (z[i] - Zs[i]) / (c[0] - Cs_[0]) == Sx[i / D][i % D];
    printf("coin reuse: S recovered %d/%d\n", ok, 2 * D);
  }
}
