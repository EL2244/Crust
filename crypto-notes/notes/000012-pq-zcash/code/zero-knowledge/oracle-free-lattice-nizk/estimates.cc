// the two sampled rates of Section G: strings that pass the setup check (S1), and attempts whose summaries are short
#include "proof.h"
typedef complex<double> cx;
// x(zeta) at all roots zeta of X^D + 1, in some fixed order
void roots(const double *x, cx *a) {
  static vector<cx> w;
  if (w.empty())
    for (int i = 0; i < D; i++) w.push_back(polar(1.0, M_PI * i / D));
  for (int i = 0; i < D; i++) a[i] = w[i] * x[i];
  for (int h = D / 2; h; h /= 2)
    for (int b = 0; b < D; b += 2 * h)
      for (int t = 0; t < h; t++) {
        cx u = a[b + t], v = a[b + t + h];
        a[b + t] = u + v;
        a[b + t + h] = (u - v) * w[t * (D / h)];
      }
}
// an upper bound on the largest eigenvalue of a positive L x L matrix, within 0.7%: trace(M^256)^(1/256)
double top(const cx (*m)[L]) {
  cx x[L][L], y[L][L];
  memcpy(x, m, sizeof x);
  double lg = 0, e = 1;
  for (int s = 0;; s++, e /= 2) {
    double tr = 0;
    for (int i = 0; i < L; i++) tr += x[i][i].real();
    lg += e * log2(tr);
    if (s == 8) return lg;
    for (int i = 0; i < L; i++)
      for (int j = 0; j < L; j++) {
        y[i][j] = 0;
        for (int k = 0; k < L; k++) y[i][j] += x[i][k] * x[k][j] / (tr * tr);
      }
    memcpy(x, y, sizeof x);
  }
}
int main(int c, char **v) {
  if (c != 5) return fputs("usage: estimates strings attempts g2 g3\n", stderr), 2;
  int strings = atoi(v[1]), attempts = atoi(v[2]);
  double bound[3] = {0, atof(v[3]), atof(v[4])}, most[3] = {0, 0, 0};
  params();
  setup(0);
  double q = 1. * PR[0] * PR[1] * PR[2];
  bound[0] = log2(1.01 * NS * D * ((L - 1) * 0x1p60 + pow(q / 0x1p120, 2)) / 12);
  static int w[NW][D];
  RG r(5);
  int shortb = 0;
  for (int n = 0; n < attempts; n++) {
    St s;
    P *S = new P[2];
    wit(w, r);
    stmt(s, w, r, S, 0);
    kk(s, 0);
    kk(s, 1);
    shortb += max(beop[0], beop[1]) <= BEOP;
    delete[] S;
  }
  P *t = new P, *y = new P[L];
  static cx f[L][D], M[D][L][L];
  int pass = 0;
  for (int n = 0; n < strings; n++) {
    for (int j = 0; j < NW; j++) unip(a[j], 1000 + n, j);
    memset((void *)M, 0, sizeof M);
    double g[3] = {0, 0, 0};
    for (int j = 0; j < NS; j++) {
      mul(*t, a[tri[j][0]], a[tri[j][1]]);
      intt(*t);
      digs(*t, 30, L, y);
      for (int i = 0; i < L; i++) {
        intt(y[i]);
        for (int e = 0; e < D; e++) y[i].v[0][e] = cenp((i64)y[i].v[0][e], PR[0]), g[0] += pow(y[i].v[0][e], 2);
        roots(y[i].v[0], f[i]);
      }
      for (int e = 0; e < D; e++)
        for (int i = 0; i < L; i++)
          for (int k = 0; k < L; k++) M[e][i][k] += conj(f[i][e]) * f[k][e];
    }
    g[0] = log2(g[0]);
    for (int e = 0; e < D; e++) {
      double tr = 0;
      for (int i = 0; i < L; i++) tr += M[e][i][i].real();
      g[1] = max(g[1], log2(tr));
      g[2] = max(g[2], top(M[e]));
    }
    pass += g[0] <= bound[0] && g[1] <= bound[1] && g[2] <= bound[2];
    for (int i = 0; i < 3; i++) most[i] = max(most[i], g[i]);
  }
  printf("%d cells: (S1) holds for %d of %d strings; log2 of the largest values %.3f %.2f %.2f, against Gamma %.3f %.1f "
         "%.1f; summaries short in %d of %d attempts\n",
         NW * D, pass, strings, most[0], most[1], most[2], bound[0], bound[1], bound[2], shortb, attempts);
}
