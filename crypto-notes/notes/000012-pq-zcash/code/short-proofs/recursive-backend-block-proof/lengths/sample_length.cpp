// sample_length.cpp: the shortest sample that the projected-quotient test allows, by the loader's own bounds and,
// for the staggered test, by all terms of Theorem 5 but the sum over pairs, which is slow and is left to the final check.
//
// Reads lines "sp n k a L D kappa pin gamma step" and prints "t t0 l0 l2" for each, or "0 0 0 0" if no sample serves.
//   sp            1 for the staggered test, 0 for the plain one
//   n, k, a       length, dimension and agreement; the field has 2^L elements
//   D, kappa      the final claim has gap D and dimension kappa D
//   pin, gamma    the bits asked of the sample (and of the first projection), and of the last projection
//   step          the staggered search stops within this many symbols of the least t
// t is the least degree of the sample. It is not yet rounded to a degree that the layer can use.
// For the plain test, t0 is the cut-off and l0 is the shape's lw0. For the staggered test, l0 and l2 are the shape's.
//
// g++ -O2 -std=c++17 -fopenmp -I../../../shared/terminal-common sample_length.cpp -o sample_length
#define main certificate_main
#include "../../projected-quotient-staggered/certificate.cpp"
#undef main
#include "staggered.h"

struct Query {
  int sp, k, a, L, D, kappa, step;
  double n, pin, gamma;
};
struct Answer {
  int t = 0, t0 = 0;
  double l0 = 0, l2 = 0;
};

static double logsum(double x, double y) { return max(x, y) + log2(1 + exp2(-fabs(x - y))); }
static double round4(double x) { return ceil(x * 1e4) / 1e4; }

// The plain test, as in terminal/certify.h. Everything but a factor 2^(-t L) is independent of t.
static Answer plain(const Query &q) {
  int k = q.k, a = q.a, L = q.L, m = 3 * a + 9;
  if (3. * a > q.n) return {};
  vector<double> lf(m), cn(m);
  for (int i = 1; i < m; i++) lf[i] = lf[i - 1] + log2(i), cn[i] = cn[i - 1] + log2((q.n - i + 1) / i);
  auto C = [&](int x, int z) { return lf[x] - lf[z] - lf[x - z]; };
  double ex = q.n / exp2(2 * L) / log(2), ln = log2(q.n), c0 = -log2(1 - exp2(-L)), lw = round4(q.gamma + 3);
  int t0 = 1;
  auto late = [&](int x) {
    return logsum(logsum(cn[k - 1] + cn[x] - C(a, k - 1) - 2. * x * L, 2 - lw), -2. * q.D * L + ex);
  };
  while (t0 <= a - k + 1 && late(t0) >= -q.gamma) t0++;
  if (t0 > a - k + 1) return {};
  double sum[2] = {-1e9, -1e9}, split = -1e9;
  for (int S = 0; S < t0; S++)
    for (int U = 0; S + U < t0; U++) {
      double w = -2. * L * (S + U) + U * ln - lf[U] + ex, N = L * S + c0 + cn[k + S] - C(a - U, k + S);
      if (a - U >= k + 2 * S) N = min(N, cn[k + 2 * S] - C(a - U, k + 2 * S));
      int light = !(w > -lw);
      if (!light && S >= q.D) return {};
      if (light) N += w;
      if (N > sum[light] - 60) sum[light] = logsum(sum[light], N);
    }
  for (int i = 0; i < t0; i++) split = logsum(split, cn[k - 1 + i] + cn[2]);
  double pc = log2(k + 2 * t0) + 1e-3;
  double top = logsum(logsum(2 * sum[0] + pc - 1, 2 * sum[1] + pc + 2 * lw), lw - 1 + split);
  int t = max({t0, 2, (int)ceil((top + q.pin + .01) / L)});
  if (a + 2. * t + 9 > q.n) return {};
  return {t, t0, lw, 0};
}

// Sh::cert of certificate.cpp without its call of pairs: can a sample of degree e give these bits?
static bool theorem5(Sh &s, int e, R pin, R gamma) {
  R room = 1 - exp2l(gamma - (R)s.cp * s.L);
  if (room <= 0) return false;
  I LS = s.LS, mu = dn(log2l(room / 3.07) - gamma), eps = dn(-pin - 3), be = mu + eps, sh = dn(-pin - 4.01), eL = e * LS;
  int rho = 1, r1 = 0;
  while (rho <= s.Ab && s.b(rho) - 2 * rho * LS - mu > sh) rho++;
  if (rho > s.Ab || rho > e) return false;
  int r = rho - 1, n0 = min(rho, max(0, s.Ab - s.ep)), r2 = n0;
  while (r1 < rho && s.w(1, 0, r1) > sh) r1++;
  while (r2 < rho && s.Cn(s.A) - (r2 + s.Ab) * LS - mu > sh) r2++;
  I p2 = up(log2l(s.d + 2 * r + 1)) + S - eL, p3 = up(log2l(2 * s.d + 3 * rho + 1)) + S - 2 * eL;
  Acc s0, s1, bb, pre;
  for (int v = 0; v <= min(r, s.Ab - 2); v++)
    if (v < r1)
      s0.add(s.b(v + 2));
    else
      pre.add(s.b(v + 2)), s1.add(pre.lg() + s.b(v + 2) - v * LS);
  for (int v = n0; v < r2; v++) bb.add(s.Cn(s.A) + max(0LL, s.q1 + (2 * v + 1 - s.Ab) * LS) - (v + s.Ab) * LS);
  I S0 = s0.lg() + 2 * s.q1 - eL - be, S1 = s1.lg() + S + 3 * s.q1 + p3 - 2 * be,
    B = bb.a ? 2 * bb.lg() + p2 - 2 * be : NEG, tW = min(mu - 4 * S, sh - 6 * S);
  auto cl = [&](int i, int u) {
    int j = max(0, s.k + 2 * i - e);
    return s.w(2, i, u) + s.Cn(j) - s.Cd(s.A - u, j);
  };
  for (int margin : {30, 9, 5}) {
    I tH = (dn(-pin - 2) - p3) / 3 + be - margin * S;
    vector<int> low;
    for (int i = 0; i <= r; i++) {
      int m = -1;
      for (int u = 0; i + u <= r && s.k + 2 * i + u <= s.A; u++)
        if (s.w(1, i, u) > tW || s.Lc(i, u) + s.w(2, i, u) > tH || cl(i, u) - mu > sh - 8 * S) m = u;
      if (m < 0) break;
      low.push_back(m);
    }
    Acc high, classes, odds;
    for (int u = 0; u <= r; u++) {
      I m = NEG;
      for (int i = 0; i + u <= r; i++)
        if (i >= (int)low.size() || u > low[i])
          high.add(s.Lc(i, u) + s.w(2, i, u)), classes.add(cl(i, u)), m = max(m, s.w(1, i, u));
      odds.add(m);
    }
    I H = high.a ? 3 * (high.lg() - be) + p3 : NEG;
    I first = sum({-eL, s.w(1, 0, r1), s.w(1, 0, n0), odds.lg(), eps + up(log2l(5)), s.b(rho) - 2 * rho * LS - mu,
                   r2 < rho ? s.Cn(s.A) - (r2 + s.Ab) * LS - mu : NEG, classes.lg() - mu});
    if (first <= dn(-pin) && sum({S0, S1, B, H}) <= dn(-pin - 1)) return true;
  }
  return false;
}

static Answer staggered(const Query &q) {
  int k = q.k, a = q.a, L = q.L;
  if (k > 4000 || a > 3 * k || a < k + 8 || 3. * a > q.n) return {};
  double e = q.n / exp2(L) / log(2), room = exp2(-q.gamma) - exp2(e - L * q.D);
  if (room <= 0) return {};
  double l2 = round4(log2(3.02 / room) - 2 + 1e-3);
  // With a share this large, the bound on denominators must be the gap itself.
  if (ceil((l2 + 4 + ceil(e)) / L) < q.D) l2 = round4(log2(3.02) - 1 + q.gamma);
  double l0 = round4(q.pin - .6);
  Sh shape(q.n, k, L, a, q.kappa * q.D, q.D);
  auto ok = [&](int t) {
    if (!theorem5(shape, t, q.pin, q.gamma)) return false;
    auto b = stag(q.n, k, a, L, q.kappa * q.D, q.D, l0, l2, t);
    return b[0] > q.pin + .02 && b[1] > q.pin && b[2] > q.gamma;
  };
  // The list of candidates has about 2^(T L) members. A sample longer than 1.75 T is never worth its bytes.
  double T = 0;
  for (int i = 0; i < k; i++) T += log2((q.n - i) / (a - i)) / L;
  int lo = T, hi = min(2. * k, T * (k > 700 ? 1.45 : 1.75) + 30);
  if (!ok(hi)) return {};
  while (hi - lo > q.step) {
    int mid = (lo + hi) / 2;
    (ok(mid) ? hi : lo) = mid;
  }
  return {hi, 0, l0, l2};
}

int main() {
  for (int i = 0; i < 1024; i++) tab[i] = ceill(exp2l(40 + (i + 1) / 1024.L)) + 1;
  vector<Query> in;
  for (Query q; scanf("%d %lf %d %d %d %d %d %lf %lf %d", &q.sp, &q.n, &q.k, &q.a, &q.L, &q.D, &q.kappa, &q.pin,
                      &q.gamma, &q.step) == 10;)
    in.push_back(q);
  vector<Answer> out(in.size());
#pragma omp parallel for schedule(dynamic)
  for (size_t i = 0; i < in.size(); i++) out[i] = in[i].sp ? staggered(in[i]) : plain(in[i]);
  for (auto &x : out) printf("%d %d %.4f %.4f\n", x.t, x.t0, x.l0, x.l2);
}
