// The solver of term_rivals_slopes.py. For each input line "B v cap" it solves tables W on the 202 cells of the score, at slopes k from the top down in steps of 1/4,
// and prints "B v k log2(error)". The rate of a table is exp(-k B - B^2 / 2), its ratio R stays under cap in the mean of each cell, and W is 0 on the last cell.
// The error is the damped second moment, the sum of v^j r_j^2 over the Hermite coefficients r_j of R. It is read off the table as solved, to order 60, with a bound on the rest.
// A slope at which Newton's method on the dual problem misses the rate by 0.02 or more prints no line. It needs the 80-bit long double of x86.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef long double F;
typedef vector<F> V;
typedef vector<V> M;
static const F INF = 1e300L, PI = 3.141592653589793238462643383279L;
F phi(F x) { return expl(-x * x / 2) / sqrtl(2 * PI); }
F up(F x) { return erfcl(x / sqrtl(2.0L)) / 2; }
F dPhi(F a, F b) {
  if (a >= INF || b <= -INF) return 0;
  if (a <= -INF && b >= INF) return 1;
  if (a <= -INF) return up(-b);
  if (b >= INF) return up(a);
  return a > 0 ? up(a) - up(b) : up(-b) - up(-a);
}
// The cells at the shift B: masses w under the nonce, tg under the target and w2 for the variance; mom[j][k] is the integral of phi(x) h_j(x + B) over cell k.
struct T {
  F B;
  int K, J;
  V e, w, tg, w2;
  M mom, H;
  T(F B_, int J_) : B(B_), J(J_) {
    e.push_back(-INF);
    for (int k = 0; k <= 200; k++) e.push_back(-10 + 0.1L * k);
    e.push_back(INF);
    K = e.size() - 1;
    M Fm(e.size(), V(J + 1, 0));
    for (size_t a = 0; a < e.size(); a++) {
      F x = e[a];
      if (fabsl(x) >= INF) continue;
      V h(J + 1);
      h[0] = 1;
      h[1] = x;
      for (int i = 1; i < J; i++) h[i + 1] = (x * h[i] - sqrtl(i) * h[i - 1]) / sqrtl(i + 1);
      F p = phi(x);
      for (int i = 1; i <= J; i++) Fm[a][i] = -p * h[i - 1] / sqrtl(i);
    }
    M C(J + 1, V(J + 1, 0));
    for (int j = 0; j <= J; j++)
      for (int i = 0; i <= j; i++) C[j][i] = expl(lgammal(j + 1) / 2 - lgammal(i + 1) / 2 - lgammal(j - i + 1)) * powl(B, j - i);
    w.resize(K);
    tg.resize(K);
    w2.resize(K);
    mom.assign(J + 1, V(K, 0));
    H.assign(J + 1, V(K, 0));
    auto sh = [&](F x, F s) { return fabsl(x) >= INF ? x : x + s; };
    for (int k = 0; k < K; k++) {
      w[k] = dPhi(e[k], e[k + 1]);
      tg[k] = dPhi(sh(e[k], B), sh(e[k + 1], B));
      w2[k] = expl(B * B) * dPhi(sh(e[k], -B), sh(e[k + 1], -B));
      V d(J + 1);
      d[0] = w[k];
      for (int i = 1; i <= J; i++) d[i] = Fm[k + 1][i] - Fm[k][i];
      for (int j = 0; j <= J; j++) {
        F s = 0;
        for (int i = 0; i <= j; i++) s += C[j][i] * d[i];
        mom[j][k] = s;
        H[j][k] = s / w[k];
      }
    }
  }
};
// Gaussian elimination with pivots.
bool lin(M A, V b, V &x) {
  int n = b.size();
  for (int i = 0; i < n; i++) {
    int p = i;
    for (int r = i + 1; r < n; r++)
      if (fabsl(A[r][i]) > fabsl(A[p][i])) p = r;
    swap(A[p], A[i]);
    swap(b[p], b[i]);
    if (A[i][i] == 0) return false;
    for (int r = i + 1; r < n; r++) {
      F f = A[r][i] / A[i][i];
      if (f == 0) continue;
      for (int c = i; c < n; c++) A[r][c] -= f * A[i][c];
      b[r] -= f * b[i];
    }
  }
  x.assign(n, 0);
  for (int i = n - 1; i >= 0; i--) {
    F s = b[i];
    for (int c = i + 1; c < n; c++) s -= A[i][c] * x[c];
    x[i] = s / A[i][i];
  }
  return true;
}
// The problem at one slope: W = W0 (1 + d), with d between -1 and hi, has least sum of tg d^2 / 2 and of r_j^2 / (2 pen_j). The vector a holds the dual variables.
struct S {
  T &t;
  F p;
  V W0, hi;
  S(T &t_, F k, F cap) : t(t_) {
    p = expl(-k * t.B - t.B * t.B / 2);
    W0.resize(t.K);
    hi.resize(t.K);
    for (int i = 0; i < t.K; i++) {
      W0[i] = p * t.tg[i] / t.w[i];
      hi[i] = min((F)1, cap * W0[i]) / W0[i] - 1;
      if (i == t.K - 1) hi[i] = -1;
    }
  }
  F ev(const V &a, const V &pen, V &d, V &g, vector<char> &fr) {
    int K = t.K, J = a.size() - 1;
    d.resize(K);
    fr.assign(K, 0);
    F D = 0;
    for (int k = 0; k < K; k++) {
      F r = 0;
      for (int j = 0; j <= J; j++) r += a[j] * t.H[j][k];
      if (r >= hi[k]) d[k] = hi[k];
      else if (r <= -1) d[k] = -1;
      else {
        d[k] = r;
        fr[k] = 1;
      }
      D += t.tg[k] * d[k] * d[k] / 2;
    }
    g.assign(J + 1, 0);
    for (int j = 0; j <= J; j++) {
      F s = 0;
      for (int k = 0; k < K; k++) s += t.tg[k] * (1 + d[k]) * t.H[j][k];
      if (j == 0) s -= 1;
      D -= a[j] * s + pen[j] * a[j] * a[j] / 2;
      g[j] = s + pen[j] * a[j];
    }
    return D;
  }
  bool solve(V &a, const V &pen, V &d, F tol) {
    int J = a.size() - 1, K = t.K;
    V g;
    vector<char> fr;
    F D = ev(a, pen, d, g, fr);
    for (int it = 0; it < 200; it++) {
      F mx = 0;
      for (int j = 0; j <= J; j++) mx = max(mx, fabsl(g[j]) / sqrtl(1 + pen[j]));
      if (mx < tol) return true;
      M A(J + 1, V(J + 1, 0));
      for (int i = 0; i <= J; i++) {
        for (int j = i; j <= J; j++) {
          F s = 0;
          for (int k = 0; k < K; k++)
            if (fr[k]) s += t.tg[k] * t.H[i][k] * t.H[j][k];
          A[i][j] = A[j][i] = s;
        }
        A[i][i] += pen[i] + 1e-18L;
      }
      V sc(J + 1);
      for (int i = 0; i <= J; i++) sc[i] = 1 / sqrtl(A[i][i]);
      for (int i = 0; i <= J; i++)
        for (int j = 0; j <= J; j++) A[i][j] *= sc[i] * sc[j];
      V b(J + 1);
      for (int i = 0; i <= J; i++) b[i] = -g[i] * sc[i];
      V st;
      if (!lin(A, b, st)) return false;
      for (int i = 0; i <= J; i++) st[i] *= sc[i];
      F s = 1;
      V a2(J + 1), d2, g2;
      vector<char> f2;
      F D2;
      int n = 0;
      for (;;) {
        for (int i = 0; i <= J; i++) a2[i] = a[i] + s * st[i];
        D2 = ev(a2, pen, d2, g2, f2);
        if (D2 >= D - 1e-18L * fabsl(D) - 1e-30L) break;
        s /= 2;
        if (++n > 50) return mx < tol * 1e3;
      }
      a = a2;
      d = d2;
      g = g2;
      fr = f2;
      D = D2;
    }
    return false;
  }
};
int main() {
  double B_, v_, cap_;
  while (scanf("%lf %lf %lf", &B_, &v_, &cap_) == 3) {
    if (!(v_ > 0 && v_ < 1)) { fprintf(stderr, "v must be in (0,1)\n"); exit(2); }
    F B = B_, v = v_;
    int JE = 60, J = min(40, (int)(44 / -log2(v_)) + 14);
    T t(B, JE);
    V a(J + 1, 0), d;
    auto pens = [&](F mu) {
      V pen(J + 1, 0);
      for (int j = 1; j <= J; j++) pen[j] = mu / powl(v, j);
      return pen;
    };
    auto ev = [&](const V &W, F &sl) { // the error and the slope of a table
      F p = 0, c2 = 0;
      for (int k = 0; k < t.K; k++) {
        p += W[k] * t.w[k];
        c2 += W[k] * W[k] * t.w2[k];
      }
      c2 = c2 / (p * p) - 1;
      F rest = c2, N2 = 0, pw = 1;
      for (int j = 1; j <= JE; j++) {
        F s = 0;
        for (int k = 0; k < t.K; k++) s += W[k] * t.mom[j][k];
        s /= p;
        rest -= s * s;
        pw *= v;
        N2 += pw * s * s;
      }
      sl = (-logl(p) - B * B / 2) / B;
      return N2 + pw * v * max(rest, (F)0);
    };
    F mu = 1;
    bool first = true;
    for (F k = min(7.0, ceil(4 * (2.2 + 8.2 * sqrt(v_))) / 4); k > 0.05L; k -= 0.25L) {
      S s(t, k, cap_);
      F best = 1e9, bs = k;
      V ba = a;
      if (first) {
        for (int l = 0; l <= 64; l += 4) s.solve(a, pens(powl(2, -l)), d, 1e-15L);
        mu = powl(2, -64);
        first = false;
      }
      for (int it = 0; it < 3; it++) {
        V a2 = a;
        s.solve(a2, pens(mu), d, max((F)1e-15L, sqrtl(mu) * 1e-6L));
        V W(t.K);
        for (int i = 0; i < t.K; i++) W[i] = min((F)1, max((F)0, s.W0[i] * (1 + d[i])));
        F sl, n2 = ev(W, sl);
        if (n2 < best && fabsl(sl - k) < 0.02L) {
          best = n2;
          bs = sl;
          ba = a2;
        }
        F m2 = max(powl(2, -64), n2 * 4);
        if (m2 < 2 * mu && m2 > mu / 2) break;
        mu = m2;
        a = a2;
      }
      a = ba;
      if (best < 1e8) printf("%.4f %.4f %.4f %.3f\n", B_, v_, (double)bs, (double)log2l(best));
      if (best > powl(2, -9) && best < 1e8) break;
    }
    fflush(stdout);
  }
}
