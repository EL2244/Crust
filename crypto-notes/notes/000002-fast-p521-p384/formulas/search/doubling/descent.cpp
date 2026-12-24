// descent: can K multiplications compute three polynomials in three variables over F_P?  Exhaustive over F_P.
//   usage: descent FILE K part nparts        (K = 5; build with -DP=5 or -DP=7)
//   FILE: first line three weights (for the scaling torus; 0 0 0 = none), then one target a line as terms c*i.j.k = c
//   a^i b^j c^k
// Polynomials are held as their values at NP random points of F_{P^E}.  The first two products run over all
// products of known values; once as many products are left as targets, each must bring a new combination of the targets into the span ("hit").
// The run is complete if the END line shows "big 0".
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <set>
#include <map>
#include <string>
#include <random>
#include <algorithm>
#include <time.h>
using namespace std;
#ifndef P
#define P 5
#endif
#if P == 5
#define E 7
#define Q 78125
#define NP 9
#elif P == 7
#define E 6
#define Q 117649
#define NP 10
#endif
typedef uint8_t B;
struct V {
  B d[64];
  uint32_t x[NP];
}; // digits, indices
static uint32_t ex[2 * Q], lg[Q];
static int inv_[P];
static uint32_t mulx(uint32_t a, uint32_t b) { return (a && b) ? ex[lg[a] + lg[b]] : 0; }
static void toidx(V &v) {
  for (int p = 0; p < NP; p++) {
    uint32_t s = 0;
    for (int k = E - 1; k >= 0; k--) s = s * P + v.d[p * E + k];
    v.x[p] = s;
  }
}
static void todig(V &v) {
  memset(v.d, 0, 64);
  for (int p = 0; p < NP; p++) {
    uint32_t s = v.x[p];
    for (int k = 0; k < E; k++) {
      v.d[p * E + k] = s % P;
      s /= P;
    }
  }
}
static V mul(const V &a, const V &b) {
  V r;
  for (int p = 0; p < NP; p++) r.x[p] = mulx(a.x[p], b.x[p]);
  todig(r);
  return r;
}
static inline B mn(B a, B b) { return a < b ? a : b; }
static inline void axpy(B *__restrict a, const B *__restrict b, int c) { // a+=c*b mod P
  for (int i = 0; i < 64; i++) {
    B x = (B)(a[i] + (B)(c * b[i]));
#if P == 5
    x = mn(x, (B)(x - 10));
    x = mn(x, (B)(x - 10));
    x = mn(x, (B)(x - 5));
#else
    x = mn(x, (B)(x - 21));
    x = mn(x, (B)(x - 21));
    x = mn(x, (B)(x - 14));
    x = mn(x, (B)(x - 7));
#endif
    a[i] = x;
  }
}
static V lincomb(const vector<const V *> &b, const B *c) {
  V r;
  memset(&r, 0, sizeof r);
  for (size_t i = 0; i < b.size(); i++)
    if (c[i]) axpy(r.d, b[i]->d, c[i]);
  return r;
}
struct Ech {
  B r[60][64];
  int pv[60];
  int n = 0;
  void red(B *v) const {
    for (int i = 0; i < n; i++) {
      int c = v[pv[i]];
      if (c) axpy(v, r[i], P - c);
    }
  }
  bool add(const B *u) {
    B *v = r[n];
    memcpy(v, u, 64);
    for (int i = 0; i < n; i++) {
      int c = v[pv[i]];
      if (c) axpy(v, r[i], P - c);
    }
    int k = 0;
    while (k < 64 && !v[k]) k++;
    if (k == 64) return false;
    int s = inv_[v[k]];
    if (s != 1)
      for (int i = 0; i < 64; i++) v[i] = v[i] * s % P;
    pv[n++] = k;
    return true;
  }
};
// polynomial parse
struct Mono {
  int c, a, b, e;
};
static vector<vector<Mono>> TP;
static int wt[3];
static V var[3], one;
static void initF() {
  for (int a = 1; a < P; a++)
    for (int b = 1; b < P; b++)
      if (a * b % P == 1) inv_[a] = b;
  // find primitive polynomial of degree E by brute force
  mt19937 g(5);
  vector<int> c(E);
  while (true) {
    for (int i = 0; i < E; i++) c[i] = g() % P;
    if (!c[0]) continue; // x^E = sum c_i x^i
    uint32_t top = 1;
    for (int i = 0; i < E - 1; i++) top *= P;
    uint32_t v = 1;
    long n = 0;
    do {
      int h = v / top;
      uint32_t w = (v % top) * P; // add h*c
      uint32_t r = 0, m = 1;
      uint32_t t = w;
      for (int i = 0; i < E; i++) {
        r += ((t % P + h * c[i]) % P) * m;
        m *= P;
        t /= P;
      }
      v = r;
      n++;
    } while (v != 1 && n < Q);
    if (n == Q - 1) break;
  }
  uint32_t top = 1;
  for (int i = 0; i < E - 1; i++) top *= P;
  uint32_t v = 1;
  for (long n = 0; n < Q - 1; n++) {
    ex[n] = v;
    ex[n + Q - 1] = v;
    lg[v] = n;
    int h = v / top;
    uint32_t w = (v % top) * P, r = 0, m = 1, t = w;
    for (int i = 0; i < E; i++) {
      r += ((t % P + h * c[i]) % P) * m;
      m *= P;
      t /= P;
    }
    v = r;
  }
  mt19937 r(99);
  for (int k = 0; k < 3; k++) {
    for (int p = 0; p < NP; p++) var[k].x[p] = r() % Q;
    todig(var[k]);
  }
  for (int p = 0; p < NP; p++) one.x[p] = 1;
  todig(one);
}
static V evalp(const vector<Mono> &m) {
  V s;
  memset(&s, 0, sizeof s);
  for (auto &t : m) {
    V u = one;
    for (int i = 0; i < t.a; i++) u = mul(u, var[0]);
    for (int i = 0; i < t.b; i++) u = mul(u, var[1]);
    for (int i = 0; i < t.e; i++) u = mul(u, var[2]);
    axpy(s.d, u.d, ((t.c % P) + P) % P);
  }
  toidx(s);
  return s;
}
struct Node {
  vector<V> w; /*basis mod 1*/
  vector<V> T; /*remaining targets, mod nothing*/
  vector<string> how;
};
static map<int, vector<vector<B>>> PJ;
static const vector<vector<B>> &pj(int n) {
  auto &o = PJ[n];
  if (o.empty())
    for (int lead = 0; lead < n; lead++) {
      long tot = 1;
      for (int i = lead + 1; i < n; i++) tot *= P;
      for (long v = 0; v < tot; v++) {
        vector<B> a(n, 0);
        a[lead] = 1;
        long w = v;
        for (int i = lead + 1; i < n; i++) {
          a[i] = w % P;
          w /= P;
        }
        o.push_back(a);
      }
    }
  return o;
}
static long nfilter = 0, npass = 0, nexact = 0, nfound = 0;
static long big = 0;
static void baseEch(Ech &e, const vector<V> &w) {
  e.n = 0;
  e.add(one.d);
  for (auto &x : w) e.add(x.d);
}
// filter: is some nonzero combination of T in W+Sym2 W?
static bool filt(const vector<V> &w, const vector<V> &T) {
  nfilter++;
  static Ech e;
  baseEch(e, w);
  int n = w.size();
  for (int i = 0; i < n; i++)
    for (int j = i; j < n; j++) {
      if (e.n >= 52) {
        big++;
        return true;
      }
      V q = mul(w[i], w[j]);
      e.add(q.d);
    }
  for (auto &t : T)
    if (!e.add(t.d)) {
      npass++;
      return true;
    }
  return false;
}
static string sh(const vector<B> &f) {
  string s;
  for (B b : f) s += char('0' + b);
  return s;
}
// exact hits
struct Hit {
  vector<B> f, g;
  V fg;
};
static vector<Hit> hits(const vector<V> &w, const vector<V> &T) {
  nexact++;
  vector<Hit> out;
  int n = w.size();
  Ech U;
  baseEch(U, w);
  for (auto &t : T) U.add(t.d);
  vector<pair<int, int>> ij;
  vector<vector<B>> rows;
  for (int i = 0; i < n; i++)
    for (int j = i; j < n; j++) {
      V q = mul(w[i], w[j]);
      vector<B> r(q.d, q.d + 64);
      U.red(r.data());
      rows.push_back(r);
      ij.push_back({i, j});
    }
  int m = rows.size();
  vector<vector<B>> id(m, vector<B>(m, 0));
  for (int i = 0; i < m; i++) id[i][i] = 1;
  int rk = 0;
  for (int c = 0; c < 64 && rk < m; c++) {
    int p = rk;
    while (p < m && !rows[p][c]) p++;
    if (p == m) continue;
    swap(rows[p], rows[rk]);
    swap(id[p], id[rk]);
    int s = inv_[rows[rk][c]];
    for (int i = rk + 1; i < m; i++)
      if (rows[i][c]) {
        int q = P - rows[i][c] * s % P;
        for (int k = 0; k < 64; k++) rows[i][k] = (rows[i][k] + q * rows[rk][k]) % P;
        for (int k = 0; k < m; k++) id[i][k] = (id[i][k] + q * id[rk][k]) % P;
      }
    rk++;
  }
  int kd = m - rk;
  if (kd == 0) return out;
  if (kd > 9) {
    big++;
    fprintf(stderr, "kernel dim %d\n", kd);
    return out;
  }
  Ech W;
  baseEch(W, w);
  int half = inv_[2];
  for (auto &z : pj(kd)) {
    vector<B> s(m, 0);
    for (int i = 0; i < kd; i++)
      if (z[i])
        for (int k = 0; k < m; k++) s[k] = (s[k] + z[i] * id[rk + i][k]) % P;
    // symmetric matrix
    int S[12][12];
    memset(S, 0, sizeof S);
    for (int k = 0; k < m; k++) {
      int i = ij[k].first, j = ij[k].second;
      if (i == j)
        S[i][i] = s[k];
      else
        S[i][j] = S[j][i] = s[k] * half % P;
    }
    // rank <=2 and factor: diagonalise by congruence partially
    int A[12][12];
    memcpy(A, S, sizeof A); // find factorization q(x)= product: use pivot
    // find vector direction with nonzero diagonal else off-diagonal
    int pi = -1, pj2 = -1;
    for (int i = 0; i < n && pi < 0; i++)
      if (A[i][i]) pi = i;
    vector<B> f(n, 0), g(n, 0);
    bool ok = false;
    if (pi >= 0) {
      int a = A[pi][pi]; // q = (1/a)(sum A[pi][j] x_j)^2 + rest
      int l1[12];
      for (int j = 0; j < n; j++) l1[j] = A[pi][j];
      int ia = inv_[a];
      int R[12][12];
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) R[i][j] = ((A[i][j] - ia * l1[i] % P * l1[j]) % P + P) % P;
      int pk = -1;
      for (int i = 0; i < n && pk < 0; i++)
        if (R[i][i]) pk = i;
      bool zero = true;
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
          if (R[i][j]) zero = false;
      if (zero) {
        for (int j = 0; j < n; j++) {
          f[j] = l1[j];
          g[j] = ia * l1[j] % P;
        }
        ok = true;
      } else if (pk >= 0) {
        int b = R[pk][pk];
        int ib = inv_[b];
        int l2[12];
        for (int j = 0; j < n; j++) l2[j] = R[pk][j];
        bool z2 = true;
        for (int i = 0; i < n && z2; i++)
          for (int j = 0; j < n; j++)
            if (((R[i][j] - ib * l2[i] % P * l2[j]) % P + P) % P) {
              z2 = false;
              break;
            }
        if (z2) { // q = ia l1^2 + ib l2^2 ; splits iff -ib/ia = -ib*a square
          int t = (P - ib * a % P) % P;
          int rt = -1;
          for (int u = 1; u < P; u++)
            if (u * u % P == t) rt = u;
          if (rt > 0) { // ia (l1^2 - t l2^2)
            for (int j = 0; j < n; j++) {
              f[j] = ((l1[j] + rt * l2[j]) % P);
              g[j] = ia * (((l1[j] - rt * l2[j]) % P + P) % P) % P;
            }
            ok = true;
          }
        }
      }
    } else {
      for (int i = 0; i < n && pi < 0; i++)
        for (int j = i + 1; j < n; j++)
          if (A[i][j]) {
            pi = i;
            pj2 = j;
            break;
          } // zero diagonal: q=2*A_ij x_i x_j+...
      // q = (2/A_ij) * (row i . x)(row j . x) if rank 2
      int a = A[pi][pj2];
      int ia = inv_[a];
      int c = 2 * ia % P;
      bool good = true;
      for (int i = 0; i < n && good; i++)
        for (int j = 0; j < n; j++) {
          int v = ((long)c * half % P * (A[pi][i] * A[pj2][j] + A[pi][j] * A[pj2][i])) % P;
          if (v != A[i][j]) {
            good = false;
            break;
          }
        }
      if (good) {
        for (int j = 0; j < n; j++) {
          f[j] = A[pi][j];
          g[j] = c * A[pj2][j] % P;
        }
        ok = true;
      }
    }
    if (!ok) continue;
    vector<const V *> bp;
    for (auto &x : w) bp.push_back(&x);
    V fv = lincomb(bp, f.data()), gv = lincomb(bp, g.data());
    toidx(fv);
    toidx(gv);
    V fg = mul(fv, gv);
    B t[64];
    memcpy(t, fg.d, 64);
    W.red(t);
    bool nz = false;
    for (int i = 0; i < 64; i++) nz |= t[i];
    if (!nz) continue;
    memcpy(t, fg.d, 64);
    U.red(t);
    for (int i = 0; i < 64; i++)
      if (t[i]) {
        fprintf(stderr, "internal\n");
        exit(3);
      }
    out.push_back({f, g, fg});
  }
  return out;
}
static set<string> seenW;
static string key(const vector<V> &w) { // canonical rref of span mod 1
  vector<vector<B>> r;
  r.push_back(vector<B>(one.d, one.d + 64));
  for (auto &x : w) r.push_back(vector<B>(x.d, x.d + 64));
  int n = r.size(), rk = 0;
  for (int c = 0; c < 64 && rk < n; c++) {
    int p = rk;
    while (p < n && !r[p][c]) p++;
    if (p == n) continue;
    swap(r[p], r[rk]);
    int s = inv_[r[rk][c]];
    for (int k = 0; k < 64; k++) r[rk][k] = r[rk][k] * s % P;
    for (int i = 0; i < n; i++)
      if (i != rk && r[i][c]) {
        int q = P - r[i][c];
        for (int k = 0; k < 64; k++) r[i][k] = (r[i][k] + q * r[rk][k]) % P;
      }
    rk++;
  }
  string s;
  for (int i = 0; i < rk; i++) s.append((char *)r[i].data(), 64);
  return s;
}
static vector<V> remT(const vector<V> &w, const vector<V> &T) {
  Ech e;
  baseEch(e, w);
  vector<V> o;
  for (auto &t : T)
    if (e.add(t.d)) o.push_back(t);
  return o;
}
static map<string, long> stat;
static int K;
static int maxprint = 30;
static void rec(const vector<V> &w, const vector<V> &T, int used, string how);
static void tryFree(const vector<V> &w, const vector<V> &T, int used, string how) { // all products of members
  int n = w.size();
  auto &F = pj(n);
  vector<V> fv(F.size());
  vector<const V *> bp;
  for (auto &x : w) bp.push_back(&x);
  for (size_t i = 0; i < F.size(); i++) {
    fv[i] = lincomb(bp, F[i].data());
    toidx(fv[i]);
  }
  Ech W;
  baseEch(W, w);
  vector<V> w2 = w;
  w2.push_back(V());
  int needHits = T.size();
  int left = K - used - 1;
  for (size_t i = 0; i < F.size(); i++)
    for (size_t j = i; j < F.size(); j++) {
      V q = mul(fv[i], fv[j]);
      w2.back() = q;
      if (left == needHits) {
        if (!filt(w2, T)) continue;
      }
      B t[64];
      memcpy(t, q.d, 64);
      W.red(t);
      bool nz = false;
      for (int k = 0; k < 64; k++) nz |= t[k];
      if (!nz) continue;
      rec(w2, T, used + 1, how + " F(" + sh(F[i]) + ")(" + sh(F[j]) + ")");
    }
}
static void rec(const vector<V> &w, const vector<V> &T0, int used, string how) {
  vector<V> T = remT(w, T0);
  int need = T.size();
  if (need == 0) {
    nfound++;
    if (nfound <= maxprint) {
      printf("FOUND with %d products:%s\n", used, how.c_str());
      fflush(stdout);
    }
    return;
  }
  int left = K - used;
  if (left < need) return;
  if (left == need) {
    if (!filt(w, T)) return;
    string k = key(w);
    if (!seenW.insert(k).second) return;
    auto h = hits(w, T);
    stat["hit at " + to_string(used) + " need " + to_string(need)] += h.size();
    for (auto &x : h) {
      vector<V> w2 = w;
      w2.push_back(x.fg);
      rec(w2, T, used + 1, how + " H(" + sh(x.f) + ")(" + sh(x.g) + ")");
    }
    return;
  }
  // left>need: a free product allowed; (hits are among the free ones)
  string k = key(w) + char('0' + left - need);
  if (!seenW.insert(k).second) return;
  stat["free expansions at " + to_string(used) + " need " + to_string(need)]++;
  tryFree(w, T, used, how);
}
int main(int ac, char **av) {
  initF();
  K = atoi(av[2]);
  int part = atoi(av[3]), np = atoi(av[4]);
  FILE *fp = fopen(av[1], "r");
  char line[1 << 16]; // first line weights; then lines: c*a.b.e ...
  fgets(line, sizeof line, fp);
  sscanf(line, "%d %d %d", wt, wt + 1, wt + 2);
  while (fgets(line, sizeof line, fp)) {
    vector<Mono> m;
    char *p = line;
    while (*p) {
      int num, den = 1, a, b, e, n = 0;
      while (*p == ' ') p++;
      if (sscanf(p, "%d%n", &num, &n) != 1) break;
      p += n;
      if (*p == '/') {
        p++;
        sscanf(p, "%d%n", &den, &n);
        p += n;
      }
      if (*p != '*') break;
      p++;
      sscanf(p, "%d.%d.%d%n", &a, &b, &e, &n);
      p += n;
      int c = ((num % P) + P) % P * inv_[((den % P) + P) % P] % P;
      if (den % P == 0) {
        printf("bad denominator\n");
        return 1;
      }
      m.push_back({c, a, b, e});
    }
    if (m.size()) TP.push_back(m);
  }
  vector<V> T;
  for (auto &m : TP) T.push_back(evalp(m));
  vector<V> w0 = {var[0], var[1], var[2]};
  T = remT(w0, T);
  if (T.size() != TP.size()) printf("note: %zu of %zu targets independent\n", T.size(), TP.size());
  // w1 up to torus: homogeneous products of linear forms
  auto &L = pj(3);
  auto mkq = [&](const vector<B> &f, const vector<B> &g) {
    vector<int> q(6, 0);
    int k = 0;
    for (int i = 0; i < 3; i++)
      for (int j = i; j < 3; j++) { q[k++] = (i == j ? f[i] * g[i] : f[i] * g[j] + f[j] * g[i]) % P; }
    int s = 0;
    for (int x : q)
      if (x) {
        s = inv_[x];
        break;
      }
    for (int &x : q) x = x * s % P;
    return q;
  };
  map<vector<int>, pair<int, int>> dec;
  for (size_t i = 0; i < L.size(); i++)
    for (size_t j = i; j < L.size(); j++) {
      auto q = mkq(L[i], L[j]);
      if (!dec.count(q)) dec[q] = {i, j};
    }
  set<vector<int>> seen;
  vector<pair<int, int>> reps;
  for (auto &kv : dec) {
    if (seen.count(kv.first)) continue;
    for (int t = 1; t < P; t++) {
      vector<int> q = kv.first;
      int k = 0;
      for (int i = 0; i < 3; i++)
        for (int j = i; j < 3; j++) {
          int e = wt[i] + wt[j], s = 1;
          for (int z = 0; z < e; z++) s = s * t % P;
          q[k] = q[k] * s % P;
          k++;
        }
      int s = 0;
      for (int x : q)
        if (x) {
          s = inv_[x];
          break;
        }
      for (int &x : q) x = x * s % P;
      seen.insert(q);
    }
    reps.push_back(kv.second);
  }
  vector<const V *> bp = {&w0[0], &w0[1], &w0[2]};
  vector<V> Lv;
  for (auto &f : L) {
    V v = lincomb(bp, f.data());
    toidx(v);
    Lv.push_back(v);
  }
  vector<V> lin;
  vector<vector<B>> linc;
  for (int v = 0; v < P * P * P; v++) {
    B c[3] = {(B)(v % P), (B)(v / P % P), (B)(v / P / P)};
    V q = lincomb(bp, c);
    toidx(q);
    lin.push_back(q);
  }
  time_t t0 = time(0);
  long nW2 = 0, nPairs = 0;
  for (size_t a = 0; a < reps.size(); a++) {
    V w1 = mul(Lv[reps[a].first], Lv[reps[a].second]);
    vector<V> W1 = w0;
    W1.push_back(w1);
    string h1 = " w1=(" + sh(L[reps[a].first]) + ")(" + sh(L[reps[a].second]) + ")";
    auto go = [&](const V &w2, string h) {
      if (nPairs++ % np != part) return;
      nW2++;
      vector<V> W2 = W1;
      W2.push_back(w2);
      Ech e;
      baseEch(e, W1);
      if (!e.add(w2.d)) return;
      rec(W2, T, 2, h1 + h);
    };
    // free products from W1 : types
    vector<V> TT = remT(W1, T);
    if (TT.size() < T.size()) printf("target after one product:%s\n", h1.c_str());
    for (auto &kv : dec)
      go(mul(Lv[kv.second.first], Lv[kv.second.second]),
         " w2=(" + sh(L[kv.second.first]) + ")(" + sh(L[kv.second.second]) + ")");
    char b[64];
    for (size_t g = 0; g < L.size(); g++)
      for (size_t l = 0; l < lin.size(); l++) {
        V u = w1;
        axpy(u.d, lin[l].d, 1);
        toidx(u);
        sprintf(b, " w2=(w1+lin%zu)(%s)", l, sh(L[g]).c_str());
        go(mul(u, Lv[g]), b);
      }
    for (size_t l = 0; l < lin.size(); l++)
      for (size_t m = l; m < lin.size(); m++) {
        V u = w1, v = w1;
        axpy(u.d, lin[l].d, 1);
        axpy(v.d, lin[m].d, 1);
        toidx(u);
        toidx(v);
        sprintf(b, " w2=(w1+lin%zu)(w1+lin%zu)", l, m);
        go(mul(u, v), b);
      }
    if (a % 20 == (size_t)part % 20) {
      fprintf(stderr, "w1 %zu/%zu W2 %ld filt %ld pass %ld exact %ld found %ld t %ld\n", a, reps.size(), nW2, nfilter,
              npass, nexact, nfound, (long)(time(0) - t0));
    }
  }
  printf("END P=%d K=%d part %d/%d: W2 %ld filtered %ld pass %ld exact %ld big %ld found %ld seconds %ld\n", P, K, part,
         np, nW2, nfilter, npass, nexact, big, nfound, (long)(time(0) - t0));
  for (auto &s : stat) printf("  %s: %ld\n", s.first.c_str(), s.second);
}
