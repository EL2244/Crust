// A lower bound, without sampling, on the probability that a last challenge is admissible.
//
// Cut the tree at depth d0. For each node at the cut and each block size, take the least fraction
// of a block's leaves that lie below that node. The hidden inner nodes are at most the distinct
// ancestors down to the cut, plus a whole path below the cut for each block. We sum, over the ways
// of placing the blocks' hidden leaves that then reveal at most T_open nodes, the product of the
// fractions. All arithmetic is on non-negative doubles, so nothing cancels.

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <map>
#include <string>
#include <vector>

using namespace std;
typedef vector<double> V;

// There are n1 = t1 blocks of k bits and n2 of k - 1 bits. own gives the block of each leaf.
int tau, t1, k, d0, n1, n2, C;
long L;
vector<int> own;
map<string, V> memo;

// The depth of node a.
int dep(long a) {
  int d = 0;
  while (a) {
    a = (a - 1) / 2;
    d++;
  }
  return d;
}

// The index of the weight for a long blocks, b short blocks and c < C counted nodes.
inline int ix(int a, int b, int c) { return (a * (n2 + 1) + b) * C + c; }

// Counts each block's leaves below node a, and finds their greatest depth.
void leaves(long a, vector<long> &cnt, int &mx) {
  if (a >= L - 1) {
    cnt[own[a - (L - 1)]]++;
    mx = max(mx, dep(a));
    return;
  }
  leaves(2 * a + 1, cnt, mx);
  leaves(2 * a + 2, cnt, mx);
}

int base; // the inner nodes on a shortest path below the cut

// Computes the weights of the subtree of node a, at depth d, and returns their key in memo.
string go(long a, int d) {
  if (d == d0) {
    assert(a < L - 1);
    vector<long> c(tau, 0);
    int mx = 0;
    leaves(a, c, mx);
    long a1 = 1e9, a2 = 1e9;
    for (int i = 0; i < tau; i++) {
      if (i < t1)
        a1 = min(a1, c[i]);
      else
        a2 = min(a2, c[i]);
    }
    if (!n1)
      a1 = 0;
    if (!n2)
      a2 = 0;
    int ex = mx - d0 - 1 - base;
    assert(ex == 0 || ex == 1);
    string s = "(" + to_string(a1) + "," + to_string(a2) + "," + to_string(ex) + ")";
    if (!memo.count(s)) {
      V w((n1 + 1) * (n2 + 1) * C, 0);
      double m1 = a1 / ldexp(1, k), m2 = a2 / ldexp(1, k - 1);
      for (int x = 0; x <= n1; x++)
        for (int y = 0; y <= n2; y++) {
          int cc = (x + y ? 1 : 0) + ex * (x + y);
          if (cc < C)
            w[ix(x, y, cc)] = pow(m1, x) / tgamma(x + 1) * pow(m2, y) / tgamma(y + 1);
        }
      memo[s] = w;
    }
    return s;
  }
  string l = go(2 * a + 1, d + 1), r = go(2 * a + 2, d + 1), s = "[" + l + r + "]";
  static map<string, int> id;
  if (!id.count(s)) {
    int n = id.size();
    id[s] = n;
  }
  string key = "#" + to_string(id[s]) + "_" + to_string(d0) + "_" + to_string(tau) + "_" +
               to_string(k) + "_" + to_string(t1);
  if (!memo.count(key)) {
    V &A = memo[l], &B = memo[r];
    V w(A.size(), 0);
    for (int x = 0; x <= n1; x++)
      for (int y = 0; y <= n2; y++)
        for (int c = 0; c < C; c++) {
          double p = A[ix(x, y, c)];
          if (p == 0)
            continue;
          for (int u = 0; x + u <= n1; u++)
            for (int v = 0; y + v <= n2; v++) {
              int inc = (x + y + u + v) ? 1 : 0;
              const double *b = &B[ix(u, v, 0)];
              double *o = &w[ix(x + u, y + v, 0)];
              for (int e = 0; c + e + inc < C; e++)
                o[c + e + inc] += p * b[e];
            }
        }
    memo[key] = w;
  }
  return key;
}

int main() {
  struct P {
    const char *n;
    int lam, tau, w, T;
  };
  P ps[] = {
      {"128s", 128, 11, 7, 102},    {"128f", 128, 17, 8, 108},    {"192s", 192, 16, 12, 162},
      {"192f", 192, 24, 8, 163},    {"256s", 256, 22, 6, 225},    {"256f", 256, 33, 8, 229},
      {"EM-128s", 128, 11, 7, 103}, {"EM-128f", 128, 17, 8, 105}, {"EM-192s", 192, 16, 8, 162},
      {"EM-192f", 192, 25, 8, 171}, {"EM-256s", 256, 22, 6, 218}, {"EM-256f", 256, 33, 8, 229}};
  for (auto &p : ps) {
    int n = p.lam - p.w;
    tau = p.tau;
    k = n / tau + 1;
    t1 = n % tau;
    n1 = t1;
    n2 = tau - t1;
    L = (long)t1 * (1L << k) + (long)n2 * (1L << (k - 1));
    own.assign(L, -1);
    long h = 1L << (k - 1);
    for (int i = 0; i < tau; i++)
      for (long j = 0; j < (i < t1 ? 2 * h : h); j++) {
        long a = j < h ? tau * j + i : tau * h + t1 * (j - h) + i;
        assert(own[a] < 0);
        own[a] = i;
      }
    int Dmin = dep(L - 1);
    double best = 0;
    int bd = 0;
    for (d0 = 3; d0 <= Dmin - 6; d0++) {
      base = Dmin - d0 - 1;
      C = p.T + tau - 1 - base * tau + 1;
      if (C <= 0)
        continue;
      memo.clear();
      V &w = memo[go(0, 0)];
      double s = 0;
      for (int c = 0; c < C; c++)
        s += w[ix(n1, n2, c)];
      s *= tgamma(n1 + 1) * tgamma(n2 + 1);
      if (s > best)
        best = s, bd = d0;
    }
    double pa = best / ldexp(1, p.w);
    printf("%s cut %d p_open>=%.4g log2 padm>=%.2f log2 (1-padm)^(2^32)<=%.4g\n", p.n, bd, best,
           log2(pa), ldexp(1, 32) * log1p(-pa) / log(2));
    fflush(stdout);
  }
}
