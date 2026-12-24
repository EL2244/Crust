
// columns SEEDFILE wS RUNS SEED N T0 T1: simulated annealing over graphs of sums of table points and over the choice of
// the sums that share a denominator. wS prices a squaring; RUNS runs of N steps, temperature T0 to T1. Prints the best plan.
// Node s has operands a, b (negative: a leaf) and multiplies the scale by its difference h_s. O[s] is the set of differences
// in the scale of its operands. Nodes with one label leave at one scale; ext adds a difference to a node's scale (a lift).
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;
static u64 rs;
static inline u64 rn() {
  rs ^= rs << 13;
  rs ^= rs >> 7;
  rs ^= rs << 17;
  return rs;
}
static inline double ru() { return (rn() >> 11) * (1.0 / 9007199254740992.0); }
static double SW = 0.8;
static int NS, NL;
static int W[64]; // leaf weights
struct Plan {
  signed char a[48], b[48], lab[48];
  u64 ext[48];
  int root;
};
struct Info {
  double cost;
  int mon, groups, carr, lfree;
  vector<pair<u64, u64>> g;
  vector<u64> T, prog;
  u64 O[48], out[48];
};
static int cnt[128][128];
static int ep[128][128];
static int epoch = 0;
// multiplications for the products of differences in T, by greedy sharing of pairs
static double monom(vector<u64> &T, vector<u64> *prog = nullptr) {
  sort(T.begin(), T.end());
  T.erase(unique(T.begin(), T.end()), T.end());
  static vector<vector<unsigned char>> P;
  P.resize(T.size());
  static u64 part[160];
  int np = 48;
  for (int i = 0; i < 48; i++) part[i] = (u64)1 << i;
  for (size_t i = 0; i < T.size(); i++) {
    P[i].clear();
    for (u64 m = T[i]; m; m &= m - 1) P[i].push_back(__builtin_ctzll(m));
  }
  int c = 0;
  for (;;) {
    epoch++;
    int best = 0, bi = -1, bj = -1;
    for (auto &p : P)
      if (p.size() > 1)
        for (size_t x = 0; x < p.size(); x++)
          for (size_t y = x + 1; y < p.size(); y++) {
            int i = p[x], j = p[y];
            if (i > j) swap(i, j);
            if (ep[i][j] != epoch) {
              ep[i][j] = epoch;
              cnt[i][j] = rn() & 3;
            }
            cnt[i][j] += 4;
            if (cnt[i][j] > best) {
              best = cnt[i][j];
              bi = i;
              bj = j;
            }
          }
    if (bi < 0) break;
    if (np >= 127) return 1e9;
    part[np] = part[bi] | part[bj];
    c++;
    if (prog) prog->push_back(part[np]);
    int id = np++;
    for (auto &p : P)
      if (p.size() > 1) {
        int x = -1, y = -1;
        for (size_t k = 0; k < p.size(); k++) {
          if (p[k] == bi) x = k;
          if (p[k] == bj) y = k;
        }
        if (x >= 0 && y >= 0) {
          if (x > y) swap(x, y);
          p.erase(p.begin() + y);
          p[x] = id;
        }
      }
  }
  return c;
}
static bool topo(const Plan &p, int *ord) {
  int st[48] = {0}, n = 0;
  bool ok = true;
  auto f = [&](auto &&g, int s) -> void {
    if (s < 0 || st[s] == 2) return;
    if (st[s] == 1) {
      ok = false;
      return;
    }
    st[s] = 1;
    g(g, p.a[s]);
    g(g, p.b[s]);
    st[s] = 2;
    ord[n++] = s;
  };
  f(f, p.root);
  return ok && n == NS;
}
static double eval(const Plan &p, Info *inf = nullptr, int tries = 1, bool chkval = true) {
  int ord[48];
  if (!topo(p, ord)) return 1e9;
  if (chkval) {
    static int w[48][64];
    for (int i = 0; i < NS; i++) {
      int s = ord[i];
      for (int l = 0; l < NL; l++) {
        int va = p.a[s] < 0 ? (l == -1 - p.a[s]) : w[(int)p.a[s]][l], vb = p.b[s] < 0 ? (l == -1 - p.b[s]) : w[(int)p.b[s]][l];
        w[s][l] = va + vb;
      }
    }
    for (int l = 0; l < NL; l++)
      if (w[p.root][l] != W[l]) return 1e9;
  }
  u64 O[48], out[48];
  int par[48][2];
  int np_[48] = {0};
  for (int s = 0; s < NS; s++) {
    if (p.a[s] == p.b[s]) return 1e9;
    for (int c : {(int)p.a[s], (int)p.b[s]})
      if (c >= 0) {
        if (np_[c] >= 2) return 1e9;
        par[c][np_[c]++] = s;
      }
  }
  for (int s = 0; s < NS; s++) O[s] = p.ext[s];
  {
    int memb[48][48], nm[48] = {0};
    for (int s = 0; s < NS; s++) memb[(int)p.lab[s]][nm[(int)p.lab[s]]++] = s;
    bool ch = true;
    int it = 0;
    while (ch) {
      if (++it > 60) return 1e9;
      ch = false;
      for (int i = 0; i < NS; i++) {
        int s = ord[i];
        u64 o = O[s];
        for (int c : {(int)p.a[s], (int)p.b[s]})
          if (c >= 0) o |= O[c] | (u64)1 << c;
        if (o != O[s]) {
          O[s] = o;
          ch = true;
        }
        if (o >> s & 1) return 1e9;
      }
      for (int l = 0; l < NS; l++)
        if (nm[l] > 1) {
          u64 u = 0, v = 0;
          for (int k = 0; k < nm[l]; k++) {
            int s = memb[l][k];
            if (s == p.root) return 1e9;
            u |= O[s];
            v |= (u64)1 << s;
            for (int j = 0; j < np_[s]; j++) v |= O[par[s][j]];
          }
          for (int k = 0; k < nm[l]; k++) {
            int s = memb[l][k];
            if (O[s] != u) {
              O[s] = u;
              ch = true;
            }
            for (int j = 0; j < np_[s]; j++)
              if (O[par[s][j]] != (O[par[s][j]] | v)) {
                O[par[s][j]] |= v;
                ch = true;
              }
          }
        }
    }
    for (int s = 0; s < NS; s++) {
      if (O[s] >> s & 1) return 1e9;
      if (p.a[s] < 0 && p.b[s] < 0 && O[s]) return 1e9;
    }
  }
  vector<pair<u64, u64>> G;
  vector<u64> T;
  double cost = 0;
  int carr = 0, lfree = 0;
  for (int s = 0; s < NS; s++) {
    u64 to;
    if (s == p.root)
      to = O[s] | (u64)1 << s;
    else {
      to = O[par[s][0]];
      if (np_[s] == 2) to &= O[par[s][1]];
    }
    u64 F = to & ~O[s];
    if (!(F >> s & 1)) return 1e9;
    out[s] = to;
    G.push_back({O[s], F});
    u64 q = F & ~((u64)1 << s);
    // a sum: W (X1 + X2), the slope squared, two products for 2Y, and the cofactor of the slope
    cost += 3 + SW;
    if (q) {
      cost += 1;
      if (q & (q - 1)) T.push_back(q);
    } else
      lfree++;
    if (F & (F - 1)) T.push_back(F);
    // two multiplications for each point that is rescaled
    if (s != p.root)
      for (int k = 0; k < np_[s]; k++) {
        u64 F2 = O[par[s][k]] & ~to;
        if (F2) {
          G.push_back({to, F2});
          if (F2 & (F2 - 1)) T.push_back(F2);
          cost += 2;
          carr++;
        }
      }
    for (int c : {(int)p.a[s], (int)p.b[s]})
      if (c < 0 && O[s]) {
        G.push_back({0, O[s]});
        if (O[s] & (O[s] - 1)) T.push_back(O[s]);
        cost += 2;
        carr++;
      }
  }
  u64 Z = O[p.root] | (u64)1 << p.root;
  if (Z & (Z - 1)) T.push_back(Z);
  {
    u64 opm[48], dep[48];
    for (int s = 0; s < NS; s++) {
      opm[s] = 0;
      if (p.a[s] >= 0) opm[s] |= (u64)1 << p.a[s];
      if (p.b[s] >= 0) opm[s] |= (u64)1 << p.b[s];
    }
    for (int s = 0; s < NS; s++) {
      u64 d = opm[s];
      for (u64 m = out[s] & ~O[s]; m; m &= m - 1) d |= opm[__builtin_ctzll(m)];
      if ((p.a[s] < 0 || p.b[s] < 0) && O[s])
        for (u64 m = O[s]; m; m &= m - 1) d |= opm[__builtin_ctzll(m)];
      dep[s] = d;
    }
    for (int s = 0; s < NS; s++)
      for (int k = 0; k < np_[s]; k++) {
        u64 F2 = O[par[s][k]] & ~out[s];
        for (u64 m = F2; m; m &= m - 1) dep[par[s][k]] |= opm[__builtin_ctzll(m)];
      }
    u64 done = 0;
    for (int r = 0; r < NS; r++) {
      bool ch = false;
      for (int s = 0; s < NS; s++)
        if (!(done >> s & 1) && !(dep[s] & ~done)) {
          done |= (u64)1 << s;
          ch = true;
        }
      if (!ch) break;
    }
    if (done != (((u64)1 << NS) - 1)) return 1e9;
  }
  // a square and a cube for each change of scale
  sort(G.begin(), G.end());
  G.erase(unique(G.begin(), G.end()), G.end());
  cost += G.size() * (1 + SW);
  double m = 1e9;
  vector<u64> bp;
  for (int t = 0; t < tries; t++) {
    vector<u64> T2 = T, pr;
    double x = monom(T2, inf ? &pr : nullptr);
    if (x < m) {
      m = x;
      bp = pr;
    }
  }
  cost += m;
  if (inf) {
    inf->cost = cost;
    inf->mon = m;
    inf->groups = G.size();
    inf->carr = carr;
    inf->lfree = lfree;
    inf->g = G;
    inf->T = T;
    inf->prog = bp;
    memcpy(inf->O, O, sizeof O);
    memcpy(inf->out, out, sizeof out);
  }
  return cost;
}
static string show(const Plan &p, int s) {
  if (s < 0) {
    char b[16];
    sprintf(b, "%c%d", W[-1 - s] == 1 ? 'x' : W[-1 - s] == 2 ? 'y' : 'z', -1 - s);
    return b;
  }
  char b[16];
  sprintf(b, "%d", s);
  return string("(") + show(p, p.a[s]) + "+" + show(p, p.b[s]) + ")" + b;
}
int main(int c, char **v) {
  SW = atof(v[2]);
  int runs = atoi(v[3]);
  rs = 88172645463325252ull ^ (u64)atoll(v[4]) * 0x9E3779B97F4A7C15ull;
  for (int i = 0; i < 20; i++) rn();
  int N = atoi(v[5]);
  double T0 = atof(v[6]), T1 = atof(v[7]);
  Plan seed;
  memset(&seed, 0, sizeof seed);
  FILE *f = fopen(v[1], "r");
  if (fscanf(f, "%d %d", &NL, &NS) != 2) return 2;
  for (int i = 0; i < NL; i++)
    if (fscanf(f, "%d", &W[i]) != 1) return 2;
  for (int i = 0; i < NS; i++) {
    int a, b;
    if (fscanf(f, "%d %d", &a, &b) != 2) return 2;
    seed.a[i] = a;
    seed.b[i] = b;
    seed.lab[i] = i;
  }
  seed.root = NS - 1;
  fclose(f);
  Info I;
  double e0 = eval(seed, &I, 300);
  double gbest = e0;
  Plan gb = seed;
  for (int run = 0; run < runs; run++) {
    Plan p = (gbest < 1e8 && rn() % 3 == 0) ? gb : seed;
    double cur = eval(p), best = cur;
    Plan bp = p;
    double T0r = T0 * (0.4 + ru());
    for (int it = 0; it < N; it++) {
      double T = T0r * pow(T1 / T0r, (double)it / N);
      Plan q = p;
      int r = rn() % 12;
      bool str = false;
      if (r < 4) {
        int s = rn() % NS, t = rn() % NS;
        signed char &x = (rn() & 1) ? q.a[s] : q.b[s];
        signed char &y = (rn() & 1) ? q.a[t] : q.b[t];
        if (&x == &y) continue;
        swap(x, y);
        str = true;
      } else if (r < 8) {
        int s = rn() % NS, t = rn() % NS;
        q.lab[s] = q.lab[t];
      } else if (r < 10) {
        int s = rn() % NS;
        int l;
        bool used;
        do {
          l = rn() % NS;
          used = false;
          for (int k = 0; k < NS; k++)
            if (q.lab[k] == l) used = true;
        } while (used && rn() % 40);
        q.lab[s] = l;
      } else if (r < 11) {
        int s = rn() % NS;
        if (q.ext[s]) {
          q.ext[s] = 0;
        } else
          q.ext[s] = (u64)1 << (rn() % NS);
      } else {
        int s = rn() % NS, t = rn() % NS;
        int ls = q.lab[s], lt = q.lab[t];
        for (int k = 0; k < NS; k++)
          if (q.lab[k] == ls) q.lab[k] = lt;
      }
      double e = eval(q, nullptr, 1, str);
      if (e <= cur || ru() < exp((cur - e) / T)) {
        p = q;
        cur = e;
        if (cur < best - 1e-9) {
          best = cur;
          bp = p;
        }
      }
    }
    best = eval(bp, nullptr, 60);
    if (best < gbest - 1e-9) {
      gbest = best;
      gb = bp;
    }
  }
  eval(gb, &I, 400);
  printf("best %.1f %s\n", min(gbest, I.cost), show(gb, gb.root).c_str());
  printf("scales in/out:");
  for (int s = 0; s < NS; s++) printf(" %d:%lx/%lx", s, I.O[s], I.out[s]);
  printf("\n");
}
