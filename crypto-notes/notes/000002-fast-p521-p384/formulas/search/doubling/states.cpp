// states: all triples of 35 functions of P, 2P, 3P, 4P and a that double by polynomials, for 67 choices of the scale.
//   usage: states part nparts 2 > states.txt
// A function f of weight w is held as f * Z^w; doubling replaces Z by Z h, h = 2y(P) * prod_n (y(nP)/y(P))^(a_n), n
// = 2..6. A triple is listed if each f_i(2P) h^(w_i) is a (unique) weighted-homogeneous polynomial of weight 4 w_i in
// the triple. Tested by linear algebra at random points of random curves over F_(2^31-1).  Output terms: c*i.j.k.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <cstdint>
#include <random>
#include <functional>
#include <algorithm>
using namespace std;
typedef uint64_t u;
typedef long long ll;
const u P = 2147483647ULL;
u pw(u a, u e) {
  u r = 1;
  a %= P;
  while (e) {
    if (e & 1) r = r * a % P;
    a = a * a % P;
    e >>= 1;
  }
  return r;
}
u inv(u a) { return pw(a, P - 2); }
u sub(u a, u b) { return (a + P - b) % P; }
struct Pt {
  u x, y;
};
struct Cv {
  u a, b;
};
Pt add(const Cv &c, Pt A, Pt B, u *sl = 0) {
  u l;
  if (A.x == B.x && A.y == B.y)
    l = (3 * A.x % P * A.x % P + c.a) % P * inv(2 * A.y % P) % P;
  else
    l = sub(B.y, A.y) * inv(sub(B.x, A.x)) % P;
  if (sl) *sl = l;
  u x = sub(sub(l * l % P, A.x), B.x);
  u y = sub(l * sub(A.x, x) % P, A.y);
  return {x, y};
}
struct Samp {
  vector<u> f;
  vector<u> yn;
  u y2;
}; // functions at P, y(nP)/..
struct Fn {
  string n;
  int w;
};
vector<Fn> names;
vector<u> funcs(const Cv &c, Pt P0, bool reg) {
  vector<u> r;
  auto A = [&](const char *n, int w, u v) {
    if (reg) names.push_back({n, w});
    r.push_back(v % P);
  };
  u l0, l1, l2, c12, s13, s24, l3;
  Pt P1 = add(c, P0, P0, &l0), P2 = add(c, P1, P1, &l1), P3 = add(c, P2, P2, &l2), T = add(c, P0, P1, &c12);
  Pt q = add(c, P0, T, &s13);
  (void)q;
  add(c, P1, P2, &s24);
  add(c, T, T, &l3);
  u d = sub(P0.x, P1.x), d1 = sub(P1.x, P2.x);
  u sg = (l0 + l1) % P;
  u t = 2 * P1.y % P * inv(d) % P;
  u e = d1 * inv(sg) % P;
  u w = (e + t) % P;
  u F = 2 * P2.y % P * inv(sg) % P;
  A("l0", 1, l0);
  A("l1", 1, l1);
  A("c12", 1, c12);
  A("s13", 1, s13);
  A("sg", 1, sg);
  A("t", 1, t);
  A("e", 1, e);
  A("w", 1, w);
  A("sgw", 1, sg + w);
  A("l0-c12", 1, sub(l0, c12));
  A("x0", 2, P0.x);
  A("x1", 2, P1.x);
  A("d01", 2, d);
  A("d12", 2, d1);
  A("x3", 2, T.x);
  A("F", 2, F);
  A("d02", 2, sub(P0.x, P2.x));
  A("x2", 2, P2.x);
  A("2y0", 3, 2 * P0.y);
  A("2y1", 3, 2 * P1.y);
  A("2y2", 3, 2 * P2.y);
  A("2y3P", 3, 2 * T.y);
  A("L0", 4, 2 * P0.y % P * l0);
  A("L1", 4, 2 * P1.y % P * l1);
  A("a", 4, c.a);
  A("d01^2", 4, d * d);
  A("2y1*l0", 4, 2 * P1.y % P * l0);
  A("2y0*l1", 4, 2 * P0.y % P * l1);
  A("2y0*sg", 4, 2 * P0.y % P * sg);
  A("g0", 6, 4 * P0.y % P * P0.y);
  A("g1", 6, 4 * P1.y % P * P1.y);
  A("y0y1", 6, 4 * P0.y % P * P1.y);
  u ps3 = d * (4 * P0.y % P * P0.y % P) % P;
  A("psi3", 8, ps3);
  A("l0^2", 2, l0 * l0);
  A("l1^2", 2, l1 * l1);
  return r;
}
int rankTest(vector<vector<u>> &M, int nc,
             vector<u> *sol) { // rows: samples, last col target. returns 1 if target in column span (consistent)
  int R = M.size();
  int rk = 0;
  vector<int> piv;
  for (int c = 0; c < nc; c++) {
    int p = rk;
    while (p < R && !M[p][c]) p++;
    if (p == R) continue;
    swap(M[p], M[rk]);
    u s = inv(M[rk][c]);
    for (int k = c; k <= nc; k++) M[rk][k] = M[rk][k] * s % P;
    for (int i = 0; i < R; i++)
      if (i != rk && M[i][c]) {
        u q = P - M[i][c];
        for (int k = c; k <= nc; k++) M[i][k] = (M[i][k] + q * M[rk][k]) % P;
      }
    piv.push_back(c);
    rk++;
  }
  for (int i = rk; i < R; i++)
    if (M[i][nc]) return 0;
  if (sol) {
    sol->assign(nc, 0);
    for (int i = 0; i < rk; i++) (*sol)[piv[i]] = M[i][nc];
  }
  return rk == nc ? 1 : 2;
}
string rat(u v) { // small rational with denominator 2^i 3^j
  for (int d = 1; d <= 65536; d++) {
    int e = d;
    while (e % 2 == 0) e /= 2;
    while (e % 3 == 0) e /= 3;
    if (e != 1) continue;
    u n = v * d % P;
    if (n <= 65536) {
      char b[40];
      if (d == 1)
        sprintf(b, "%llu", (ll unsigned)n);
      else
        sprintf(b, "%llu/%d", (ll unsigned)n, d);
      return b;
    }
    if (P - n <= 65536) {
      char b[40];
      if (d == 1)
        sprintf(b, "-%llu", (ll unsigned)(P - n));
      else
        sprintf(b, "-%llu/%d", (ll unsigned)(P - n), d);
      return b;
    }
  }
  return "?";
}
int main(int ac, char **av) {
  int part = atoi(av[1]), np = atoi(av[2]);
  int amax = atoi(av[3]);
  int MAXM = 400;
  mt19937_64 rng(7);
  const int NS = MAXM + 12;
  vector<vector<u>> F0(NS), F1(NS);
  vector<vector<u>> Y(NS, vector<u>(9));
  for (int s = 0; s < NS; s++) {
    Cv c;
    Pt p;
    p.x = rng() % P;
    p.y = rng() % P;
    c.a = rng() % P;
    c.b = sub(sub(p.y * p.y % P, p.x * p.x % P * p.x % P), c.a * p.x % P);
    F0[s] = funcs(c, p, s == 0);
    Pt p1 = add(c, p, p);
    bool rg = false;
    F1[s] = funcs(c, p1, rg);
    Pt q = p;
    Y[s][1] = 2 * p.y % P;
    Pt cur = add(c, p, p);
    Y[s][2] = 2 * cur.y % P;
    for (int n = 3; n <= 8; n++) {
      cur = add(c, cur, p);
      Y[s][n] = 2 * cur.y % P;
    }
    (void)q;
  }
  int n = names.size();
  fprintf(stderr, "%d functions\n", n);
  // scale exponents a2,a3,a4,a5,a6
  vector<vector<int>> G;
  for (int a2 = 0; a2 <= amax; a2++)
    for (int a3 = 0; a3 <= amax; a3++)
      for (int a4 = 0; a4 <= amax; a4++)
        for (int a5 = 0; a5 <= 1; a5++)
          for (int a6 = 0; a6 <= 1; a6++) {
            if (a2 + a3 + a4 + a5 + a6 > 4) continue;
            G.push_back({a2, a3, a4, a5, a6});
          }
  long cnt = 0;
  for (size_t gi = 0; gi < G.size(); gi++) {
    if ((int)(gi % np) != part) continue;
    auto &g = G[gi];
    vector<u> h(NS);
    for (int s = 0; s < NS; s++) {
      u iy = inv(Y[s][1]);
      u v = Y[s][1];
      for (int k = 0; k < 5; k++)
        for (int z = 0; z < g[k]; z++) v = v * (Y[s][k + 2] * iy % P) % P;
      h[s] = v;
    }
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++)
        for (int k = j + 1; k < n; k++) {
          int id[3] = {i, j, k};
          int w[3] = {names[i].w, names[j].w, names[k].w};
          bool ok = true;
          vector<u> sols[3];
          vector<vector<int>> mons[3];
          int ord[3] = {0, 1, 2};
          sort(ord, ord + 3, [&](int a, int b) { return w[a] < w[b]; });
          for (int oo = 0; oo < 3 && ok; oo++) {
            int o = ord[oo];
            int W = 4 * w[o];
            vector<vector<int>> mo;
            for (int a = 0; a * w[0] <= W; a++)
              for (int b = 0; a * w[0] + b * w[1] <= W; b++) {
                int r = W - a * w[0] - b * w[1];
                if (r % w[2] == 0) mo.push_back({a, b, r / w[2]});
              }
            int nc = mo.size();
            if (nc > MAXM) {
              ok = false;
              break;
            }
            vector<vector<u>> M(nc + 6, vector<u>(nc + 1));
            for (int s = 0; s < nc + 6; s++) {
              u pwv[3][40];
              for (int q = 0; q < 3; q++) {
                pwv[q][0] = 1;
                for (int z = 1; z < 40; z++) pwv[q][z] = pwv[q][z - 1] * F0[s][id[q]] % P;
              }
              for (int c = 0; c < nc; c++) M[s][c] = pwv[0][mo[c][0]] * pwv[1][mo[c][1]] % P * pwv[2][mo[c][2]] % P;
              M[s][nc] = F1[s][id[o]] * pw(h[s], w[o]) % P;
            }
            int r = rankTest(M, nc, &sols[o]);
            if (r != 1) {
              ok = false;
              break;
            }
            mons[o] = mo;
          }
          if (ok) {
            cnt++;
            printf("STATE h=(%d%d%d%d%d) {%s,%s,%s} w=%d,%d,%d :", g[0], g[1], g[2], g[3], g[4], names[i].n.c_str(),
                   names[j].n.c_str(), names[k].n.c_str(), w[0], w[1], w[2]);
            for (int o = 0; o < 3; o++) {
              printf(" | s%d'=", o);
              for (size_t c = 0; c < mons[o].size(); c++)
                if (sols[o][c])
                  printf(" %s*%d.%d.%d", rat(sols[o][c]).c_str(), mons[o][c][0], mons[o][c][1], mons[o][c][2]);
            }
            puts("");
            fflush(stdout);
          }
        }
    fprintf(stderr, "scale %zu done, states %ld\n", gi, cnt);
  }
}
