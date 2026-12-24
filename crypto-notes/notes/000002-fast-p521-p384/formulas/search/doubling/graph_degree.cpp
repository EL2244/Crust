// graph_degree: degree of the graph of each map in states.txt, as the number of solutions (with multiplicity) of three random
// affine-linear equations in the inputs and outputs.  Buchberger's algorithm modulo p, degree-reverse-lexicographic order.
//   usage: graph_degree [p seed] < states.txt        (default p = 32003, seed = 1)
// Lines with a coefficient that states.cpp could not print ('?') are skipped and counted.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
typedef long long ll; typedef array<int, 3> M; typedef vector<pair<int, ll>> Poly;   // (monomial index, coefficient), leading term first
const int DM = 90; ll p = 32003; static int ix[DM + 1][DM + 1][DM + 1]; vector<M> mon; vector<ll> buf;
ll pw(ll a, ll e) { ll r = 1; for (a %= p; e; e >>= 1, a = a * a % p) if (e & 1) r = r * a % p; return r; }
int id(int a, int b, int c) { if (a + b + c > DM) { puts("degree limit"); exit(1); } return ix[a][b][c]; }
bool dv(const M &a, const M &b) { return a[0] <= b[0] && a[1] <= b[1] && a[2] <= b[2]; }
void addmul(const Poly &f, const M &m, ll c) { for (auto &t : f) { auto &u = mon[t.first]; ll &x = buf[id(u[0] + m[0], u[1] + m[1], u[2] + m[2])]; x = (x + c * t.second) % p; } }
Poly reduce(int top, const vector<Poly> &G) {                                        // reduces buf fully, empties it, returns a monic polynomial
  Poly r;
  for (int i = top; i >= 0; i--) if (buf[i]) {
      const Poly *g = 0; for (auto &h : G) if (dv(mon[h[0].first], mon[i]) && (!g || h.size() < g->size())) g = &h;
      if (g) { auto &l = mon[(*g)[0].first]; addmul(*g, {mon[i][0] - l[0], mon[i][1] - l[1], mon[i][2] - l[2]}, p - buf[i]); }
      else { r.push_back({i, buf[i]}); buf[i] = 0; } }
  if (r.size()) { ll s = pw(r[0].second, p - 2); for (auto &t : r) t.second = t.second * s % p; }
  return r; }
int degree(vector<Poly> F) {
  vector<Poly> G; set<array<int, 3>> Q;                                              // pairs by the index of their lcm
  auto lcm = [&](int i, int j) { M a = mon[G[i][0].first], b = mon[G[j][0].first]; return M{max(a[0], b[0]), max(a[1], b[1]), max(a[2], b[2])}; };
  auto put = [&](Poly f) { if (f.empty()) return; G.push_back(f); int n = G.size() - 1;
    for (int i = 0; i < n; i++) { M l = lcm(i, n), a = mon[G[i][0].first], b = mon[f[0].first];
      if (l[0] == a[0] + b[0] && l[1] == a[1] + b[1] && l[2] == a[2] + b[2]) continue; Q.insert({id(l[0], l[1], l[2]), i, n}); } };
  for (auto &f : F) { addmul(f, {0, 0, 0}, 1); put(reduce(f[0].first, G)); }
  while (!Q.empty()) { auto q = *Q.begin(); Q.erase(Q.begin()); int i = q[1], j = q[2]; M l = mon[q[0]]; bool skip = false;
    for (int k = 0; k < (int)G.size() && !skip; k++) if (k != i && k != j && dv(mon[G[k][0].first], l)) {   // chain criterion
        M a = lcm(i, k), b = lcm(j, k);
        skip = !Q.count({id(a[0], a[1], a[2]), min(i, k), max(i, k)}) && !Q.count({id(b[0], b[1], b[2]), min(j, k), max(j, k)}) && a != l && b != l; }
    if (skip) continue;
    M a = mon[G[i][0].first], b = mon[G[j][0].first];
    addmul(G[i], {l[0] - a[0], l[1] - a[1], l[2] - a[2]}, 1); addmul(G[j], {l[0] - b[0], l[1] - b[1], l[2] - b[2]}, p - 1);
    put(reduce(q[0], G)); }
  int n = 0; for (auto &m : mon) { bool in = false; for (auto &g : G) if (dv(mon[g[0].first], m)) { in = true; break; }
    if (!in) { if (m[0] + m[1] + m[2] == DM) return -1; n++; } }
  return n; }
int main(int c, char **v) { if (c > 1) p = atoll(v[1]); mt19937 rng(c > 2 ? atoi(v[2]) : 1);
  for (int d = 0; d <= DM; d++) for (int z = d; z >= 0; z--) for (int y = d - z; y >= 0; y--) { ix[d - z - y][y][z] = mon.size(); mon.push_back({d - z - y, y, z}); }
  buf.assign(mon.size(), 0); string line; map<int, int> hist; int skipped = 0;
  while (getline(cin, line)) { if (line.find('?') != string::npos) { skipped++; continue; }
    vector<map<int, ll>> T; stringstream ss(line.substr(line.find('|'))); string t;
    while (ss >> t) { if (t == "|") { T.push_back({}); ss >> t; continue; } ll n, d = 1; int a, b, e;
      if (sscanf(t.c_str(), "%lld/%lld*%d.%d.%d", &n, &d, &a, &b, &e) != 5) { d = 1; sscanf(t.c_str(), "%lld*%d.%d.%d", &n, &a, &b, &e); }
      T.back()[id(a, b, e)] = ((n % p + p) % p) * pw(d, p - 2) % p; }
    T.push_back({{id(1, 0, 0), 1}}); T.push_back({{id(0, 1, 0), 1}}); T.push_back({{id(0, 0, 1), 1}}); T.push_back({{0, 1}});
    vector<Poly> F; for (int k = 0; k < 3; k++) { map<int, ll> f; for (auto &g : T) { ll r = 1 + rng() % (p - 1); for (auto &u : g) f[u.first] = (f[u.first] + r * u.second) % p; }
      Poly q; for (auto i = f.rbegin(); i != f.rend(); ++i) if (i->second) q.push_back(*i); F.push_back(q); }
    int d = degree(F); hist[d]++; printf("%3d  %s\n", d, line.substr(6, line.find(':') - 7).c_str()); fflush(stdout); }
  printf("degree:count"); for (auto &h : hist) printf(" %d:%d", h.first, h.second); printf("; skipped %d\n", skipped); }
