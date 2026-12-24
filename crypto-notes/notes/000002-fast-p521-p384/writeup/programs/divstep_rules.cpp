// Worst-case step counts of division-step rules by convex hulls in floating point (exploration, not a certificate).
// A state is (counter c, sign state q). For every state we keep the convex hull of all reachable (f, g), scaled so
// that the start is f = 1, 0 <= g <= 1; the hull is closed under (f,g) -> (-f,-g), which commutes with every rule.
// A state is dropped when all of its |g| or all of its |f| are below 2^-bits. The count is the step at which none is left.
//   rules named  BITS                  half-delta, delta = 1, always subtract, alternating, --+, period three (also with a flip), double shift, radix 4
//   rules public BITS SIGNS INCS [T]   one periodic rule, e.g. public 64 --+ 011; T: signs of the new f of a swap, as in flip
//   rules start  BITS LO HI          half-delta and period three from LO <= g <= HI
//   rules period BITS P AMAX           all signs and increments 0..AMAX of period P; prints the best counts
//   rules signs  BITS P                all signs of period P with every increment 1; prints the best count
//   rules flip   BITS P AMIN AMAX CAP  as period, and a swap may set f to -g (public sign t); one rotation of each rule, counts <= CAP
//   rules frac   BITS Q                counter in units 1/Q: all starts, thresholds, swap offsets, 64 sign patterns
//   rules auto   BITS [FROM TO]        all two-state sign automata over the classes c<=-2,-1,0,1,>=2 (2^21 rules), sifted at 1, 2, 4, 8 times BITS
//   rules one    BITS W                the automaton number W
// build: g++ -O2 -o rules divstep_rules.cpp
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef double R; struct P { R x, y; };
struct T { int c, q; R a, b, cc, d; };               // new state; (f,g) -> (a f + b g, cc f + d g)
typedef function<int(int c, int q, int j, T *o)> Rule;  // writes the transitions, returns their number
static const R EPS = 1e-11;  // nearly collinear vertices are dropped: the count may err low, by far less than a step
static void hull(vector<P> &v) {                     // v stands for v and -v; keeps one of each pair
  R my = 0;
  for (auto &p : v) { if (p.x < 0 || (p.x == 0 && p.y < 0)) p = {-p.x, -p.y}; my = max(my, fabs(p.y)); }
  sort(v.begin(), v.end(), [](const P &a, const P &b) { return a.x < b.x || (a.x == b.x && a.y < b.y); });
  static vector<P> h; h.clear(); R e = v.back().x * my * EPS; int m = v.size();
  auto add = [&](P q) {
    while (h.size() >= 2) { P o = h[h.size() - 2], a = h.back();
      if ((a.x - o.x) * (q.y - o.y) - (a.y - o.y) * (q.x - o.x) <= e) h.pop_back(); else break; }
    h.push_back(q); };
  for (int i = m - 1; i >= 0; i--) add({-v[i].x, -v[i].y});
  for (int i = 0; i < m; i++) add(v[i]);
  v.assign(h.begin() + 1, h.end());
}
static R LO = 0, HI = 1;
static int steps(const Rule &r, int bits, int c0, int q0, int cap) {
  const int W = 4096; static vector<P> A[2 * W], B[2 * W]; static vector<int> la, lb;
  vector<P> *S = A, *N = B; for (int k : la) A[k].clear(), B[k].clear(); for (int k : lb) A[k].clear(), B[k].clear();
  la.clear(); lb.clear(); auto id = [&](int c, int q) { return 2 * (c + W / 2) + q; };
  S[id(c0, q0)] = {{1, LO}, {1, HI}}; la.push_back(id(c0, q0)); R lim = ldexp(1, -bits); T o[8];
  for (int j = 0; j < cap; j++) {
    lb.clear();
    for (int k : la) { int n = r(k / 2 - W / 2, k & 1, j, o);
      for (int i = 0; i < n; i++) { int t = id(o[i].c, o[i].q); if (N[t].empty()) lb.push_back(t);
        for (auto &p : S[k]) N[t].push_back({o[i].a * p.x + o[i].b * p.y, o[i].cc * p.x + o[i].d * p.y}); }
      S[k].clear(); }
    la.clear();
    for (int k : lb) { R mx = 0, my = 0; for (auto &p : N[k]) mx = max(mx, fabs(p.x)), my = max(my, fabs(p.y));
      if (mx < lim || my < lim) { N[k].clear(); continue; }
      hull(N[k]); la.push_back(k); }
    swap(S, N);
    if (la.empty()) return j + 1;
  }
  return cap + 1;
}
// g even: (c+a, f, g/2); g odd, c<0: (c+a, f, (g+sn f)/2); g odd, c>=0: (off-c, g, (g+ss f)/2)
static int plain(int c, T *o, int a, int sn, int ss, int off, int th = 0) {
  o[0] = {c + a, 0, 1, 0, 0, .5};
  o[1] = c >= th ? T{off - c, 0, 0, 1, .5 * ss, .5} : T{c + a, 0, 1, 0, .5 * sn, .5}; return 2; }
static Rule pub(string s, string a) { return [=](int c, int, int j, T *o) { int k = j % s.size(), g = s[k] == '-' ? -1 : 1; return plain(c, o, a[k] - '0', g, g, 0); }; }
int main(int n, char **v) {
  string m = v[1]; int b = atoi(v[2]);
  Rule half = [](int c, int, int, T *o) { return plain(c, o, 1, 1, -1, 0); };
  if (m == "named") {
    auto show = [&](const char *t, Rule r, int c0 = 0) { int k = steps(r, b, c0, 0, 6 * b); printf("%-44s %5d steps  %.3f a bit\n", t, k, 1. * k / b); fflush(stdout); };
    show("half-delta", half);
    show("delta = 1 (original)", [](int c, int, int, T *o) { return plain(c, o, 1, 1, -1, -1); });
    show("always subtract", pub("-", "1")); show("alternating -+", pub("-+", "11")); show("--+ with all increments", pub("--+", "111"));
    show("period three: --+, 011", pub("--+", "011"));
    show("double shift (c>=0, g even: halve first)", [](int c, int, int, T *o) {
      if (c < 0) return plain(c, o, 1, 1, -1, 0);
      o[0] = {-c, 0, 0, 1, -.5, .5};                 // g odd: swap
      o[1] = {-(c + 1), 0, 0, .5, -.5, .25};         // g = 2 mod 4: halve, then swap
      o[2] = {c + 2, 0, 1, 0, 0, .25}; return 3; });
    show("-++, 011; f = -f at j = 1 if g odd, c < 1", [](int c, int, int j, T *o) {
      plain(c, o, j % 3 > 0, j % 3 ? 1 : -1, j % 3 ? 1 : -1, 0);
      if (j % 3 == 1 && c < 1) o[1].a = -o[1].a, o[1].cc = -o[1].cc;
      return 2; });
    show("radix 4, sign forced by g + s f = 0 mod 4", [](int c, int, int, T *o) {
      o[0] = {c + 2, 0, 1, 0, 0, .25};                                                      // g = 0 mod 4
      o[1] = c >= 0 ? T{-c, 0, 0, .5, -.5, .25} : T{c + 2, 0, 1, 0, .5, .25};               // g = 2 mod 4: halve, then a half-delta step
      for (int s = 0; s < 2; s++) o[2 + s] = c >= 0 ? T{1 - c, 0, 0, 1, s ? .25 : -.25, .25} : T{c + 2, 0, 1, 0, s ? .25 : -.25, .25};
      return 4; });
  } else if (m == "start") {
    LO = atof(v[3]); HI = atof(v[4]);
    printf("half-delta %d, period three %d\n", steps(half, b, 0, 0, 6 * b), steps(pub("--+", "011"), b, 0, 0, 6 * b));
  } else if (m == "public") {
    Rule r = pub(v[3], v[4]); string t = n > 5 ? v[5] : "+";
    printf("%d\n", steps([&](int c, int q, int j, T *o) { r(c, q, j, o); if (c >= 0 && t[j % t.size()] == '-') o[1].b = -1; return 2; }, b, 0, 0, 8 * b));
  } else if (m == "period") {
    int p = atoi(v[3]), A = atoi(v[4]) + 1, ref = steps(pub("--+", "011"), b, 0, 0, 6 * b); long na = pow(A, p) + .5, cnt = 0, near = 0; multimap<int, string> best;
    int ref4 = steps(pub("--+", "011"), 4 * b, 0, 0, 24 * b), best4 = ref4 + 9;
    for (long s = 0; s < (1L << p); s++) for (long a = 0; a < na; a++) { string S, I; long t = a;
      for (int i = 0; i < p; i++) S += (s >> i & 1) ? '+' : '-', I += char('0' + t % A), t /= A;
      int k = steps(pub(S, I), b, 0, 0, ref + 4); cnt++; if (k <= ref + 1) best.insert({k, S + " " + I});
      if (k <= ref + 4) near++, best4 = min(best4, steps(pub(S, I), 4 * b, 0, 0, ref4 + 8)); }
    printf("period %d, increments 0..%d, %d bits: %ld rules; reference (--+ 011) %d; %zu within one step of it\n", p, A - 1, b, cnt, ref, best.size());
    printf("  %ld within four steps; at %d bits their best is %s%d, the reference %d\n", near, 4 * b, best4 > ref4 + 8 ? "above " : "", min(best4, ref4 + 8), ref4);
    int i = 0; for (auto &e : best) if (i++ < 12) printf("  %d  %s   (at %d bits: %d)\n", e.first, e.second.c_str(), 2 * b, steps(pub(e.second.substr(0, p), e.second.substr(p + 1)), 2 * b, 0, 0, 12 * b));
  } else if (m == "signs") {
    int p = atoi(v[3]), best = 4 * b; string bs;
    for (long s = 0; s < (1L << p); s++) { string S; for (int i = 0; i < p; i++) S += (s >> i & 1) ? '+' : '-';
      int k = steps(pub(S, string(p, '1')), b, 0, 0, best); if (k < best) best = k, bs = S; }
    int k3 = steps(pub(bs, string(p, '1')), 3 * b, 0, 0, 12 * b);
    printf("period %d, increments 1: best %d at %d bits, %s; %d at %d bits, slope %.3f\n", p, best, b, bs.c_str(), k3, 3 * b, (k3 - best) / (2. * b));
  } else if (m == "flip") {
    int p = atoi(v[3]), a0 = atoi(v[4]), K = 4 * (atoi(v[5]) - a0 + 1), cap = atoi(v[6]); long tot = pow(K, p) + .5, cnt = 0; multimap<int, vector<int>> best;
    auto mk = [=](vector<int> d) { return Rule([=](int c, int, int j, T *o) { int z = d[j % p], s = z & 1 ? 1 : -1; plain(c, o, a0 + z / 4, s, s, 0); if (c >= 0 && (z & 2)) o[1].b = -1; return 2; }); };
    for (long w = 0; w < tot; w++) { vector<int> d(p); long x = w; for (auto &z : d) z = x % K, x /= K;
      bool least = true; for (int k = 1; k < p && least; k++) { vector<int> e(d); rotate(e.begin(), e.begin() + k, e.end()); least = !(e < d); }
      if (!least) continue;
      cnt++; int k = steps(mk(d), b, 0, 0, cap); if (k <= cap) best.insert({k, d}); }
    printf("period %d with signs of f, %d bits: %ld rules, %zu at most %d\n", p, b, cnt, best.size(), cap); int i = 0;
    for (auto &e : best) if (i++ < 8) { string s, t, a; for (int z : e.second) s += z & 1 ? '+' : '-', t += z & 2 ? '-' : '+', a += char('0' + a0 + z / 4);
      int k3 = steps(mk(e.second), 3 * b, 0, 0, 12 * b); printf("  %d  s %s t %s a %s   %d at %d bits, slope %.3f\n", e.first, s.c_str(), t.c_str(), a.c_str(), k3, 3 * b, (k3 - e.first) / (2. * b)); }
  } else if (m == "frac") {
    int Q = atoi(v[3]), ref = steps(half, b, 0, 0, 6 * b), ref4 = steps(half, 4 * b, 0, 0, 24 * b), best4 = 24 * b; map<int, long> hist; long cnt = 0;
    for (int off = -2 * Q; off <= 2 * Q; off++) for (int c0 = -Q; c0 <= Q; c0++) for (int sg = 0; sg < 64; sg++) {   // threshold 0 without loss
      Rule r = [=](int c, int, int, T *o) { int k = c >= 0 ? min(c / Q, 2) : min((-1 - c) / Q, 2);
        return plain(c, o, Q, (sg >> k & 1) ? -1 : 1, (sg >> (3 + k) & 1) ? 1 : -1, off); };
      int k = steps(r, b, c0, 0, ref + 4); hist[k]++; cnt++; if (k < ref) printf("  below: off %d/%d start %d signs %d: %d\n", off, Q, c0, sg, k);
      if (k <= ref + 4) best4 = min(best4, steps(r, 4 * b, c0, 0, ref4 + 2)); }
    printf("units 1/%d, %d bits: %ld rules, half-delta %d;", Q, b, cnt, ref); for (auto &e : hist) printf(" %s%d:%ld", e.first > ref + 4 ? ">" : "", min(e.first, ref + 4), e.second); puts("");
    printf("  rules within four steps, at %d bits: best %d, half-delta %d\n", 4 * b, best4, ref4);
  } else if (m == "auto" || m == "one") {   // bit 2k+q: next sign state after an even step in class k; bit 10+2k+q: after an odd step; bit 20: first state
    auto cls = [](int c) { return c <= -2 ? 0 : c >= 2 ? 4 : c + 2; };
    auto mk = [=](long w) { return Rule([=](int c, int q, int, T *o) { int k = 2 * cls(c) + q; R s = q ? -.5 : .5;
      o[0] = {c + 1, int(w >> k & 1), 1, 0, 0, .5}; int q2 = w >> (10 + k) & 1;
      o[1] = c >= 0 ? T{-c, q2, 0, 1, s, .5} : T{c + 1, q2, 1, 0, s, .5}; return 2; }); };
    if (m == "one") { long w = atol(v[3]); printf("%d\n", steps(mk(w), b, 0, w >> 20, 6 * b)); return 0; }
    long lo = n > 3 ? atol(v[3]) : 0, hi = n > 4 ? atol(v[4]) : 1L << 21, left[4] = {}, cnt = 0; int ref[4], slack[4] = {4, 3, 1, -1}; multimap<int, string> best;
    for (int i = 0; i < 4; i++) ref[i] = steps(half, b << i, 0, 0, 6 * b << i);
    for (long w = lo; w < hi; w++) { Rule r = mk(w); long seen = 0; bool at[2][9][2] = {}; at[0][4][w >> 20] = 1; T o[2];
      for (int j = 0; j < 24; j++) for (int c = -4; c <= 4; c++) for (int q = 0; q < 2; q++) if (at[0][c + 4][q]) {   // the pairs (class, state) that occur
        seen |= 1L << (2 * cls(c) + q); r(c, q, 0, o); for (auto &t : o) at[0][min(t.c, 4) + 4][t.q] = 1; }
      if (w & ~(seen | seen << 10 | 1L << 20)) continue;                  // equal to a rule with these bits cleared
      cnt++; int i = 0, k = 0;
      while (i < 4 && (k = steps(r, b << i, 0, w >> 20, ref[i] + slack[i])) <= ref[i] + slack[i]) left[i++]++;
      if (i == 4) { string t = to_string(w) + "  "; for (int h = 0; h < 20; h++) t += (seen >> (h % 10) & 1) ? char('0' + (w >> h & 1)) : '.'; best.insert({k, t + (w >> 20 ? " start -" : " start +")}); } }
    printf("automata %ld..%ld: %ld distinct", lo, hi, cnt);
    for (int i = 0; i < 4; i++) printf("; %ld within %d of half-delta's %d at %d bits", left[i], slack[i], ref[i], b << i); puts("");
    for (auto &e : best) printf("  %d  %s\n", e.first, e.second.c_str());
  }
}
