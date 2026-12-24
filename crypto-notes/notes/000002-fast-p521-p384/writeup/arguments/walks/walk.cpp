// walk: local search for a scheme with fewer products, over the spans of the products.  See ../README.md.
//   usage: walk PROBLEM SEED SECONDS T UX walk 0 PX TR FX WEFF wM wS wR SLACK NFLIP
//   as run for the table of appendix D: walk P 1 3600 30 60 walk 0 0 40 1 0 100 100 0 SLACK 20   (SLACK 0, or 100 = one product too many)
// Functions are held as values at 128 (in the wide solver 320) random points over GF(251).
// Output: "BEST n ..." and the scheme whenever the cost falls; last line on stderr: exps = expansions, cand = spans visited, n = products.
#include <bits/stdc++.h>
#include "simd.h"
#include <functional>
using namespace std;
typedef uint64_t u64;
typedef uint16_t u16;
typedef uint32_t u32;
static const int P = 251, N = 128;
static u16 IV[256];
struct alignas(64) V {
  u16 x[N];
  bool operator==(const V &o) const { return !memcmp(x, o.x, sizeof x); }
};
static inline __m512i md(__m512i v) {
  __m512i q = _mm512_mulhi_epu16(v, _mm512_set1_epi16(261));
  v = _mm512_sub_epi16(v, _mm512_mullo_epi16(q, _mm512_set1_epi16(P)));
  return _mm512_min_epu16(v, _mm512_sub_epi16(v, _mm512_set1_epi16(P)));
}
static inline __m512i L(const u16 *p) { return _mm512_load_si512((const void *)p); }
static inline void ST(u16 *p, __m512i v) { _mm512_store_si512((void *)p, v); }
V operator*(const V &a, const V &b) {
  V r;
  for (int i = 0; i < N; i += 32) ST(r.x + i, md(_mm512_mullo_epi16(L(a.x + i), L(b.x + i))));
  return r;
}
V operator+(const V &a, const V &b) {
  V r;
  for (int i = 0; i < N; i += 32) {
    __m512i s = _mm512_add_epi16(L(a.x + i), L(b.x + i));
    ST(r.x + i, _mm512_min_epu16(s, _mm512_sub_epi16(s, _mm512_set1_epi16(P))));
  }
  return r;
}
V sc(int k, const V &a) {
  V r;
  __m512i c = _mm512_set1_epi16(k);
  for (int i = 0; i < N; i += 32) ST(r.x + i, md(_mm512_mullo_epi16(L(a.x + i), c)));
  return r;
}
static inline void axpy(u16 *v, int c, const u16 *r, int n) {
  __m512i k = _mm512_set1_epi16(c);
  for (int i = 0; i < n; i += 32) ST(v + i, md(_mm512_add_epi16(_mm512_mullo_epi16(L(r + i), k), L(v + i))));
}
static inline int firstnz(const V &v) {
  for (int i = 0; i < N; i += 32) {
    u32 m = _mm512_test_epi16_mask(L(v.x + i), L(v.x + i));
    if (m) return i + __builtin_ctz(m);
  }
  return -1;
}
mt19937_64 rng;
static inline u32 R(u32 n) { return (u32)((rng() >> 32) * (u64)n >> 32); }
struct Span {
  V row[64];
  int piv[64];
  int n = 0;
  void red(V &v) const {
    for (int k = 0; k < n; k++) {
      int c = v.x[piv[k]];
      if (c) axpy(v.x, P - c, row[k].x, N);
    }
  }
  bool in(V v) const {
    red(v);
    return firstnz(v) < 0;
  }
  bool add(V v) {
    red(v);
    int p = firstnz(v);
    if (p < 0) return false;
    row[n] = sc(IV[v.x[p]], v);
    piv[n] = p;
    n++;
    return true;
  }
};
struct Pr {
  V a, b, v;
};
typedef vector<Pr> S;
vector<V> IN, OUT;
vector<string> INn, OUTn;
vector<char> INw, OUTw;
Span SIN;
V norm(V v) {
  int p = firstnz(v);
  if (p < 0) return v;
  return sc(IV[v.x[p]], v);
}
u64 hv(const V &v) {
  u64 h = 0x1234567;
  u64 q[32];
  memcpy(q, v.x, 256);
  for (int i = 0; i < 32; i += 1) {
    h = (h ^ q[i]) * 0x9E3779B97F4A7C15ULL;
    h ^= h >> 32;
  }
  return h;
}
u64 hashS(const S &s) {
  u64 h = 0;
  for (auto &p : s) {
    u64 x = hv(norm(p.v));
    h += x * 0xBF58476D1CE4E5B9ULL;
  }
  return h;
}
static int CO2[16], CO3[8];
int n2 = 0, n3 = 0;
int ci(int k) {
  k %= P;
  return k < 0 ? k + P : k;
}
int fr(int a, int b) { return ci(a) * IV[ci(b)] % P; }
int wM = 100, wS = 80, wR = 0, wH = 0;
bool isq(const Pr &p) { return norm(p.a) == norm(p.b); }
int cost(const S &s, int *nS = nullptr, int *nR = nullptr) {
  int t = 0, q = 0;
  for (auto &p : s)
    if (isq(p)) {
      t += wS;
      q++;
    } else
      t += wM;
  if (nS) *nS = q;
  if (wH) {
    vector<u64> h;
    for (auto &p : s) {
      u64 x = hv(norm(p.a)), y = hv(norm(p.b));
      h.push_back(x);
      if (x != y) h.push_back(y);
    }
    sort(h.begin(), h.end());
    int sh = 0;
    for (size_t i = 1; i < h.size(); i++)
      if (h[i] == h[i - 1]) sh++;
    t -= wH * sh;
  }
  if (wR || nR) {
    Span r;
    for (size_t i = 0; i < IN.size(); i++)
      if (!INw[i]) r.add(IN[i]);
    int r0 = r.n;
    for (auto &p : s) {
      r.add(p.a);
      r.add(p.b);
    }
    for (size_t i = 0; i < OUT.size(); i++)
      if (!OUTw[i]) r.add(OUT[i]);
    int k = r.n - r0;
    t += wR * k;
    if (nR) *nR = k;
  }
  return t;
}

// coordinates: basis = inputs, then whatever is new among products' values, factors, extras
struct CV {
  V c;
  u64 m;
};
static inline void setm(CV &x) {
  u64 m = 0;
  for (int i = 0; i < 64; i += 32) m |= (u64)_mm512_test_epi16_mask(L(x.c.x + i), L(x.c.x + i)) << i;
  x.m = m;
}
static inline void clr(V &v, u64 unit) {
  ST(v.x, _mm512_maskz_mov_epi16((__mmask32) ~(u32)unit, L(v.x)));
  ST(v.x + 32, _mm512_maskz_mov_epi16((__mmask32) ~(u32)(unit >> 32), L(v.x + 32)));
}
struct Basis {
  Span sp;
  V T[64];
  int nb = 0;
  bool coord(V v, V &t) {
    memset(t.x, 0, sizeof t.x);
    for (int k = 0; k < sp.n; k++) {
      int c = v.x[sp.piv[k]];
      if (c) {
        axpy(v.x, P - c, sp.row[k].x, N);
        axpy(t.x, c, T[k].x, N);
      }
    }
    return firstnz(v) < 0;
  }
  bool addb(V v) {
    V t;
    memset(t.x, 0, sizeof t.x);
    t.x[nb] = 1;
    for (int k = 0; k < sp.n; k++) {
      int c = v.x[sp.piv[k]];
      if (c) {
        axpy(v.x, P - c, sp.row[k].x, N);
        axpy(t.x, P - c, T[k].x, N);
      }
    }
    int p = firstnz(v);
    if (p < 0) return false;
    int iv = IV[v.x[p]];
    sp.row[sp.n] = sc(iv, v);
    T[sp.n] = sc(iv, t);
    sp.piv[sp.n] = p;
    sp.n++;
    nb++;
    return true;
  }
};
struct Ctx {
  vector<CV> a, b, v, out;
  u64 inm;
  Basis B;
  bool bad = false;
  CV co(const V &x) {
    CV r;
    if (!B.coord(x, r.c)) {
      if (B.nb < 60) {
        B.addb(x);
        B.coord(x, r.c);
      } else
        bad = true;
    }
    setm(r);
    return r;
  }
  void build(const S &s, const vector<V> *ext = nullptr) {
    B.sp.n = 0;
    B.nb = 0;
    for (auto &x : IN) B.addb(x);
    inm = (1ull << B.nb) - 1;
    for (auto &p : s)
      if (B.nb < 60) B.addb(p.v);
    a.clear();
    b.clear();
    v.clear();
    out.clear();
    for (auto &p : s) {
      a.push_back(co(p.a));
      b.push_back(co(p.b));
      v.push_back(co(p.v));
    }
    for (auto &o : OUT) out.push_back(co(o));
  }
};
struct Kn {
  u64 unit;
  int nr = 0;
  CV r[64];
  int piv[64];
  bool redu(CV &w) const {
    clr(w.c, unit);
    setm(w);
    if (!w.m) return true;
    for (int k = 0; k < nr; k++) {
      int c = w.c.x[piv[k]];
      if (c) { axpy(w.c.x, P - c, r[k].c.x, N); }
    }
    if (nr) {
      clr(w.c, unit);
      setm(w);
    }
    return !w.m;
  }
  bool in(const CV &x) const {
    if (!(x.m & ~unit)) return true;
    if (!nr) return false;
    CV w = x;
    return redu(w);
  }
  bool add(const CV &x) {
    if (!(x.m & ~unit)) return false;
    CV w = x;
    if (redu(w)) return false;
    if (!(w.m & (w.m - 1))) {
      unit |= w.m;
      bool hit = false;
      for (int k = 0; k < nr; k++)
        if (r[k].m & w.m) hit = true;
      if (hit) {
        vector<CV> old(r, r + nr);
        int no = nr;
        nr = 0;
        for (int k = 0; k < no; k++) add(old[k]);
      }
      return true;
    }
    int p = __builtin_ctzll(w.m);
    w.c = sc(IV[w.c.x[p]], w.c);
    r[nr] = w;
    piv[nr] = p;
    nr++;
    return true;
  }
};
bool clos(const Ctx &c, const char *use, Kn &K, char *got = nullptr, const CV *ex = nullptr) {
  int n = c.a.size();
  K.unit = c.inm;
  K.nr = 0;
  if (ex) K.add(*ex);
  char g[128];
  memset(g, 0, n);
  bool ch = true;
  while (ch) {
    ch = false;
    for (int i = 0; i < n; i++)
      if ((!use || use[i]) && !g[i] && K.in(c.a[i]) && K.in(c.b[i])) {
        g[i] = 1;
        if (K.add(c.v[i])) ch = true;
      }
  }
  if (got) memcpy(got, g, n);
  for (auto &o : c.out)
    if (!K.in(o)) return false;
  return true;
}
bool prune(S &s, int oldfrom = -1) {
  Ctx c;
  c.build(s);
  if (c.bad) return false;
  int n = s.size();
  static Kn K;
  char u[128];
  memset(u, 1, n);
  vector<int> o, o2;
  for (int i = 0; i < n; i++) (oldfrom >= 0 && i < oldfrom ? o2 : o).push_back(i);
  shuffle(o.begin(), o.end(), rng);
  shuffle(o2.begin(), o2.end(), rng);
  for (int x : o2) o.push_back(x);
  bool any = false;
  for (int i : o) {
    u[i] = 0;
    if (clos(c, u, K))
      any = true;
    else
      u[i] = 1;
  }
  if (any) {
    S t;
    for (int i = 0; i < n; i++)
      if (u[i]) t.push_back(s[i]);
    s = t;
  }
  return any;
}
void sortS(S &s) {
  Span sp = SIN;
  S t;
  vector<char> d(s.size(), 0);
  bool ch = true;
  while (ch) {
    ch = false;
    for (size_t i = 0; i < s.size(); i++)
      if (!d[i] && sp.in(s[i].a) && sp.in(s[i].b)) {
        d[i] = 1;
        ch = true;
        sp.add(s[i].v);
        t.push_back(s[i]);
      }
  }
  for (size_t i = 0; i < s.size(); i++)
    if (!d[i]) t.push_back(s[i]);
  s = t;
}
vector<V> natpool(const Span &sp, const S &s, const vector<V> *more) {
  vector<V> U;
  unordered_set<u64> hs;
  auto put = [&](const V &x) {
    if (!sp.in(x)) return;
    V y = norm(x);
    if (firstnz(y) < 0) return;
    if (hs.insert(hv(y)).second) U.push_back(x);
  };
  for (auto &v : IN) put(v);
  for (auto &p : s) {
    put(p.a);
    put(p.b);
    put(p.v);
  }
  for (auto &v : OUT) put(v);
  if (more)
    for (auto &v : *more) put(v);
  return U;
}
struct Cand {
  V a, b;
};
// find a,b in the span (a sparse over a random natural basis) with ab = c f mod span, c != 0
vector<Cand> minrank(const Span &K, const S &sch, const V &f, size_t maxc, int tries, const vector<V> &more) {
  vector<Cand> res;
  vector<V> pool = natpool(K, sch, &more);
  shuffle(pool.begin(), pool.end(), rng);
  vector<V> B;
  Span sb;
  sb.n = 0;
  bool sub = K.n > 10 && R(10) < 5;
  if (sub) {
    vector<V> fav;
    for (auto &v : more)
      if (K.in(v)) fav.push_back(v);
    for (auto &p : sch)
      for (const V *w : {&p.a, &p.b})
        if (R(3) == 0 && K.in(*w)) fav.push_back(*w);
    shuffle(fav.begin(), fav.end(), rng);
    size_t lim = 4 + R(5);
    for (auto &v : fav)
      if (B.size() < lim && sb.add(v)) B.push_back(v);
    for (auto &v : pool)
      if (B.size() < lim + 1 && sb.add(v)) B.push_back(v);
  } else {
    for (auto &v : pool)
      if ((int)B.size() < K.n && (int)B.size() < 31 && sb.add(v)) B.push_back(v);
  }
  int m = B.size();
  if (m < 1) return res;
  Span sp = K;
  if (!sp.add(f)) return res;
  int Rk = sp.n;
  static V rr[64];
  for (int i = 0; i < Rk; i++) rr[i] = sp.row[i];
  for (int k = Rk - 1; k >= 0; k--)
    for (int j = 0; j < k; j++) {
      int c = rr[j].x[sp.piv[k]];
      if (c) axpy(rr[j].x, P - c, rr[k].x, N);
    }
  char isp[N] = {0};
  for (int k = 0; k < Rk; k++) isp[sp.piv[k]] = 1;
  int fre[N], nf = 0;
  for (int i = 0; i < N; i++)
    if (!isp[i]) fre[nf++] = i;
  int Q = m + 2;
  if (Q > nf) Q = nf;
  if (Q < m) return res;
  static V ph[64];
  for (int q = 0; q < Q; q++) {
    V w;
    memset(w.x, 0, sizeof w.x);
    w.x[fre[q]] = 1;
    for (int t = 0; t < 3 && nf > Q; t++) { w.x[fre[Q + R(nf - Q)]] = R(P); }
    for (int k = 0; k < Rk; k++) {
      int s = 0;
      for (int z = 0; z < nf; z++) {
        int i = fre[z];
        if (w.x[i]) s += w.x[i] * rr[k].x[i] % P;
      }
      s %= P;
      w.x[sp.piv[k]] = s ? P - s : 0;
    }
    ph[q] = w;
  }
  alignas(64) static u16 FF[32][36][32];
  alignas(64) u16 G[36][32];
  memset(FF, 0, sizeof FF);
  for (int q = 0; q < Q; q++)
    for (int i = 0; i < m; i++) {
      V t = ph[q] * B[i];
      for (int j = i; j < m; j++) {
        V z = t * B[j];
        int s = 0;
        for (int x = 0; x < N; x += 32) {
          __m512i v = L(z.x + x);
          __m512i w = _mm512_add_epi32(_mm512_and_si512(v, _mm512_set1_epi32(0xffff)), _mm512_srli_epi32(v, 16));
          s += _mm512_reduce_add_epi32(w);
        }
        FF[i][q][j] = FF[j][q][i] = s % P;
      }
    }
  auto test = [&](const int *ai, const int *ac, int na) {
    for (int q = 0; q < Q; q++) {
      __m512i g = _mm512_mullo_epi16(L(FF[ai[0]][q]), _mm512_set1_epi16(ac[0]));
      g = md(g);
      for (int t = 1; t < na; t++) g = md(_mm512_add_epi16(g, _mm512_mullo_epi16(L(FF[ai[t]][q]), _mm512_set1_epi16(ac[t]))));
      ST(G[q], g);
    }
    int r = 0;
    int pc[32];
    u32 freec = 0;
    for (int j = 0; j < m; j++) {
      int p = -1;
      for (int q = r; q < Q; q++)
        if (G[q][j]) {
          p = q;
          break;
        }
      if (p < 0) {
        freec |= 1u << j;
        continue;
      }
      if (p != r) {
        __m512i x = L(G[p]), y = L(G[r]);
        ST(G[p], y);
        ST(G[r], x);
      }
      int iv = IV[G[r][j]];
      if (iv != 1) ST(G[r], md(_mm512_mullo_epi16(L(G[r]), _mm512_set1_epi16(iv))));
      for (int q = r + 1; q < Q; q++)
        if (G[q][j]) axpy(G[q], P - G[q][j], G[r], 32);
      pc[r] = j;
      r++;
      if (r == m) return;
    }
    V av;
    memset(av.x, 0, sizeof av.x);
    for (int t = 0; t < na; t++) av = av + sc(ac[t], B[ai[t]]);
    V hit[32];
    int nh = 0;
    V non[32];
    int nn = 0;
    for (int j = 0; j < m; j++)
      if (freec >> j & 1) {
        int b[32] = {0};
        b[j] = 1;
        for (int k = r - 1; k >= 0; k--) {
          int s = 0;
          for (int x = pc[k] + 1; x < m; x++) s += G[k][x] * b[x];
          s %= P;
          b[pc[k]] = s ? P - s : 0;
        }
        V bv;
        memset(bv.x, 0, sizeof bv.x);
        for (int x = 0; x < m; x++)
          if (b[x]) bv = bv + sc(b[x], B[x]);
        V pr = av * bv;
        if (K.in(pr))
          non[nn++] = bv;
        else {
          Span s2 = K;
          s2.add(pr);
          if (s2.in(f)) hit[nh++] = bv;
        }
      }
    if (!nh) return;
    Cand cd;
    cd.a = av;
    cd.b = hit[R(nh)];
    for (int i = 0; i < nn; i++)
      if (R(3) == 0) cd.b = cd.b + sc(CO2[R(n2)], non[i]);
    res.push_back(cd);
  };
  for (int i = 0; i < m && res.size() < maxc; i++) {
    int a = i, c = 1;
    test(&a, &c, 1);
  }
  if (m <= 10) {
    for (int i = 0; i < m && res.size() < maxc; i++)
      for (int j = i + 1; j < m; j++)
        for (int t = 0; t < n2; t++) {
          int a[2] = {i, j}, c[2] = {1, CO2[t]};
          test(a, c, 2);
        }
  } else
    for (int t = 0; t < tries && res.size() < maxc; t++) {
      int i = R(m), j = R(m);
      if (i == j) continue;
      int a[2] = {i, j}, c[2] = {1, R(2) ? (R(2) ? 1 : P - 1) : CO2[R(n2)]};
      test(a, c, 2);
    }
  for (int t = 0; t < tries && res.size() < maxc; t++) {
    int i = R(m), j = R(m), k = R(m);
    if (i == j || j == k || i == k) continue;
    int l = R(m);
    bool four = R(4) == 0 && l != i && l != j && l != k;
    int a[4] = {i, j, k, l}, c[4] = {1, CO3[R(n3)], CO3[R(n3)], CO3[R(n3)]};
    test(a, c, four ? 4 : 3);
  }
  return res;
}
string coefs(int c) {
  for (int d = 1; d <= 12; d++) {
    int t = c * d % P;
    if (t <= 16) { return d == 1 ? to_string(t) : to_string(t) + "/" + to_string(d); }
    if (P - t <= 16) { return "-" + (d == 1 ? to_string(P - t) : to_string(P - t) + "/" + to_string(d)); }
  }
  return "?" + to_string(c);
}
string expr(const vector<V> &B, const vector<string> &nm, const V &f) {
  int m = B.size();
  vector<vector<int>> M(N, vector<int>(m + 1));
  for (int i = 0; i < N; i++) {
    for (int k = 0; k < m; k++) M[i][k] = B[k].x[i];
    M[i][m] = f.x[i];
  }
  int r = 0;
  vector<int> pc;
  for (int j = 0; j < m; j++) {
    int p = -1;
    for (int i = r; i < N; i++)
      if (M[i][j]) {
        p = i;
        break;
      }
    if (p < 0) continue;
    swap(M[p], M[r]);
    int iv = IV[M[r][j]];
    for (int x = j; x <= m; x++) M[r][x] = iv * M[r][x] % P;
    for (int i = 0; i < N; i++)
      if (i != r && M[i][j]) {
        int nc = P - M[i][j];
        for (int x = j; x <= m; x++) M[i][x] = (nc * M[r][x] + M[i][x]) % P;
      }
    pc.push_back(j);
    r++;
  }
  for (int i = r; i < N; i++)
    if (M[i][m]) return "NOTINSPAN";
  string s;
  for (int k = 0; k < r; k++) {
    int c = M[k][m];
    if (c) {
      string t = coefs(c);
      s += (s.size() && t[0] != '-' ? "+" : "") + (t == "1" ? "" : t == "-1" ? "-" : t + "*") + nm[pc[k]];
    }
  }
  return s.size() ? s : "0";
}
void print(S s, FILE *fo) {
  sortS(s);
  vector<V> B;
  vector<string> nm;
  Span sp;
  sp.n = 0;
  for (size_t i = 0; i < IN.size(); i++)
    if (sp.add(IN[i])) {
      B.push_back(IN[i]);
      nm.push_back(INn[i]);
    }
  for (size_t i = 0; i < s.size(); i++) {
    string nn = "p" + to_string(i + 1);
    fprintf(fo, "%s=(%s)*(%s)\n", nn.c_str(), expr(B, nm, s[i].a).c_str(), expr(B, nm, s[i].b).c_str());
    if (sp.add(s[i].v)) {
      B.push_back(s[i].v);
      nm.push_back(nn);
    } else
      fprintf(fo, "  (dependent)\n");
  }
  for (size_t i = 0; i < OUT.size(); i++) fprintf(fo, "%s=%s\n", OUTn[i].c_str(), expr(B, nm, OUT[i]).c_str());
  fflush(fo);
}

// two products that share a factor c: is one product c*b enough in their place?
bool merge(S &z) {
  int n = z.size();
  vector<u64> ha(n), hb(n);
  for (int i = 0; i < n; i++) {
    ha[i] = hv(norm(z[i].a));
    hb[i] = hv(norm(z[i].b));
  }
  Ctx cx;
  cx.build(z);
  if (cx.bad) return false;
  static Kn K, K2;
  bool any = false;
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
      const V *c = nullptr;
      if (ha[i] == ha[j] || ha[i] == hb[j])
        c = &z[i].a;
      else if (hb[i] == ha[j] || hb[i] == hb[j])
        c = &z[i].b;
      if (!c) continue;
      char u[128];
      memset(u, 1, n);
      u[i] = u[j] = 0;
      char got[128];
      bool ok = clos(cx, u, K, got);
      if (ok) {
        S t;
        for (int k = 0; k < n; k++)
          if (u[k]) t.push_back(z[k]);
        z = t;
        return true;
      }
      CV cc = cx.co(*c);
      if (cx.bad) return any;
      if (!K.in(cc)) continue;
      vector<pair<V, CV>> um;
      auto tryf = [&](const V &f, const CV &fc) {
        if (K.in(fc)) return;
        um.push_back({f, fc});
      };
      for (int k = 0; k < n; k++)
        if (u[k] && !got[k]) {
          tryf(z[k].a, cx.a[k]);
          tryf(z[k].b, cx.b[k]);
        }
      for (size_t k = 0; k < OUT.size(); k++) tryf(OUT[k], cx.out[k]);
      for (auto &f : um) {
        if (!clos(cx, u, K2, nullptr, &f.second)) continue; // b with c b = f mod K: linear
        Span KS = SIN;
        vector<V> kb;
        for (auto &x : IN) kb.push_back(x);
        for (int k = 0; k < n; k++)
          if (u[k] && got[k]) {
            KS.add(z[k].v);
            kb.push_back(z[k].v);
          }
        Basis Bs;
        for (auto &x : kb) Bs.addb(x); // known basis
        // solve sum b_k (c*kb_k) in KS + f
        Basis Q;
        vector<V> imgs;
        Span S2 = KS;
        int m = Bs.nb;
        vector<V> ind;
        {
          Span si;
          si.n = 0;
          for (auto &x : kb)
            if (si.add(x)) ind.push_back(x);
        } // independent known
        // eliminate: vectors w_k = c*ind_k reduced by KS, target f reduced by KS
        vector<V> w;
        for (auto &x : ind) {
          V y = (*c) * x;
          KS.red(y);
          w.push_back(y);
        }
        V g = f.first;
        KS.red(g);
        Basis Z;
        Z.sp.n = 0;
        vector<int> id;
        vector<V> comb; // track combos in V (values)
        vector<V> rows, vals;
        vector<int> pv;
        for (size_t k = 0; k < w.size(); k++) {
          V y = w[k], val = ind[k];
          for (size_t r = 0; r < rows.size(); r++) {
            int q = y.x[pv[r]];
            if (q) {
              axpy(y.x, P - q, rows[r].x, N);
              axpy(val.x, P - q, vals[r].x, N);
            }
          }
          int p = firstnz(y);
          if (p < 0) continue;
          int iv = IV[y.x[p]];
          rows.push_back(sc(iv, y));
          vals.push_back(sc(iv, val));
          pv.push_back(p);
        }
        V y = g, val;
        memset(val.x, 0, sizeof val.x);
        for (size_t r = 0; r < rows.size(); r++) {
          int q = y.x[pv[r]];
          if (q) {
            axpy(y.x, P - q, rows[r].x, N);
            axpy(val.x, q, vals[r].x, N);
          }
        }
        if (firstnz(y) >= 0) continue;
        Pr p;
        p.a = *c;
        p.b = val;
        p.v = p.a * p.b;
        S t;
        for (int k = 0; k < n; k++)
          if (u[k]) t.push_back(z[k]);
        t.push_back(p);
        Ctx c2;
        c2.build(t);
        if (!c2.bad && clos(c2, nullptr, K2)) {
          z = t;
          return true;
        }
      }
    }
  return any;
}
S BASE;
vector<V> MORE;
u64 hashK(const S &s) {
  Span sp = SIN;
  for (auto &p : s) sp.add(p.v);
  int n = sp.n; // reduced echelon with increasing pivots: make rref
  static V r[64];
  vector<pair<int, int>> o;
  for (int i = 0; i < n; i++) { r[i] = sp.row[i]; }
  // full gauss-jordan by columns
  int rk = 0;
  vector<int> used(n, 0);
  u64 h = 0;
  vector<V> M(r, r + n);
  for (int col = 0; col < N && rk < n; col++) {
    int p = -1;
    for (int i = rk; i < n; i++)
      if (M[i].x[col]) {
        p = i;
        break;
      }
    if (p < 0) continue;
    swap(M[p], M[rk]);
    M[rk] = sc(IV[M[rk].x[col]], M[rk]);
    for (int i = 0; i < n; i++)
      if (i != rk && M[i].x[col]) axpy(M[i].x, P - M[i].x[col], M[rk].x, N);
    rk++;
  }
  for (int i = 0; i < rk; i++) {
    h = h * 0x9E3779B97F4A7C15ULL + hv(M[i]);
    h ^= h >> 29;
  }
  return h;
}
int TR = 60;
long nmr = 0, ngood = 0;
// ---- wide solver: all a, b in the known span with a b = f modulo it (up to search effort)
static const int NW = 320;
struct alignas(64) WV {
  u16 x[NW];
};
vector<WV> WIN;
long wd_dead = 0, wd_try = 0, wd_found = 0, wd_nosol = 0;
double wd_t = 0;
int WEFF = 60;
static inline void waxpy(u16 *v, int c, const u16 *r, int n) {
  __m512i k = _mm512_set1_epi16(c);
  for (int i = 0; i < n; i += 32) ST(v + i, md(_mm512_add_epi16(_mm512_mullo_epi16(L(r + i), k), L(v + i))));
}
static inline void wscale(u16 *v, int c, int n) {
  __m512i k = _mm512_set1_epi16(c);
  for (int i = 0; i < n; i += 32) ST(v + i, md(_mm512_mullo_epi16(L(v + i), k)));
}
static inline int wfirst(const u16 *v, int n) {
  for (int i = 0; i < n; i += 32) {
    u32 m = _mm512_test_epi16_mask(L(v + i), L(v + i));
    if (m) return i + __builtin_ctz(m);
  }
  return -1;
}
static int rankle2(const vector<vector<int>> &M, int m, vector<int> &A, vector<int> &B2);
// returns true and a,b (as V)
bool wsolve(const S &t2, const char *got, const V &f, vector<Cand> &out) {
  auto T0 = chrono::steady_clock::now();
  wd_try++;
  // order the available products
  S av;
  for (size_t i = 0; i < t2.size(); i++)
    if (got[i]) av.push_back(t2[i]);
  sortS(av);
  Basis B;
  B.sp.n = 0;
  B.nb = 0;
  vector<WV> wb;
  vector<V> vb;
  for (size_t i = 0; i < IN.size(); i++)
    if (B.addb(IN[i])) {
      wb.push_back(WIN[i]);
      vb.push_back(IN[i]);
    }
  auto wide = [&](const V &x, WV &w) -> bool {
    V c;
    if (!B.coord(x, c)) return false;
    memset(w.x, 0, sizeof w.x);
    for (int k = 0; k < B.nb; k++)
      if (c.x[k]) waxpy(w.x, c.x[k], wb[k].x, NW);
    return true;
  };
  for (auto &p : av) {
    WV a, b, v;
    if (!wide(p.a, a) || !wide(p.b, b)) return false;
    for (int i = 0; i < NW; i += 32) ST(v.x + i, md(_mm512_mullo_epi16(L(a.x + i), L(b.x + i))));
    if (B.nb < 60 && B.addb(p.v)) {
      wb.push_back(v);
      vb.push_back(p.v);
    }
  }
  int m = B.nb;
  if (m > 24) { return false; } // f's wide value: needs f in terms of the whole scheme; given by caller's global wide table
  extern bool fwide(const V &f, WV &w);
  WV wf;
  if (!fwide(f, wf)) return false;
  // echelon of K, f
  vector<WV> E;
  vector<int> ep;
  for (auto w : wb) {
    for (size_t k = 0; k < E.size(); k++) {
      int c = w.x[ep[k]];
      if (c) waxpy(w.x, P - c, E[k].x, NW);
    }
    int p = wfirst(w.x, NW);
    if (p < 0) return false;
    wscale(w.x, IV[w.x[p]], NW);
    E.push_back(w);
    ep.push_back(p);
  }
  WV fr = wf;
  for (size_t k = 0; k < E.size(); k++) {
    int c = fr.x[ep[k]];
    if (c) waxpy(fr.x, P - c, E[k].x, NW);
  }
  int fp = wfirst(fr.x, NW);
  if (fp < 0) return false;
  wscale(fr.x, IV[fr.x[fp]], NW);
  int nm = m * (m + 1) / 2;
  int TW = (nm + 31) / 32 * 32;
  struct Row {
    WV w;
    vector<u16> dummy;
  };
  static u16 *buf = nullptr;
  static size_t cap = 0;
  size_t stride = NW + 320;
  if (!buf) {
    buf = (u16 *)aligned_alloc(64, sizeof(u16) * (NW + 320) * 320);
    cap = 320;
  }
  if (nm > 300) return false;
  memset(buf, 0, sizeof(u16) * stride * nm);
  vector<pair<int, int>> mon;
  for (int i = 0; i < m; i++)
    for (int j = i; j < m; j++) mon.push_back({i, j});
  vector<int> fc(nm);
  for (int q = 0; q < nm; q++) {
    u16 *r = buf + q * stride;
    auto [i, j] = mon[q];
    for (int x = 0; x < NW; x += 32) ST(r + x, md(_mm512_mullo_epi16(L(wb[i].x + x), L(wb[j].x + x))));
    for (size_t k = 0; k < E.size(); k++) {
      int c = r[ep[k]];
      if (c) waxpy(r, P - c, E[k].x, NW);
    }
    r[NW + q] = 1;
    int c = r[fp];
    if (c) waxpy(r, P - c, fr.x, NW);
    r[NW + TW - 0 > stride - 1 ? stride - 1 : NW + TW] = 0;
    fc[q] = c;
  }
  // eliminate
  vector<int> pr, pp;
  vector<int> nul;
  for (int q = 0; q < nm; q++) {
    u16 *r = buf + q * stride;
    for (size_t k = 0; k < pr.size(); k++) {
      int c = r[pp[k]];
      if (c) waxpy(r, P - c, buf + pr[k] * stride, NW + TW);
    }
    int p = wfirst(r, NW);
    if (p < 0) {
      nul.push_back(q);
      continue;
    }
    wscale(r, IV[r[p]], NW + TW);
    pr.push_back(q);
    pp.push_back(p);
  }
  int w = nul.size();
  vector<vector<int>> F(w, vector<int>(nm));
  vector<int> ff(w);
  for (int k = 0; k < w; k++) {
    u16 *r = buf + nul[k] * stride + NW;
    long s = 0;
    for (int q = 0; q < nm; q++) {
      F[k][q] = r[q];
      s += r[q] * fc[q];
    }
    ff[k] = s % P;
  }
  int base = -1;
  for (int k = 0; k < w; k++)
    if (ff[k]) {
      base = k;
      break;
    }
  if (base < 0) {
    wd_dead++;
    wd_t += chrono::duration<double>(chrono::steady_clock::now() - T0).count();
    return false;
  }
  // normalise: M0 with f coefficient 1, others 0
  {
    int iv = IV[ff[base]];
    for (auto &x : F[base]) x = x * iv % P;
    for (int k = 0; k < w; k++)
      if (k != base && ff[k]) {
        int c = P - ff[k];
        for (int q = 0; q < nm; q++) F[k][q] = (F[k][q] + c * F[base][q]) % P;
      }
    swap(F[0], F[base]);
  }
  if (NW - (int)E.size() - (int)pr.size() < 8) return false; // not enough points
  int half = (P + 1) / 2;
  auto toM = [&](const vector<int> &x) {
    vector<vector<int>> M(m, vector<int>(m));
    for (int q = 0; q < nm; q++) {
      auto [i, j] = mon[q];
      if (i == j)
        M[i][i] = x[q];
      else
        M[i][j] = M[j][i] = x[q] * half % P;
    }
    return M;
  };
  vector<vector<vector<int>>> G(w);
  for (int k = 0; k < w; k++) G[k] = toM(F[k]);
  // natural vectors' coordinates: to choose natural bases
  vector<V> pool = natpool(B.sp, av, nullptr);
  vector<vector<int>> pc;
  for (auto &x : pool) {
    V c;
    if (B.coord(x, c)) {
      vector<int> y(m);
      for (int i = 0; i < m; i++) y[i] = c.x[i];
      pc.push_back(y);
    }
  }
  bool found = false;
  for (int att = 0; att < WEFF && !found;
       att++) { // natural basis: rows of T (m x m); in it coordinates x' with v = sum x'_i b_i ; form on coefficient: elements are B-basis
                // variables; form M in monomials of wb. change: wb_i = sum_j S_ij nb_j -> M' = S^T M S
    vector<int> o(pc.size());
    iota(o.begin(), o.end(), 0);
    shuffle(o.begin(), o.end(), rng);
    vector<vector<int>> nb;
    {
      vector<vector<int>> ech;
      vector<int> epv;
      for (int i : o) {
        if ((int)nb.size() == m) break;
        vector<int> y = pc[i];
        for (size_t k = 0; k < ech.size(); k++) {
          int c = y[epv[k]];
          if (c)
            for (int x = 0; x < m; x++) y[x] = (y[x] + (P - c) * ech[k][x]) % P;
        }
        int p = -1;
        for (int x = 0; x < m; x++)
          if (y[x]) {
            p = x;
            break;
          }
        if (p < 0) continue;
        int iv = IV[y[p]];
        for (auto &x : y) x = x * iv % P;
        ech.push_back(y);
        epv.push_back(p);
        nb.push_back(pc[i]);
      }
      if ((int)nb.size() < m) continue;
    }
    if (att == 0) {
      for (int i = 0; i < m; i++) {
        nb[i].assign(m, 0);
        nb[i][i] = 1;
      }
    }
    // S = inverse of nb (nb_j = sum_i nb[j][i] wb_i) ; wb_i = sum_j Sm[i][j] nb_j
    vector<vector<int>> A(m, vector<int>(2 * m));
    for (int i = 0; i < m; i++) {
      for (int j = 0; j < m; j++) A[i][j] = nb[i][j];
      A[i][m + i] = 1;
    }
    for (int c = 0; c < m; c++) {
      int p = c;
      while (p < m && !A[p][c]) p++;
      if (p == m) { break; }
      swap(A[p], A[c]);
      int iv = IV[A[c][c]];
      for (auto &x : A[c]) x = x * iv % P;
      for (int i = 0; i < m; i++)
        if (i != c && A[i][c]) {
          int k = P - A[i][c];
          for (int x = 0; x < 2 * m; x++) A[i][x] = (A[i][x] + k * A[c][x]) % P;
        }
    }
    vector<vector<int>> Si(m, vector<int>(m));
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++) Si[i][j] = A[i][m + j];
    vector<vector<vector<int>>> H(w, vector<vector<int>>(m, vector<int>(m)));
    for (int k = 0; k < w; k++) {
      vector<vector<int>> T1(m, vector<int>(m));
      for (int i = 0; i < m; i++)
        for (int j = 0; j < m; j++) {
          int s = 0;
          for (int x = 0; x < m; x++) s += G[k][i][x] * Si[x][j];
          T1[i][j] = s % P;
        }
      for (int i = 0; i < m; i++)
        for (int j = 0; j < m; j++) {
          int s = 0;
          for (int x = 0; x < m; x++) s += Si[x][i] * T1[x][j];
          H[k][i][j] = s % P;
        }
    }
    for (int rep = 0; rep < 12 && !found; rep++) { // rows of Z zero, greedily until the affine space has dimension <= 1
      vector<int> zo(m);
      iota(zo.begin(), zo.end(), 0);
      shuffle(zo.begin(), zo.end(), rng); // affine solution space: x0 + span(X)
      vector<int> x0(w, 0);
      x0[0] = 1;
      vector<vector<int>> X;
      for (int k = 1; k < w; k++) {
        vector<int> e(w, 0);
        e[k] = 1;
        X.push_back(e);
      }
      bool dead = false;
      int used = 0;
      for (int z : zo) {
        if ((int)X.size() <= 1) break;
        vector<int> sx0 = x0;
        auto sX = X;
        bool bad = false;
        for (int j = 0; j < m && !bad; j++) {
          auto ev = [&](const vector<int> &x) {
            long s = 0;
            for (int k = 0; k < w; k++)
              if (x[k]) s += x[k] * H[k][z][j];
            return (int)(s % P);
          };
          int c0 = ev(x0);
          vector<int> cs(X.size());
          int p = -1;
          for (size_t k = 0; k < X.size(); k++) {
            cs[k] = ev(X[k]);
            if (cs[k] && p < 0) p = k;
          }
          if (p < 0) {
            if (c0) bad = true;
            continue;
          }
          int iv = IV[cs[p]];
          vector<int> xp = X[p];
          for (auto &y : xp) y = y * iv % P;
          if (c0) {
            int k2 = P - c0;
            for (int y = 0; y < w; y++) x0[y] = (x0[y] + k2 * xp[y]) % P;
          }
          vector<vector<int>> nx;
          for (size_t k = 0; k < X.size(); k++)
            if ((int)k != p) {
              if (cs[k]) {
                int k2 = P - cs[k];
                for (int y = 0; y < w; y++) X[k][y] = (X[k][y] + k2 * xp[y]) % P;
              }
              nx.push_back(X[k]);
            }
          X = nx;
        }
        if (bad) {
          x0 = sx0;
          X = sX;
          if (R(2)) {
            continue;
          } else {
            dead = true;
            break;
          }
        }
        used++;
      }
      if (dead || X.size() > 1) continue;
      vector<vector<int>> M(m, vector<int>(m)), M1;
      auto comb = [&](const vector<int> &x) {
        vector<vector<int>> R_(m, vector<int>(m));
        for (int k = 0; k < w; k++)
          if (x[k])
            for (int i = 0; i < m; i++)
              for (int j = 0; j < m; j++) R_[i][j] = (R_[i][j] + x[k] * H[k][i][j]) % P;
        return R_;
      };
      M = comb(x0);
      if (X.size()) M1 = comb(X[0]);
      int L1 = X.size() ? P : 1;
      for (int la = 0; la < L1 && !found; la++) {
        vector<vector<int>> Q = M;
        if (la)
          for (int i = 0; i < m; i++)
            for (int j = 0; j < m; j++) Q[i][j] = (Q[i][j] + la * M1[i][j]) % P;
        vector<int> a, b;
        if (rankle2(Q, m, a, b)) {
          V av_, bv_;
          memset(av_.x, 0, sizeof av_.x);
          bv_ = av_;
          for (int j = 0; j < m; j++) {
            V e;
            memset(e.x, 0, sizeof e.x);
            for (int i = 0; i < m; i++)
              if (nb[j][i]) e = e + sc(nb[j][i], vb[i]);
            if (a[j]) av_ = av_ + sc(a[j], e);
            if (b[j]) bv_ = bv_ + sc(b[j], e);
          }
          V pr_ = av_ * bv_;
          Span s2 = B.sp;
          if (!s2.in(pr_)) {
            s2.add(pr_);
            if (s2.in(f)) {
              out.push_back({av_, bv_});
              found = true;
              wd_found++;
            }
          }
        }
      }
    }
  }
  if (!found) wd_nosol++;
  wd_t += chrono::duration<double>(chrono::steady_clock::now() - T0).count();
  return found;
}
// symmetric M of rank <= 2 that splits: M = (a b^T + b a^T)/2
static int rankle2(const vector<vector<int>> &M, int m, vector<int> &a, vector<int> &b) {
  int i0 = -1, j0 = -1;
  for (int i = 0; i < m && i0 < 0; i++)
    if (M[i][i]) {
      i0 = i;
      j0 = i;
    }
  if (i0 < 0) {
    for (int i = 0; i < m && i0 < 0; i++)
      for (int j = i + 1; j < m; j++)
        if (M[i][j]) {
          i0 = i;
          j0 = j;
          break;
        }
    if (i0 < 0) return 0; // no squares: q = 2 sum M_ij; rank 2 iff rows i0, j0 span: q = 2/(M_ij) * (row_i . x)(row_j . x)
    int iv = IV[M[i0][j0]];
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++) {
        if (((M[i0][i] * M[j0][j] + M[i0][j] * M[j0][i]) % P * iv) % P != M[i][j]) return 0;
      }
    a = M[i0];
    b = M[j0];
    return 1;
  }
  int d = M[i0][i0], iv = IV[d]; // M - row row^T / d has rank <=1
  int j1 = -1;
  auto el = [&](int i, int j) {
    int x = M[i][j] + (P - M[i0][i] * M[i0][j] % P * iv % P);
    return x % P;
  };
  for (int j = 0; j < m && j1 < 0; j++)
    if (el(j, j)) j1 = j;
  if (j1 < 0) {
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++)
        if (el(i, j)) return 0;
    a = M[i0];
    b = M[i0];
    return 1;
  }
  int e = el(j1, j1), ie = IV[e];
  vector<int> r2(m);
  for (int j = 0; j < m; j++) r2[j] = el(j1, j);
  for (int i = 0; i < m; i++)
    for (int j = i; j < m; j++)
      if (r2[i] * r2[j] % P * ie % P != el(i, j))
        return 0;               // q = (r1.x)^2/d + (r2.x)^2/e ; splits iff -d*e... is a square: (r1)^2/d + r2^2/e = 1/d (r1^2 + (d/e) r2^2)
  int k = (P - d * ie % P) % P; // need s^2 = -d/e
  int s = -1;
  for (int x = 0; x < P; x++)
    if (x * x % P == k) {
      s = x;
      break;
    }
  if (s < 0) return 0;
  a.assign(m, 0);
  b.assign(m, 0);
  for (int j = 0; j < m; j++) {
    a[j] = (M[i0][j] + s * r2[j]) % P;
    b[j] = (M[i0][j] + (P - s) * r2[j]) % P;
  }
  return 1;
}
Basis FB;
vector<WV> FW; // whole scheme's wide table
bool fwide(const V &f, WV &w) {
  V c;
  if (!FB.coord(f, c)) return false;
  memset(w.x, 0, sizeof w.x);
  for (int k = 0; k < FB.nb; k++)
    if (c.x[k]) waxpy(w.x, c.x[k], FW[k].x, NW);
  return true;
}
void fbuild(S s) {
  sortS(s);
  FB.sp.n = 0;
  FB.nb = 0;
  FW.clear();
  for (size_t i = 0; i < IN.size(); i++)
    if (FB.addb(IN[i])) FW.push_back(WIN[i]);
  for (auto &p : s) {
    WV a, b, v;
    if (!fwide(p.a, a) || !fwide(p.b, b)) continue;
    for (int i = 0; i < NW; i += 32) ST(v.x + i, md(_mm512_mullo_epi16(L(a.x + i), L(b.x + i))));
    if (FB.nb < 60 && FB.addb(p.v)) FW.push_back(v);
  }
}

// remove two (or three with rem=3 and a natural product p1), add one by minrank
bool rm2(S &z) {
  int n = z.size();
  Ctx cx;
  cx.build(z);
  if (cx.bad) return false;
  static Kn K, K2;
  char got[128];
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
      char u[128];
      memset(u, 1, n);
      u[i] = u[j] = 0;
      bool ok = clos(cx, u, K, got);
      if (ok) {
        S t;
        for (int k = 0; k < n; k++)
          if (u[k]) t.push_back(z[k]);
        z = t;
        return true;
      }
      vector<int> good; // first missing factor that closes
      for (int k = 0; k < n && good.empty(); k++)
        if (u[k] && !got[k]) {
          if (!K.in(cx.a[k]) && clos(cx, u, K2, nullptr, &cx.a[k]))
            good.push_back(2 * k);
          else if (!K.in(cx.b[k]) && clos(cx, u, K2, nullptr, &cx.b[k]))
            good.push_back(2 * k + 1);
        }
      for (size_t k = 0; k < OUT.size() && good.empty(); k++)
        if (!K.in(cx.out[k]) && clos(cx, u, K2, nullptr, &cx.out[k])) good.push_back(-1 - (int)k);
      if (good.empty()) continue;
      ngood++;
      V f = good[0] >= 0 ? ((good[0] & 1) ? z[good[0] / 2].b : z[good[0] / 2].a) : OUT[-1 - good[0]];
      Span KS = SIN;
      S t;
      for (int k = 0; k < n; k++)
        if (u[k]) {
          t.push_back(z[k]);
          if (got[k]) KS.add(z[k].v);
        }
      vector<V> more = {z[i].a, z[i].b, z[j].a, z[j].b};
      for (int rep = 0; rep < 2; rep++) {
        nmr++;
        auto cs = minrank(KS, t, f, 2, TR, more);
        for (auto &q : cs) {
          S y = t;
          y.push_back({q.a, q.b, q.a * q.b});
          Ctx c2;
          c2.build(y);
          if (!c2.bad && clos(c2, nullptr, K2)) {
            z = y;
            return true;
          }
        }
      }
    }
  return false;
}
// remove three, add p1 and one by minrank
bool rm3(S &z, const Pr &p1, const function<bool()> &stop) {
  S e = z;
  e.push_back(p1);
  int n = z.size();
  Ctx cx;
  cx.build(e);
  if (cx.bad) return false;
  static Kn K, K2;
  char got[128];
  char u[128];
  memset(u, 1, n + 1);
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
      if (stop()) return false;
      for (int l = j + 1; l < n; l++) {
        u[i] = u[j] = u[l] = 0;
        auto rst = [&] { u[i] = u[j] = u[l] = 1; };
        bool ok = clos(cx, u, K, got);
        if (ok) {
          S t;
          for (int k = 0; k <= n; k++)
            if (u[k]) t.push_back(e[k]);
          z = t;
          return true;
        }
        if (!got[n]) {
          rst();
          continue;
        }
        int g = 0;
        bool have = false;
        for (int k = 0; k < n && !have; k++)
          if (u[k] && !got[k]) {
            if (!K.in(cx.a[k]) && clos(cx, u, K2, nullptr, &cx.a[k])) {
              g = 2 * k;
              have = true;
            } else if (!K.in(cx.b[k]) && clos(cx, u, K2, nullptr, &cx.b[k])) {
              g = 2 * k + 1;
              have = true;
            }
          }
        for (size_t k = 0; k < OUT.size() && !have; k++)
          if (!K.in(cx.out[k]) && clos(cx, u, K2, nullptr, &cx.out[k])) {
            g = -1 - (int)k;
            have = true;
          }
        if (!have) {
          rst();
          continue;
        }
        ngood++;
        V f = g >= 0 ? ((g & 1) ? e[g / 2].b : e[g / 2].a) : OUT[-1 - g];
        Span KS = SIN;
        S t;
        for (int k = 0; k <= n; k++)
          if (u[k]) {
            t.push_back(e[k]);
            if (got[k]) KS.add(e[k].v);
          }
        vector<V> more = {z[i].a, z[i].b, z[j].a, z[j].b, z[l].a, z[l].b};
        nmr++;
        auto cs = minrank(KS, t, f, 2, TR, more);
        for (auto &q : cs) {
          S y = t;
          y.push_back({q.a, q.b, q.a * q.b});
          Ctx c2;
          c2.build(y);
          if (!c2.bad && clos(c2, nullptr, K2)) {
            z = y;
            return true;
          }
        }
        rst();
      }
    }
  return false;
}
// neutral: remove two, add p1 and one solved
void rm2n(const S &z, const Pr &p1, vector<S> &outv, size_t maxo) {
  S e = z;
  e.push_back(p1);
  int n = z.size();
  Ctx cx;
  cx.build(e);
  if (cx.bad) return;
  static Kn K, K2;
  char got[128];
  char u[128];
  memset(u, 1, n + 1);
  vector<int> I(n), J;
  iota(I.begin(), I.end(), 0);
  shuffle(I.begin(), I.end(), rng);
  for (int ii = 0; ii < n && outv.size() < maxo; ii++)
    for (int jj = ii + 1; jj < n && outv.size() < maxo; jj++) {
      int i = I[ii], j = I[jj];
      u[i] = u[j] = 0;
      auto rst = [&] { u[i] = u[j] = 1; };
      bool ok = clos(cx, u, K, got);
      if (ok) {
        S t;
        for (int k = 0; k <= n; k++)
          if (u[k]) t.push_back(e[k]);
        outv.push_back(t);
        rst();
        continue;
      }
      if (!got[n]) {
        rst();
        continue;
      }
      int g = 0;
      bool have = false;
      for (int k = 0; k < n && !have; k++)
        if (u[k] && !got[k]) {
          if (!K.in(cx.a[k]) && clos(cx, u, K2, nullptr, &cx.a[k])) {
            g = 2 * k;
            have = true;
          } else if (!K.in(cx.b[k]) && clos(cx, u, K2, nullptr, &cx.b[k])) {
            g = 2 * k + 1;
            have = true;
          }
        }
      for (size_t k = 0; k < OUT.size() && !have; k++)
        if (!K.in(cx.out[k]) && clos(cx, u, K2, nullptr, &cx.out[k])) {
          g = -1 - (int)k;
          have = true;
        }
      if (!have) {
        rst();
        continue;
      }
      // p1 must matter: without it f must not close
      u[n] = 0;
      V f = g >= 0 ? ((g & 1) ? e[g / 2].b : e[g / 2].a) : OUT[-1 - g];
      CV fc = cx.co(f);
      bool un = clos(cx, u, K2, nullptr, &fc);
      u[n] = 1;
      if (un) {
        rst();
        continue;
      }
      Span KS = SIN;
      S t;
      for (int k = 0; k <= n; k++)
        if (u[k]) {
          t.push_back(e[k]);
          if (got[k]) KS.add(e[k].v);
        }
      // a fixed to each factor of the removed and of p1: linear solve for b
      vector<V> cand = {z[i].a, z[i].b, z[j].a, z[j].b, p1.a, p1.b};
      vector<V> ind;
      {
        Span si;
        si.n = 0;
        for (auto &x : IN)
          if (si.add(x)) ind.push_back(x);
        for (int k = 0; k <= n; k++)
          if (u[k] && got[k] && si.add(e[k].v)) ind.push_back(e[k].v);
      }
      V gf = f;
      KS.red(gf);
      for (auto &c : cand) {
        if (!KS.in(c)) continue;
        vector<V> rows, vals;
        vector<int> pv;
        for (auto &x : ind) {
          V y = c * x, val = x;
          KS.red(y);
          for (size_t r = 0; r < rows.size(); r++) {
            int q = y.x[pv[r]];
            if (q) {
              axpy(y.x, P - q, rows[r].x, N);
              axpy(val.x, P - q, vals[r].x, N);
            }
          }
          int p = firstnz(y);
          if (p < 0) continue;
          int iv = IV[y.x[p]];
          rows.push_back(sc(iv, y));
          vals.push_back(sc(iv, val));
          pv.push_back(p);
        }
        V y = gf, val;
        memset(val.x, 0, sizeof val.x);
        for (size_t r = 0; r < rows.size(); r++) {
          int q = y.x[pv[r]];
          if (q) {
            axpy(y.x, P - q, rows[r].x, N);
            axpy(val.x, q, vals[r].x, N);
          }
        }
        if (firstnz(y) >= 0) continue;
        Pr p;
        p.a = c;
        p.b = val;
        p.v = p.a * p.b;
        S t2 = t;
        t2.push_back(p);
        Ctx c2;
        c2.build(t2);
        if (!c2.bad && clos(c2, nullptr, K2)) {
          outv.push_back(t2);
          break;
        }
      }
      rst();
    }
}
int main(int c, char **v) {
  for (int i = 1; i < P; i++)
    for (int j = 1; j < P; j++)
      if (i * j % P == 1) IV[i] = j;
  ifstream fi(v[1]);
  u64 seed = atoll(v[2]);
  double secs = atof(v[3]);
  int T = c > 4 ? atoi(v[4]) : 120;
  int UX = c > 5 ? atoi(v[5]) : 80;
  string mode = c > 6 ? v[6] : "walk";
  int target = c > 7 ? atoi(v[7]) : 0;
  int PX = c > 8 ? atoi(v[8]) : 0;
  int FX = c > 10 ? atoi(v[10]) : 3;
  if (c > 11) WEFF = atoi(v[11]);
  long fpt = 0, fph = 0;
  unordered_set<u64> nearm;
  long n3c = 0;
  if (c > 9) TR = atoi(v[9]);
  wM = 100;
  wS = 100;
  wR = 0;
  if (getenv("WM")) wM = atoi(getenv("WM"));
  if (getenv("WS")) wS = atoi(getenv("WS"));
  if (getenv("WR")) wR = atoi(getenv("WR"));
  int SL = 0;
  int NXP = c > 16 ? atoi(v[16]) : 10;
  long nxc = 0, nxh = 0, ngl = 0;
  if (c > 12) wM = atoi(v[12]);
  if (c > 13) wS = atoi(v[13]);
  if (c > 14) wR = atoi(v[14]);
  if (c > 15) SL = atoi(v[15]);
  for (int k : {1, 2, 4, 3}) {
    CO2[n2++] = ci(k);
    CO2[n2++] = ci(-k);
    if (k > 1) {
      CO2[n2++] = fr(1, k);
      CO2[n2++] = fr(-1, k);
    }
  }
  for (int k : {1, 2}) {
    CO3[n3++] = ci(k);
    CO3[n3++] = ci(-k);
    if (k > 1) {
      CO3[n3++] = fr(1, k);
      CO3[n3++] = fr(-1, k);
    }
  }
  string ty, nm;
  WV lastw;
  auto rd = [&]() {
    V x;
    for (int i = 0; i < NW; i++) {
      int t;
      fi >> t;
      lastw.x[i] = t;
      if (i < N) x.x[i] = t;
    }
    return x;
  };
  int pN, pP;
  fi >> ty >> pP >> pN;
  if (ty != "F3" || pP != P || pN != NW) {
    fprintf(stderr, "format\n");
    return 1;
  }
  SIN.n = 0;
  while (fi >> ty) {
    if (ty == "IN" || ty == "WIN") {
      fi >> nm;
      INn.push_back(nm);
      INw.push_back(ty == "WIN");
      IN.push_back(rd());
      WIN.push_back(lastw);
      SIN.add(IN.back());
    } else if (ty == "OUT" || ty == "WOUT") {
      fi >> nm;
      OUTn.push_back(nm);
      OUTw.push_back(ty == "WOUT");
      OUT.push_back(rd());
    } else if (ty == "PR") {
      Pr p;
      p.a = rd();
      p.b = rd();
      p.v = p.a * p.b;
      BASE.push_back(p);
    } else if (ty == "HINT") {
      MORE.push_back(rd());
    }
  }
  static Kn K;
  {
    Ctx cl;
    cl.build(BASE);
    bool ok = clos(cl, nullptr, K);
    fprintf(stderr, "%s base %zu ok %d dim %d bad %d\n", v[1], BASE.size(), ok, cl.B.nb, cl.bad);
    if (!ok) {
      for (size_t i = 0; i < OUT.size(); i++)
        if (!K.in(cl.out[i])) fprintf(stderr, "missing %s\n", OUTn[i].c_str());
      return 1;
    }
  }
  rng.seed(seed * 7919 + 17);
  S cur = BASE;
  prune(cur);
  sortS(cur);
  int ns, nr;
  int bc = cost(cur, &ns, &nr);
  size_t bestn = cur.size();
  printf("start n %zu S %d R %d cost %d\n", cur.size(), ns, nr, bc);
  fflush(stdout);
  if (mode == "print") {
    print(cur, stdout);
    return 0;
  }
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  struct St {
    S s;
    int d;
    int x;
    int c;
  };
  vector<St> Q;
  unordered_map<u64, int> seen;
  long exps = 0, cand = 0, trials = 0;
  double lastp = 0;
  auto report = [&](const S &z) {
    int a, b;
    S y = z;
    int cc = cost(y, &a, &b);
    printf("BEST n %zu S %d R %d cost %d t=%.0f\n", y.size(), a, b, cc, el());
    print(y, stdout);
  };
  // returns true if the best cost fell
  auto addst = [&](S y, int d) {
    int cy = cost(y);
    if (cy > bc + SL) return false;
    u64 h = hashK(y);
    auto it = seen.find(h);
    if (it != seen.end() && it->second <= cy) return false;
    bool fresh = it == seen.end();
    seen[h] = cy;
    cand++;
    sortS(y);
    if (fresh) {
      S z = y;
      int g = 0;
      while (g++ < 4 && (merge(z) || rm2(z))) {
        prune(z);
        sortS(z);
        int cz = cost(z);
        if (cz < cy) {
          y = z;
          cy = cz;
          u64 h2 = hashK(y);
          auto i2 = seen.find(h2);
          if (i2 == seen.end() || i2->second > cy) seen[h2] = cy;
        }
      }
    }
    if (cy < bc || (cy == bc && y.size() < bestn)) {
      bc = cy;
      bestn = y.size();
      report(y);
      vector<St> k;
      for (auto &q : Q)
        if (q.c <= bc + SL) k.push_back(q);
      Q.swap(k);
      Q.push_back({y, 0, 0, cy});
      return true;
    }
    Q.push_back({y, d, 0, cy});
    return false;
  };
  {
    S z = cur;
    addst(z, 0);
    if (Q.empty()) Q.push_back({cur, 0, 0, bc});
  }
  while (el() < secs) {
    if (el() - lastp > 300) {
      lastp = el();
      fprintf(stderr, "[%s %lu] t=%.0f exps %ld cand %ld trials %ld mr %ld Q %zu bc %d\n", v[1], seed, el(), exps, cand, trials, nmr,
              Q.size(), bc);
      fflush(stderr);
    }
    size_t bi = R(Q.size());
    auto val = [&](size_t j) { return Q[j].d * 2 + Q[j].x + (Q[j].c - bc) * 6 / (wM ? wM : 1); };
    for (int k = 0; k < 6; k++) {
      size_t j = R(Q.size());
      if (val(j) < val(bi)) bi = j;
    }
    Q[bi].x++;
    St st = Q[bi];
    S s = st.s;
    size_t n = s.size();
    exps++;
    int cs0 = st.c;
    Span KS = SIN;
    for (auto &p : s) KS.add(p.v);
    vector<V> U = natpool(KS, s, &MORE);
    int nu = U.size();
    unordered_set<u64> hu;
    for (auto &x : U) hu.insert(hv(norm(x)));
    {
      vector<V> ex;
      vector<u64> ha(n), hb(n);
      for (size_t i = 0; i < n; i++) {
        ha[i] = hv(norm(s[i].a));
        hb[i] = hv(norm(s[i].b));
      }
      auto put = [&](const V &x) {
        if (firstnz(x) < 0) return;
        ex.push_back(x);
      };
      for (size_t i = 0; i < n; i++)
        for (size_t j = i + 1; j < n; j++) {
          bool sh = false;
          V oi, oj;
          if (ha[i] == ha[j]) {
            sh = true;
            oi = s[i].b;
            oj = s[j].b;
          } else if (ha[i] == hb[j]) {
            sh = true;
            oi = s[i].b;
            oj = s[j].a;
          } else if (hb[i] == ha[j]) {
            sh = true;
            oi = s[i].a;
            oj = s[j].b;
          } else if (hb[i] == hb[j]) {
            sh = true;
            oi = s[i].a;
            oj = s[j].a;
          }
          if (!sh) continue;
          for (int k : {1, P - 1}) {
            put(oi + sc(k, oj));
            put(s[i].v + sc(k, s[j].v));
          }
        }
      // differences of natural vectors that stand in one factor: input pairs
      for (int t = 0; t < 40; t++) {
        const V &x = IN[R(IN.size())], &y = IN[R(IN.size())];
        put(x + sc(R(2) ? 1 : P - 1, y));
      }
      shuffle(ex.begin(), ex.end(), rng);
      int lim = UX;
      for (auto &x : ex) {
        if (lim <= 0) break;
        if (hu.insert(hv(norm(x))).second) {
          U.push_back(x);
          lim--;
        }
      }
    }
    int guard = 0, want = min((int)U.size() + UX / 3, 260);
    while ((int)U.size() < want && guard++ < 2000) {
      V x = U[R(nu)] + sc(R(3) ? (R(2) ? 1 : P - 1) : CO3[R(n3)], U[R(nu)]);
      if (R(4) == 0) x = x + sc(R(2) ? 1 : P - 1, U[R(nu)]);
      if (firstnz(x) < 0) continue;
      if (hu.insert(hv(norm(x))).second) U.push_back(x);
    }
    nu = U.size();
    unordered_map<u64, vector<pair<int, int>>> H;
    vector<pair<int, int>> freel, freesq;
    H.reserve(nu * nu / 2);
    for (int i = 0; i < nu; i++)
      for (int j = i; j < nu; j++) {
        V z = U[i] * U[j];
        KS.red(z);
        int p = firstnz(z);
        if (p < 0) {
          freel.push_back({i, j});
          if (i == j) freesq.push_back({i, j});
          continue;
        }
        z = sc(IV[z.x[p]], z);
        H[hv(z)].push_back({i, j});
      }
    vector<vector<pair<int, int>>> C;
    for (auto &h : H)
      if (h.second.size() > 1) C.push_back(h.second);
    vector<int> wt;
    for (int i = 0; i < (int)C.size(); i++)
      for (int k = 0; k < (int)min<size_t>(C[i].size(), 8); k++) wt.push_back(i);
    auto mk = [&](pair<int, int> q) {
      Pr p;
      p.a = U[q.first];
      p.b = U[q.second];
      p.v = p.a * p.b;
      return p;
    };
    for (int t = 0; t < T && el() < secs; t++) {
      trials++;
      S z = s;
      int nc = (t % 5 == 0 || wt.empty()) ? 0 : 1 + (R(3) == 0) + (R(8) == 0);
      for (int q = 0; q < nc; q++) {
        auto &cc = C[wt[R(wt.size())]];
        for (size_t k = 0; k < 3; k++) z.push_back(mk(cc[R(cc.size())]));
      }
      int nf = nc ? 3 : 10;
      for (int k = 0; k < nf && !freel.empty(); k++) z.push_back(mk(freel[R(freel.size())]));
      if (wS < wM)
        for (int k = 0; k < 3 && !freesq.empty(); k++) z.push_back(mk(freesq[R(freesq.size())]));
      Ctx cx;
      cx.build(z);
      if (cx.bad) continue;
      int m = z.size();
      char u[128];
      memset(u, 1, m);
      vector<int> o;
      for (int i = 0; i < (int)n; i++) o.push_back(i);
      shuffle(o.begin(), o.end(), rng);
      vector<int> o2;
      for (int i = n; i < m; i++) o2.push_back(i);
      shuffle(o2.begin(), o2.end(), rng);
      for (int x : o2) o.push_back(x);
      if (wS < wM && R(2)) stable_sort(o.begin(), o.end(), [&](int a, int b) { return (int)isq(z[a]) < (int)isq(z[b]); });
      for (int i : o) {
        u[i] = 0;
        if (!clos(cx, u, K)) u[i] = 1;
      }
      S y;
      for (int i = 0; i < m; i++)
        if (u[i]) y.push_back(z[i]);
      bool fimp = false;
      for (int q = 0; q < FX; q++) {
        int w = R(2 * m + cx.out.size());
        const CV &fc = w < m ? cx.a[w] : w < 2 * m ? cx.b[w - m] : cx.out[w - 2 * m];
        if (!(fc.m & ~cx.inm)) continue;
        V f = w < m ? z[w].a : w < 2 * m ? z[w - m].b : OUT[w - 2 * m];
        char u2[128];
        memset(u2, 1, m);
        int cnt = m;
        vector<int> oo(m);
        iota(oo.begin(), oo.end(), 0);
        shuffle(oo.begin(), oo.end(), rng);
        if (R(3)) stable_sort(oo.begin(), oo.end(), [&](int a, int b) { return (a < (int)n) > (b < (int)n); });
        fpt++;
        for (int i : oo) {
          u2[i] = 0;
          if (clos(cx, u2, K, nullptr, &fc))
            cnt--;
          else
            u2[i] = 1;
        }
        S t2;
        for (int i = 0; i < m; i++)
          if (u2[i]) t2.push_back(z[i]);
        if (cost(t2) + wS >= bc) continue;
        char got[128];
        if (clos(cx, u2, K, got)) {
          if (addst(t2, 0)) {
            fimp = true;
            break;
          }
          continue;
        }
        fph++;
        Span KA = SIN;
        vector<V> more;
        for (int i = 0; i < m; i++)
          if (u2[i]) {
            if (got[i]) KA.add(z[i].v);
          } else {
            more.push_back(z[i].a);
            more.push_back(z[i].b);
          }
        if (KA.in(f)) continue;
        u64 key = hv(norm(f)) * 31 + hashK(t2);
        if (!nearm.insert(key).second) continue;
        vector<Cand> cs;
        if (WEFF) {
          fbuild(z);
          char g2[128];
          int q2 = 0;
          for (int i = 0; i < m; i++)
            if (u2[i]) g2[q2++] = got[i];
          wsolve(t2, g2, f, cs);
        }
        nmr++;
        auto c2s = minrank(KA, t2, f, 3, TR, more);
        for (auto &x : c2s) cs.push_back(x);
        for (auto &qq : cs) {
          S x = t2;
          x.push_back({qq.a, qq.b, qq.a * qq.b});
          Ctx c2;
          c2.build(x);
          if (!c2.bad && clos(c2, nullptr, K)) {
            prune(x);
            if (addst(x, st.d + 1)) {
              fimp = true;
              break;
            }
          }
        }
        if (fimp) break;
      }
      if (fimp) break;
      if (cost(y) <= bc + SL && addst(y, st.d + 1)) break;
    }
    if (NXP) { // good list: two removed, one vector free closes
      struct Gd {
        int i, j, g;
      };
      vector<Gd> G;
      Ctx cx;
      cx.build(s);
      static Kn K2;
      char got[128];
      char u[128];
      memset(u, 1, 128);
      if (!cx.bad)
        for (int i = 0; i < (int)n; i++)
          for (int j = i + 1; j < (int)n; j++) {
            u[i] = u[j] = 0;
            bool ok = clos(cx, u, K, got);
            if (!ok) {
              for (int k = 0; k < (int)n; k++)
                if (u[k] && !got[k]) {
                  if (!K.in(cx.a[k]) && clos(cx, u, K2, nullptr, &cx.a[k])) {
                    G.push_back({i, j, 2 * k});
                    break;
                  }
                  if (!K.in(cx.b[k]) && clos(cx, u, K2, nullptr, &cx.b[k])) {
                    G.push_back({i, j, 2 * k + 1});
                    break;
                  }
                }
              if (G.empty() || G.back().i != i || G.back().j != j)
                for (size_t k = 0; k < OUT.size(); k++)
                  if (!K.in(cx.out[k]) && clos(cx, u, K2, nullptr, &cx.out[k])) {
                    G.push_back({i, j, -1 - (int)k});
                    break;
                  }
            }
            u[i] = u[j] = 1;
          }
      ngl += G.size();
      bool im = false;
      for (int q = 0; q < NXP && !G.empty() && el() < secs && !im; q++) {
        nxc++;
        auto gd = G[R(G.size())];
        u[gd.i] = u[gd.j] = 0;
        clos(cx, u, K, got);
        u[gd.i] = u[gd.j] = 1;
        Span KR = SIN;
        vector<V> ind;
        {
          Span si;
          si.n = 0;
          for (auto &x : IN)
            if (si.add(x)) ind.push_back(x);
          for (int k = 0; k < (int)n; k++)
            if (k != gd.i && k != gd.j && got[k]) {
              KR.add(s[k].v);
              if (si.add(s[k].v)) ind.push_back(s[k].v);
            }
        }
        V f = gd.g >= 0 ? ((gd.g & 1) ? s[gd.g / 2].b : s[gd.g / 2].a) : OUT[-1 - gd.g];
        vector<V> as;
        for (const V *x : {&s[gd.i].a, &s[gd.i].b, &s[gd.j].a, &s[gd.j].b})
          if (KR.in(*x)) as.push_back(*x);
        if (as.empty()) continue;
        V a = as[R(as.size())];
        // W = K + a K
        static V wr[140];
        static int wp[140];
        int wn = 0;
        auto wred = [&](V &v) {
          for (int k = 0; k < wn; k++) {
            int c = v.x[wp[k]];
            if (c) axpy(v.x, P - c, wr[k].x, N);
          }
        };
        auto wadd = [&](V v) {
          wred(v);
          int p = firstnz(v);
          if (p < 0) return;
          wr[wn] = sc(IV[v.x[p]], v);
          wp[wn] = p;
          wn++;
        };
        for (auto &x : ind) wadd(x);
        for (auto &x : ind) wadd(a * x);
        if (N - wn < 12) continue;
        V rf = f;
        wred(rf);
        int pf = firstnz(rf);
        if (pf < 0) continue;
        rf = sc(IV[rf.x[pf]], rf);
        vector<int> ui;
        for (int k = 0; k < nu; k++)
          if (KR.in(U[k])) ui.push_back(k);
        vector<pair<int, int>> hits;
        for (size_t x = 0; x < ui.size(); x++)
          for (size_t y = x; y < ui.size(); y++) {
            V z = U[ui[x]] * U[ui[y]];
            wred(z);
            int p = firstnz(z);
            if (p != pf) continue;
            z = sc(IV[z.x[p]], z);
            if (z == rf) hits.push_back({ui[x], ui[y]});
          }
        if (hits.empty()) continue;
        nxh++;
        shuffle(hits.begin(), hits.end(), rng);
        for (size_t hI = 0; hI < hits.size() && hI < 4 && !im; hI++) {
          Pr p1 = mk(hits[hI]);
          S t;
          for (int k = 0; k < (int)n; k++)
            if (k != gd.i && k != gd.j) t.push_back(s[k]);
          t.push_back(p1);
          Span KS = KR;
          KS.add(p1.v);
          vector<V> rows, vals;
          vector<int> pv;
          vector<V> in2 = ind;
          in2.push_back(p1.v);
          V gf = f;
          KS.red(gf);
          for (auto &x : in2) {
            V y = a * x, val = x;
            KS.red(y);
            for (size_t r = 0; r < rows.size(); r++) {
              int c = y.x[pv[r]];
              if (c) {
                axpy(y.x, P - c, rows[r].x, N);
                axpy(val.x, P - c, vals[r].x, N);
              }
            }
            int p = firstnz(y);
            if (p < 0) continue;
            int iv = IV[y.x[p]];
            rows.push_back(sc(iv, y));
            vals.push_back(sc(iv, val));
            pv.push_back(p);
          }
          V y = gf, val;
          memset(val.x, 0, sizeof val.x);
          for (size_t r = 0; r < rows.size(); r++) {
            int c = y.x[pv[r]];
            if (c) {
              axpy(y.x, P - c, rows[r].x, N);
              axpy(val.x, c, vals[r].x, N);
            }
          }
          if (firstnz(y) >= 0) continue;
          Pr p2;
          p2.a = a;
          p2.b = val;
          p2.v = a * val;
          t.push_back(p2);
          Ctx c2;
          c2.build(t);
          if (c2.bad || !clos(c2, nullptr, K2)) continue;
          prune(t);
          if (cost(t) <= bc + SL && addst(t, st.d + 1)) im = true;
        }
      }
    }
    for (int q = 0; q < PX && el() < secs && !C.empty(); q++) {
      pair<int, int> pq;
      if (R(2)) {
        auto &cc = C[wt[R(wt.size())]];
        pq = cc[R(cc.size())];
      } else {
        pq = {(int)R(nu), (int)R(nu)};
        V t = U[pq.first] * U[pq.second];
        if (KS.in(t)) continue;
      }
      S z = s;
      n3c++;
      if (rm3(z, mk(pq), [&] { return el() > secs; })) {
        prune(z);
        if (addst(z, 0)) break;
      }
    }
    if (Q.size() > 100000) { Q.resize(50000); }
  }
  fprintf(stderr, "flips %ld hits %ld gl %ld ", nxc, nxh, ngl);
  fprintf(stderr, "wide try %ld dead %ld nosol %ld found %ld t %.1f rm3 %ld f %ld near %ld ", wd_try, wd_dead, wd_nosol, wd_found, wd_t,
          n3c, fpt, fph);
  fprintf(stderr, "END [%s %lu] exps %ld cand %ld trials %ld mr %ld good %ld Q %zu bc %d n %zu\n", v[1], seed, exps, cand, trials, nmr,
          ngood, Q.size(), bc, bestn);
}
