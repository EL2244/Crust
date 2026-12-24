// plain_verifier.cpp: a scalar verifier for the two-child node that shares no code with the node prover; weights are
// built by definition and folded.  plain_verifier layers proof.bin..; TERMINAL=1 reads the terminal form
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vector>
using namespace std;
typedef unsigned __int128 K;
typedef uint64_t u64;
typedef uint32_t u32;
typedef vector<K> V;
static K cl(u64 a, u64 b) { return (K)_mm_clmulepi64_si128(_mm_set_epi64x(0, a), _mm_set_epi64x(0, b), 0); }
static K mul(K a, K b) {
  K l = cl(a, b), h = cl(a >> 64, b >> 64), m = cl(a, b >> 64) ^ cl(a >> 64, b);
  l ^= m << 64;
  h ^= m >> 64;
  K t = cl(h >> 64, 0x87);
  l ^= t << 64;
  h ^= t >> 64;
  return l ^ cl(h, 0x87);
}
static K pw(K a, K e) {
  K r = 1;
  for (; e; e >>= 1, a = mul(a, a))
    if (e & 1) r = mul(r, a);
  return r;
}
static K inv(K a) { return pw(a, ~(K)0 - 1); }
struct Lin {
  K a[128], b[128];
  int pv[128], n = 0;
  void add(K x, K y) {
    for (int i = 0; i < n; i++)
      if (x >> pv[i] & 1) x ^= a[i], y ^= b[i];
    if (!x) return;
    int p = 0;
    while (!(x >> p & 1)) p++;
    a[n] = x;
    b[n] = y;
    pv[n++] = p;
  }
  K sol(K x) {
    K y = 0;
    for (int i = 0; i < n; i++)
      if (x >> pv[i] & 1) x ^= a[i], y ^= b[i];
    if (x) abort();
    return y;
  }
};
static K v_[128], BAS[128], EPS[128];
static Lin TOB;
static int NL, D;
static K w(u32 a) {
  K r = 0;
  for (int i = 0; a; i++, a >>= 1)
    if (a & 1) r ^= v_[i];
  return r;
}
static K bits(K x) { return TOB.sol(x); }
static V sv(K t, int n) {
  V s(n);
  for (auto &x : s) x = t, t ^= mul(t, t);
  return s;
}
static V mono(const K *z, int n) {
  V m(1 << n);
  m[0] = 1;
  for (int b = 0; b < n; b++)
    for (int i = 0; i < 1 << b; i++) m[i | 1 << b] = mul(m[i], z[b]);
  return m;
}
static V X(K t, int n) {
  V s = sv(t, n);
  return mono(s.data(), n);
}
static V lagV(const K *s, int k) {
  V L(1 << k);
  for (int a = 0; a < 1 << k; a++) {
    K p = 1;
    for (int b = 0; b < k; b++) p = mul(p, s[b] ^ w(a >> b) ^ 1);
    L[a] = p;
  }
  return L;
}
static K lagdef(int n, int a, K t) {
  K p = 1, d = 1;
  for (int b = 0; b < n; b++)
    if (b != a) p = mul(p, t ^ w(b)), d = mul(d, w(a) ^ w(b));
  return mul(p, inv(d));
}
static vector<V> lt(int n) {
  vector<V> T(n, V(128));
  for (int a = 0; a < n; a++)
    for (int x = 0; x < 128; x++) T[a][x] = x < n ? x == a : lagdef(n, a, w(x));
  return T;
}
static V lagN(const vector<V> &T, const V &L7) {
  V r;
  for (auto &t : T) {
    K s = 0;
    for (int x = 0; x < 128; x++)
      if (t[x]) s ^= mul(t[x], L7[x]);
    r.push_back(s);
  }
  return r;
}
static u64 RC[24];
static int RO[5][5];
template <class T, class A, class O> static void perm(T (*S)[5][64], A andn, O one) {
  T B[5][5][64];
  for (int r = 0; r <= NL; r++) {
    T C[5][64];
    for (int x = 0; x < 5; x++)
      for (int z = 0; z < 64; z++) C[x][z] = S[x][0][z] ^ S[x][1][z] ^ S[x][2][z] ^ S[x][3][z] ^ S[x][4][z];
    for (int x = 0; x < 5; x++)
      for (int y = 0; y < 5; y++)
        for (int z = 0; z < 64; z++)
          B[y][(2 * x + 3 * y) % 5][(z + RO[x][y]) & 63] =
              S[x][y][z] ^ C[(x + 4) % 5][z] ^ C[(x + 1) % 5][(z + 63) & 63];
    if (r == NL) {
      memcpy(S, B, sizeof B);
      return;
    }
    for (int x = 0; x < 5; x++)
      for (int y = 0; y < 5; y++)
        for (int z = 0; z < 64; z++) S[x][y][z] = B[x][y][z] ^ andn(B[(x + 1) % 5][y][z] ^ one, B[(x + 2) % 5][y][z]);
    for (int z = 0; z < 64; z++)
      if (RC[12 + r] >> z & 1) S[0][0][z] ^= one;
  }
}
template <class T, class A> static void F(const T *in, K *y, A andn, u32 *low) {
  static T S[5][5][64];
  memset(S, 0, sizeof S);
  auto at = [&](int i) -> T & { return S[i / 64 % 5][i / 320][i & 63]; };
  for (int i = 0; i < 1312; i++) at(i) = in[i];
  for (int i = 0; i < 5; i++) at(1312 + i) = 1;
  at(1343) = 1;
  perm(S, andn, (T)1);
  for (int j = 0; j < 8; j++) {
    K s = 0;
    for (int l = 0; l < 4; l++)
      for (int u = 0; u < 32; u++) {
        T b = at(64 * (4 * (j / 2) + l) + 32 * (j & 1) + u);
        if (sizeof(T) == 1) {
          if (b) s ^= EPS[32 * l + u];
        } else
          s ^= mul(b, EPS[32 * l + u]);
        if (low && j == 7 && !l) *low |= (u32)b << u;
      }
    y[j] = s;
  }
}
static int ncall;
static u32 H(u32 tag, const K *x, K *y) {
  unsigned char b[1312];
  for (int j = 0; j < 10; j++) {
    K t = bits(x[j]);
    for (int c = 0; c < 128; c++) b[128 * j + c] = t >> c & 1;
  }
  for (int c = 0; c < 32; c++) b[1280 + c] = tag >> c & 1;
  u32 lo = 0;
  F(b, y, [](unsigned char p, unsigned char q) { return p & q; }, &lo);
  ncall++;
  return lo;
}
struct E {
  u32 cl, r, s, p;
  K k;
};
static u32 mkp[8], ppp[2];
static bool wide(int g) { return g == 22 || g == 23 || g >= 25; }
static int thx(int i) {
  int c = i / 4, k = i % 4 + 1;
  return k == 3 ? 16 << c : k + 64 * c;
}
static vector<E> en;
static vector<u32> pos;
struct C {
  u32 y[8];
  vector<u32> f;
};
static vector<C> ce;
static u32 Yp[2][8], Zp[3][32], Tp[5][56], vp[4], pub[11];
static K ivk[2];
enum { n1 = 112, G = 25, R2 = 28, kd = 7168, k0 = 7232, k1 = 452 };
static vector<V> T1, T2, T5;
static int kq1, cP1, kq2, cP2, cT;
static V AW(const K *T) {
  K mu = T[0], m2 = mul(mu, mu), m3 = mul(m2, mu);
  V nu = mono(T + 1, 16), om = mono(T + 6, 8), a = lagV(T + 17, 8), b = lagV(T + 25, 7), th = mono(T + 32, 7),
    L = lagN(T1, lagV(T + 17, 7)), L2 = lagN(T2, b), L5 = lagN(T5, b), A(1 << 17, 0), La(1 << 15);
  for (int s = 0; s < 1 << 15; s++) La[s] = mul(a[s & 255], b[s >> 8]);
  for (auto &e : en) A[e.p] ^= mul(mul(mul(nu[e.r], e.k), La[e.s]), e.cl ? th[thx(e.cl - 1)] : 1);
  for (size_t s = 0; s < pos.size(); s++)
    if (~pos[s]) A[pos[s]] ^= mul(mu, La[s]);
  for (int i = 0; i < 8; i++) A[mkp[i]] ^= th[thx(i)];
  A[ppp[0]] ^= 1;
  A[ppp[1]] ^= T[16];
  for (int g = 0; g < G; g++)
    for (int r = 0; r < n1; r++) {
      C &c = ce[r + n1 * g];
      for (int j = 0; j < (wide(g) ? 8 : 2); j++) A[c.y[j]] ^= mul(m2, mul(L[r], om[8 * g + j]));
      K q = mul(m3, mul(L[r], L2[g]));
      for (size_t i = 0; i < c.f.size(); i += 2) A[c.f[i + 1]] ^= mul(q, th[c.f[i]]);
    }
  for (int c = 0; c < 2; c++)
    for (int j = 0; j < 8; j++) A[Yp[c][j]] ^= mul(m2, om[8 * (G + c) + j]);
  for (int c = 0; c < 3; c++)
    for (int i = 0; i < 32; i++) A[Zp[c][i]] ^= mul(m3, mul(th[i], L2[G + c]));
  for (int n = 0; n < 5; n++)
    for (int i = 0; i < 56; i++) A[Tp[n][i]] ^= mul(m3, mul(th[32 + i], L5[n]));
  for (int i = 0; i < 11; i++) A[pub[i]] ^= mul(m3, th[88 + i]);
  for (int n = 0; n < 4; n++) A[vp[n]] ^= mul(m3, th[99 + n]);
  return A;
}
static V pf;
static size_t ip;
static K st[2], y[8];
static V pend;
static u32 num;
static int bad, drop = -1, TM;
static V got[4];
static K rd() {
  if (ip >= pf.size()) {
    bad |= 1;
    return 0;
  }
  return pf[ip++];
}
static K ms() {
  K x = rd();
  pend.push_back(x);
  return x;
}
static V ms(int n) {
  V r(n);
  for (auto &x : r) x = ms();
  return r;
}
static u32 link(size_t i, int n, int last) {
  K x[10] = {};
  for (int j = 0; j < n; j++) x[j] = pend[i + j];
  if (last) x[7] = rd();
  x[8] = st[0];
  x[9] = st[1];
  u32 lo = H(0x80000000u | TM << 26 | num++, x, y);
  st[0] = y[0];
  st[1] = y[1];
  return lo;
}
static void flush() {
  for (size_t i = 0; i < pend.size(); i += 8) link(i, min((size_t)8, pend.size() - i), 0);
  pend.clear();
}
static V coin(int g) {
  size_t i = 0;
  for (; pend.size() - i >= 8; i += 8) link(i, 8, 0);
  u32 lo = link(i, pend.size() - i, 1);
  pend.clear();
  if (lo & ((1u << g) - 1)) bad |= 2;
  return V(y + 2, y + 7);
}
struct Pin {
  K e, al;
  bool has;
};
static void folds(K &v, vector<Pin> &p, int nb, int cb, K *z, vector<V> &A) {
  for (int b = nb - 1; b >= 0; b--) {
    K h0 = ms(), h2 = ms();
    if (!p.back().has) p.back().al = ms(), p.back().has = 1;
    V d = ms(p.size()), c = coin(14);
    z[b] = c[0];
    v = h0 ^ mul(v, c[0]) ^ mul(h2, mul(c[0], c[0]));
    for (size_t i = 0; i < p.size(); i++) p[i].al ^= mul(c[0] ^ sv(p[i].e, 20)[cb + b], d[i]);
    if (b) p.push_back({c[1], 0, 0});
    for (int r = 0; r < 1 << b; r++)
      for (size_t k = 0; k < A[r].size(); k++) A[r][k] = mul(c[0], A[r][k]) ^ A[r + (1 << b)][k];
  }
}
static V open(int code, int rows, int lev, int str, int top, const int *dg, const K *tp) {
  V col(rows);
  for (auto &x : col) x = rd();
  int nb = rows <= 10 ? 1 : rows / 8;
  K d[8];
  auto tag = [&](int c, int from) {
    u32 t = 0xc0000000u | (code + c) << 25 | str << 19 | top << 18;
    for (int l = from; l < lev; l++) t |= dg[l] << 3 * l;
    return t;
  };
  for (int k = 0; k < nb; k++) {
    K x[10] = {};
    for (int j = 0; j < 8; j++) x[j] = col[8 * k + j];
    if (k)
      x[8] = d[0], x[9] = d[1];
    else if (rows <= 10)
      x[8] = col[8], x[9] = rows > 9 ? col[9] : 0;
    H(tag(k, 0), x, d);
  }
  for (int l = 0; l < lev; l++) {
    K x[10];
    for (int i = 0; i < 5; i++)
      for (int h = 0; h < 2; h++) x[2 * i + h] = i == dg[l] ? d[h] : rd();
    H(tag(nb + l, l + 1), x, d);
  }
  if (d[0] != tp[0] || d[1] != tp[1]) bad |= 4;
  return col;
}
static V openb(int tr, int rows, int ib, u32 i, int lastq, const K *root) {
  V col(rows);
  for (auto &x : col) x = rd();
  int nb = rows <= 10 ? 1 : rows / 8;
  K d[8];
  for (int k = 0; k < nb; k++) {
    K x[10] = {};
    for (int j = 0; j < 8; j++) x[j] = col[8 * k + j];
    if (k)
      x[8] = d[0], x[9] = d[1];
    else if (rows <= 10)
      x[8] = col[8], x[9] = rows > 9 ? col[9] : 0;
    H(0xa4000000u | tr << 27 | k << 24 | i, x, d);
  }
  for (int l = 0; l < ib; l++) {
    K x[10] = {};
    int e = 2 * (i >> l & 1);
    x[e] = d[0];
    x[e + 1] = d[1];
    x[2 - e] = rd();
    x[3 - e] = rd();
    H(0xa0000000u | tr << 27 | (1u << 23 | i) >> (l + 1), x, d);
  }
  V &g = got[tr];
  g.push_back(d[0]);
  g.push_back(d[1]);
  if (lastq) {
    g.resize((g.size() + 7) & ~7, 0);
    K x[10] = {};
    for (size_t k = 0; k < g.size(); k += 8) {
      memcpy(x, &g[k], 128);
      H(0x94001000u | tr << 8 | k / 8, x, d);
      x[8] = d[0];
      x[9] = d[1];
    }
    if (d[0] != root[0] || d[1] != root[1]) bad |= 4;
    g.clear();
  }
  return col;
}
static u32 take(const V &c, int from, int n) {
  u32 r = 0;
  for (int i = 0; i < n; i++) r |= (u32)(bits(c[(from + i) >> 7]) >> ((from + i) & 127) & 1) << i;
  return r;
}
static int verify() {
  ip = 0;
  num = 0;
  bad = 0;
  ncall = 0;
  pend.clear();
  st[0] = ivk[0];
  st[1] = ivk[1];
  K T[56], *nu = T + 1;
  V x = ms(8), t0 = ms(TM ? 2 : 70);
  if (!TM) flush();
  ms(2);
  for (int r = 0; r < 3; r++) {
    V c = coin(15);
    for (int i = 0; i < 5; i++) nu[5 * r + i] = mul(c[i], c[i]);
  }
  nu[15] = mul(nu[0], nu[0]);
  V t1 = ms(TM ? 2 : 70), xi = coin(0), alp = ms(2);
  flush();
  K r1 = coin(19)[0];
  r1 = mul(r1, r1);
  V t2 = ms(TM ? 2 : 70), c = coin(4);
  vector<Pin> pn, pm;
  for (int i = 0; i < 5; i++) pn.push_back({c[i], ms(), 1});
  K r2 = coin(17)[0];
  r2 = mul(r2, r2);
  V pl(1280), dp(260, 0);
  for (int u = 0; u < 128; u++) {
    for (int j = 0; j < 10; j++) pl[10 * u + j] = rd();
    H(0x90000000u | TM << 26 | u, &pl[10 * u], y);
    dp[2 * u] = y[0];
    dp[2 * u + 1] = y[1];
  }
  for (int i = 0; i < 26; i++) {
    H(0x90000080u | TM << 26 | i, &dp[10 * i], y);
    pend.push_back(y[0]);
    pend.push_back(y[1]);
  }
  V zt = ms(32), Y = ms(8), To = ms(56);
  K vT = ms(), a = ms(), b = ms();
  V al = ms(8);
  c = coin(8);
  K mu[15], th[128], sg[128];
  mu[0] = th[0] = sg[0] = 1;
  for (int i = 1; i < 128; i++) {
    th[i] = mul(th[i - 1], c[1]);
    sg[i] = mul(sg[i - 1], c[2]);
    if (i < 15) mu[i] = mul(mu[i - 1], c[0]);
  }
  {
    V Z(1312, 0);
    for (int u = 0; u < 128; u++)
      for (int j = 0; j < 10; j++) {
        K t = bits(pl[10 * u + j]);
        for (int e = 0; e < 128; e++)
          if (t >> e & 1) Z[128 * j + e] ^= BAS[u];
      }
    for (int i = 0; i < 32; i++) Z[1280 + i] = zt[i];
    K f[8];
    F(Z.data(), f, mul, 0);
    if (memcmp(f, Y.data(), 128)) bad |= 8;
  }
  {
    V A = AW(To.data()), z = mono(&To[39], 17);
    K s = 0;
    for (int p = 0; p < 1 << 17; p++)
      if (A[p]) s ^= mul(A[p], z[~p & 131071]);
    if (s != vT) bad |= 16;
  }
  auto Phi = [&](K g) {
    K s = 0;
    for (int k = 0; k < 128; k++, g = mul(g, g)) s ^= mul(sg[k], g);
    return s;
  };
  T[0] = mu[1];
  V s1 = sv(r1, 8), s2 = sv(r2, 7);
  for (int i = 0; i < 8; i++) T[17 + i] = s1[i];
  for (int i = 0; i < 7; i++) T[25 + i] = s2[i], T[32 + i] = th[1 << i];
  V om = mono(nu + 5, 8);
  K rs[15] = {a, b};
  for (int i = 0; i < 32; i++) rs[3] ^= mul(th[i], zt[i]);
  for (int i = 0; i < 56; i++) rs[3] ^= mul(th[32 + i], To[i]);
  for (int i = 0; i < 11; i++) rs[3] ^= mul(th[88 + i], !i ? 1 : i < 3 ? ivk[i - 1] : x[i - 3]);
  for (int u = 0; u < 128; u++) {
    K p = Phi(BAS[u]);
    for (int j = 0; j < 10; j++) rs[4] ^= mul(p, mul(th[j], pl[10 * u + j]));
  }
  for (int g = 0; g < G + 2; g++) {
    K l = lagdef(32, g, r2);
    for (int j = 0; j < (wide(g) ? 8 : 2); j++) rs[5] ^= mul(l, mul(om[8 * g + j], Y[j]));
  }
  rs[8] = mul(a, b);
  rs[9] = vT;
  rs[10] = alp[0];
  rs[11] = alp[1];
  if (drop >= 0) mu[drop] = 0;
  K v = 0;
  for (int e = 0; e < 15; e++) v ^= mul(mu[e], rs[e]);
  for (int i = 0; i < 8; i++) v ^= mul(al[i], th[thx(i)]);
  vector<V> A(64, V(8192, 0));
  {
    V aw = AW(T);
    for (int p = 0; p < 1 << 17; p++) A[32 + (p & 15)][p >> 4] = aw[p];
    for (int i = 0; i < 8; i++) A[32 + i % 4][256 * (26 + i / 4)] ^= mul(al[i], i < 4 ? 1 : nu[15]);
  }
  for (int g = 0; g < G; g++) {
    K l2 = lagdef(R2, g, r2);
    for (int r = 0; r < n1; r++) {
      static V l1;
      if (!g && !r) l1.clear();
      if (!g) l1.push_back(lagdef(n1, r, r1));
      K p = mul(mu[4], Phi(mul(l1[r], l2)));
      for (int j = 0; j < 10; j++) A[32 + r / 16][j + 16 * (r % 16) + 256 * g] ^= mul(p, th[j]);
    }
  }
  for (int k = 0; k < 3; k++) {
    K l2 = lagdef(R2, G + k, r2);
    for (int u = 0; u < 128; u++) {
      K p = mul(mu[4], Phi(mul(BAS[u], l2)));
      for (int j = 0; j < 10; j++)
        A[32 + (k < 2 ? 0 : 7)][j + 16 * (u % 16) + 256 * (2 * (u / 16) + (k == 1))] ^= mul(p, th[j]);
    }
  }
  auto poly = [&](int r0, int R, int off, int len, K t, K c) {
    V xx = X(t, 18);
    for (int i = 0; i < len; i++) A[r0 + i % R][off + i / R] ^= mul(c, xx[i]);
  };
  auto one = [&](int r0, int R, int off, int i, K c) { A[r0 + i % R][off + i / R] ^= c; };
  K ZA = 1;
  for (int i = 0; i < n1; i++) ZA = mul(ZA, r1 ^ w(i));
  poly(0, 32, 0, 32 * kq1, r1, mul(mu[2], ZA));
  one(48, 8, 0, 31, mu[2]);
  for (int n = 0; n < 4; n++) poly(48, 8, cT, 256, w(n), mul(mu[3], th[99 + n]));
  poly(48, 8, 0, 8 * kq2, r2, mu[5]);
  one(0, 32, cP1, 255, mu[6]);
  poly(0, 32, cP1, 512, r1, mu[7]);
  one(48, 8, cP2, 127, mu[7]);
  poly(48, 8, cP2, 256, r2, mu[8]);
  poly(48, 8, cT, 256, r2, mu[9]);
  for (int i = 0; i < 2; i++) {
    V xx = X(xi[i], 19);
    for (int r = 0; r < 48; r++)
      for (int k = 0; k < 8192; k++) A[r][k] ^= mul(mu[10 + i], xx[k + 8192 * r]);
  }
  for (int e = 1; e < 4; e++)
    for (int r = 0; r < 64; r++) A[r][k0 - e] ^= mul(mu[11 + e], pw(w(e), __builtin_popcount(r)));
  K zr[6], zc[4];
  folds(v, pn, 6, 13, zr, A);
  V t3 = ms(TM ? 2 : 104);
  c = coin(4);
  for (int i = 0; i < 5; i++) pm.push_back({c[i], ms(), 1});
  c = coin(TM ? 22 : 17);
  V zm = mono(zr, 6);
  K be = c[4], bi = be;
  auto addw = [&](V &a, K pt, int nb, K val) {
    V xx = X(pt, nb);
    for (int k = 0; k < 1 << nb; k++) a[k] ^= mul(bi, xx[k]);
    v ^= mul(bi, val);
    bi = mul(bi, be);
  };
  if (TM)
    for (int q = 0; q < 27; q++) {
      u32 i = (q + 1) << 16 | take(c, 16 * q, 16);
      K s = 0;
      int r0[3] = {32, 0, 48}, nr[3] = {10, 32, 9};
      V *tp[3] = {&t0, &t1, &t2};
      for (int k = 0; k < 3; k++) {
        V p = openb(k, nr[k], 16, i, q == 26, tp[k]->data());
        for (int r = 0; r < nr[k]; r++) s ^= mul(p[r], zm[r0[k] + r]);
      }
      addw(A[0], w(i), 13, s);
    }
  else
    for (int q = 0; q < 35; q++) {
      int v0 = take(c, 14 * q, 7), v1 = take(c, 14 * q + 7, 7);
      if (v0 >= 125 || v1 >= 125) return bad | 32;
      int dg[6] = {v0 % 5, v0 / 5 % 5, v0 / 25, v1 % 5, v1 / 5 % 5, v1 / 25};
      K s = 0;
      V p = open(0, 10, 6, q, 0, dg, &t0[2 * q]);
      for (int r = 0; r < 10; r++) s ^= mul(p[r], zm[32 + r]);
      p = open(7, 32, 6, q, 0, dg, &t1[2 * q]);
      for (int r = 0; r < 32; r++) s ^= mul(p[r], zm[r]);
      p = open(17, 9, 6, q, 0, dg, &t2[2 * q]);
      for (int r = 0; r < 9; r++) s ^= mul(p[r], zm[48 + r]);
      addw(A[0], w((q + 1) << 14 | v1 << 7 | v0), 13, s);
    }
  for (auto &p : pn) addw(A[0], p.e, 13, p.al);
  vector<V> B(16, V(512));
  for (int k = 0; k < 8192; k++) B[k & 15][k >> 4] = A[0][k];
  folds(v, pm, 4, 9, zc, B);
  V D2 = ms(k1);
  D2.resize(512, 0);
  c = coin(TM ? 20 : 8);
  bi = be = c[4];
  zm = mono(zc, 4);
  if (TM)
    for (int q = 0; q < 19; q++) {
      u32 i = q << 16 | take(c, 16 * q, 16);
      V p = openb(3, 16, 16, i, q == 18, t3.data());
      K s = 0;
      for (int r = 0; r < 16; r++) s ^= mul(p[r], zm[r]);
      addw(B[0], w(i), 9, s);
    }
  else
    for (int q = 0; q < 26; q++) {
      int v0 = take(c, 13 * q, 7), v1 = take(c, 13 * q + 7, 5), tp = take(c, 13 * q + 12, 1);
      if (v0 >= 125 || v1 >= 25) return bad | 32;
      int dg[5] = {v0 % 5, v0 / 5 % 5, v0 / 25, v1 % 5, v1 / 5};
      V p = open(24, 16, 5, q, tp, dg, &t3[4 * q + 2 * tp]);
      K s = 0;
      for (int r = 0; r < 16; r++) s ^= mul(p[r], zm[r]);
      addw(B[0], w(q << 13 | tp << 12 | v1 << 7 | v0), 9, s);
    }
  for (auto &p : pm) addw(B[0], p.e, 9, p.al);
  V &a2 = B[0];
  for (int n = 512; n > 1;) {
    int h = n > 2 ? 3 : 1;
    V g = ms(2 * h);
    K z = coin(3)[0], s = mul(v, pw(z, h));
    for (int i = 0; i < h; i++) s ^= mul(g[i], pw(z, i)) ^ mul(g[h + i], pw(z, h + 1 + i));
    v = s;
    for (int t = n > 2 ? 2 : 1; t; t--) {
      K u = t == 2 ? mul(z, z) : z;
      n /= 2;
      for (int k = 0; k < n; k++) a2[k] = mul(u, a2[k]) ^ a2[n + k], D2[k] ^= mul(u, D2[n + k]);
    }
  }
  if (v != mul(a2[0], D2[0])) bad |= 64;
  if (ip != pf.size()) bad |= 1;
  return bad;
}
int main(int c, char **av) {
  NL = atoi(av[1]);
  TM = getenv("TERMINAL") != 0;
  D = 1 << NL;
  kq1 = ((n1 - 1) * D + 31) / 32;
  cP1 = (kq1 + 15) & ~15;
  kq2 = ((R2 - 1) * D + 39) / 8;
  cP2 = (kq2 + 31) & ~31;
  cT = cP2 + 32;
  {
    Lin q;
    for (int i = 1; i < 128; i++) {
      K x = (K)1 << i;
      q.add(mul(x, x) ^ x, x);
    }
    v_[0] = 1;
    for (int i = 1; i < 128; i++) v_[i] = q.sol(v_[i - 1]);
  }
  {
    K g = 0;
    for (int j = 2; !g; j++)
      if (!(pw(w(j), 8) ^ pw(w(j), 4) ^ pw(w(j), 3) ^ w(j) ^ 1)) g = w(j);
    for (int u = 0; u < 128; u++) {
      K b = pw(g, u & 7);
      for (int i = 0; i < 4; i++)
        if (u >> (3 + i) & 1) b = mul(b, v_[8 << i]);
      BAS[u] = b;
      TOB.add(b, (K)1 << u);
    }
  }
  {
    unsigned char s = 1;
    for (int r = 0; r < 24; r++)
      for (int j = 0; j < 7; j++) {
        if (s & 1) RC[r] |= 1ULL << ((1 << j) - 1);
        s = s & 128 ? s << 1 ^ 0x71 : s << 1;
      }
    int x = 1, y = 0;
    for (int t = 0; t < 24; t++) {
      RO[x][y] = (t + 1) * (t + 2) / 2 % 64;
      int n = (2 * x + 3 * y) % 5;
      x = y;
      y = n;
    }
  }
  FILE *f = fopen("index.bin", "rb");
  auto r32 = [&] {
    u32 x;
    fread(&x, 4, 1, f);
    return x;
  };
  auto rk = [&] {
    K x;
    fread(&x, 16, 1, f);
    return x;
  };
  K e[7];
  for (auto &x : e) x = rk();
  {
    Lin q;
    for (int l = 0; l < 4; l++)
      for (int u = 0; u < 32; u++) {
        K p = 1;
        for (int b = 0; b < 2; b++)
          if (l >> b & 1) p = mul(p, e[b]);
        for (int b = 0; b < 5; b++)
          if (u >> b & 1) p = mul(p, e[2 + b]);
        EPS[32 * l + u] = p;
        q.add(p, 0);
      }
    printf("rank eps %d, rank BAS %d\n", q.n, TOB.n);
  }
  ivk[0] = rk();
  ivk[1] = rk();
  en.resize(r32());
  for (auto &x : en) x.cl = r32(), x.r = r32(), x.s = r32(), x.p = r32(), x.k = rk();
  pos.resize(r32());
  for (auto &x : pos) x = r32();
  ce.resize(n1 * G);
  for (auto &x : ce) {
    for (auto &y : x.y) y = r32();
    x.f.resize(2 * r32());
    for (auto &y : x.f) y = r32();
  }
  fread(Yp, 4, 16, f);
  fread(Zp, 4, 96, f);
  fread(Tp, 4, 280, f);
  fread(vp, 4, 4, f);
  fread(pub, 4, 11, f);
  fread(mkp, 4, 8, f);
  fread(ppp, 4, 2, f);
  T1 = lt(n1);
  T2 = lt(R2);
  T5 = lt(5);
  for (int i = 2; i < c; i++) {
    f = fopen(av[i], "rb");
    pf.resize(1 << 15);
    pf.resize(fread(pf.data(), 16, 1 << 15, f));
    int r = verify();
    printf("%s: result %d (0 accept; 8 F, 16 Psi, 64 final), calls %d\n", av[i], r, ncall);
    {
      char n[300];
      strcpy(n, av[i]);
      strcpy(n + strlen(n) - 3, "st");
      FILE *g = fopen(n, "rb");
      if (g) {
        V l(2000);
        l.resize(fread(l.data(), 16, 2000, g));
        int ok = l[0] == ivk[0] && l[1] == ivk[1] && l[2] == pf[2] && l[3] == pf[3];
        l.erase(l.begin(), l.begin() + 4);
        size_t m = l.size() / 2;
        for (size_t j = 0; j < m; j++) {
          K p = j ? l[2 * j - 2] : 0, q = j ? l[2 * j - 1] : 0;
          ok &= l[2 * j] > p || (l[2 * j] == p && l[2 * j + 1] > q);
        }
        l.resize((l.size() + 7) & ~7, 0);
        K x[10] = {}, d[8], u = 1, t = 0;
        for (size_t j = 0; j < l.size(); j += 8) {
          memcpy(x, &l[j], 128);
          H(0x14001, x, d);
          x[8] = d[0];
          x[9] = d[1];
        }
        for (size_t j = 0; j < l.size(); j += 2) {
          K c0 = pf[4] ^ l[j], c1 = pf[5] ^ l[j + 1], e = mul(t, c1), nu = mul(u, c0) ^ mul(e, (K)1 << 121);
          t = mul(u ^ t, c0 ^ c1) ^ mul(u, c0);
          u = nu;
        }
        printf("  statement: %zu items, ivk/anchor/order %d, name %d, val %d\n", m, ok, x[8] == pf[0] && x[9] == pf[1],
               u == pf[6] && t == pf[7]);
      }
    }
    if (i == 2) {
      printf(" control, claim e left out:");
      for (drop = 4; drop < 15; drop++) printf(" %d:%d", drop, verify());
      drop = -1;
      puts("");
    }
  }
}
