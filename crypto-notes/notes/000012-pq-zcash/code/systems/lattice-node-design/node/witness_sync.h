// witnesses and native builder of the sync steps
#pragma once
#include <functional>
#include <memory>
#include <array>
#ifndef CHUNK
#define CHUNK 3712
#endif
#ifndef CD
#define CD 13  // depth of the chunk tree
#endif
#ifdef VALTREE
const int NMQ = 0;
#else
const int NMQ = NMP;
#endif
const int NPM = NPERM;
enum { IC = 3, TR_DEP = 5, TR_BITS, TR_X, TR_Y, TR_FULL, PR_R = 4, PR_MID = 8, SG_S = 5, SG_MID = 10, NO_S = 9 };
const int PD1 = 16, PD2 = (NPM - 1) / 2 - NMP < 16 ? (NPM - 1) / 2 - NMP : 16, PDO = 16, GO = (NPM - NMP - PDO - 1) / 2,
          GI = (NPM - NMQ - CD - 3) / 2, GB = (NPM - 1) / 2;
struct WIngest {
  F e, R, c, g0, g1, prev, lh[2];
};
struct WRoute {
  F c0, c1, sp, k0, k1, fp, bh;
};
struct WTJoin {
  F sw, pi;
};
struct WPath {
  F a[16], c[16][4], b[32], s[32];
};
struct WSeg {
  F x[2];
  WPath p[2];
};
struct WOld {
  F cm, mk, bk, sc;
  WPath p;
};
typedef std::vector<F> VF;
static F namecol(const F* s) { return nameof(s, 0); }  // both columns have one name function
// b[i]=0, r^2=y or b[i]=1, r^2=5y; y=0 gives b=0, r=0
static void vsqrt(const F* y, int n, F* r, char* b) {
  static F T[4][256], c5;
  static unsigned char LK[1 << 16];
  static int sh = -1;
  const u64 e[4] = {P0 >> 33 | P1 << 31, P1 >> 33, 0, P3 >> 33};
  if (sh < 0) {
    F h = fpow(fu(5), e, 4), g = inv(sqr(h) * fu(5));
    c5 = h * fu(5);
    for (int j = 0; j < 4; j++) {
      pwF(g, 256, T[j]);
      g = T[j][255] * g;
    }
    for (bool ok = 0; !ok;) {
      sh++;
      ok = 1;
      std::vector<char> u(1 << 16);
      for (int k = 0; k < 256; k++) {
        int x = T[3][-k & 255].l[1] >> sh & 65535;
        ok &= !u[x];
        u[x] = 1;
        LK[x] = k;
      }
    }
  }
  const int N = 64;
  F w[16][N], a[N], q[4][N];
  auto lk = [&](const F& x) { return LK[x.l[1] >> sh & 65535]; };
  for (int o = 0; o < n; o += N) {
    int m = std::min(N, n - o);
    memcpy(w[1], y + o, 32 * m);
    for (int i = 2; i < 16; i++) vmul(w[i], w[i - 1], w[1], m);
    memcpy(a, w[2], 32 * m);
    for (int k = 54; k >= 0; k--) {
      for (int i = 0; i < 4; i++) vmul(a, a, a, m);
      int d = e[k >> 4] >> (4 * (k & 15)) & 15;
      if (d) vmul(a, a, w[d], m);
    }
    vmul(w[2], a, w[1], m);
    vmul(q[0], a, w[2], m);
    for (int j = 1; j < 4; j++) {
      vmul(q[j], q[j - 1], q[j - 1], m);
      for (int i = 1; i < 8; i++) vmul(q[j], q[j], q[j], m);
    }
    for (int i = 0; i < m; i++) {
      u64 k0 = lk(q[3][i]), k1 = lk(q[2][i] * T[2][k0]), k2 = lk(q[1][i] * T[1][k0] * T[2][k1]),
          k3 = lk(q[0][i] * T[0][k0] * (T[1][k1] * T[2][k2])), k = k0 | k1 << 8 | k2 << 16 | k3 << 24;
      bool z = w[1][i] == F0;
      b[o + i] = k & !z;
      k = (k + 1) >> 1;
      F x = w[2][i] * T[0][k & 255] * (T[1][k >> 8 & 255] * T[2][k >> 16 & 255]) * T[3][k >> 24];
      r[o + i] = b[o + i] ? x * c5 : x;
    }
  }
}
// o[0..n] = prod (X-r_i), n<=4096
static void roots2(F* o, const F* r, int n) {
  static F a[33][136], t[136], z[136], x[4096], y[4096], P[2][4096 + 136];
  int nb = (n + 31) / 32, m = (nb + 7) & ~7;
  if (!n) {
    o[0] = F1;
    return;
  }
  memset(a, 0, sizeof a);
  for (int i = 0; i < m; i++) a[0][i] = F1;
  for (int k = 0; k < 32; k++) {
    for (int i = 0; i < m; i++) z[i] = 32 * i + k < n ? -r[32 * i + k] : F0;
    for (int j = k + 1; j > 1; j--) {
      vmul(t, a[j - 1], z, m);
      for (int i = 0; i < m; i++) a[j][i] += t[i];
    }
    for (int i = 0; i < m; i++) a[1][i] += z[i];
  }
  F *p = P[0], *q = P[1];
  for (int i = 0; i < nb; i++)
    for (int j = 0; j < 33; j++) p[33 * i + j] = a[j][i];
  int s = 32;
  for (; nb > 1; s *= 2, nb = (nb + 1) / 2, std::swap(p, q))
    for (int i = 0; i < nb; i += 2) {
      F* d = q + (2 * s + 1) * (i / 2);
      memcpy(x, p + (s + 1) * i, 32 * (s + 1));
      memset(x + s + 1, 0, 32 * (s - 1));
      if (i + 1 < nb) {
        memcpy(y, p + (s + 1) * (i + 1), 32 * (s + 1));
        memset(y + s + 1, 0, 32 * (s - 1));
        vpmul(d, x, y, 2 * s);
        d[2 * s] = d[0] - F1;
        d[0] = F1;
      } else {
        memcpy(d, x, 64 * s);
        d[2 * s] = F0;
      }
    }
  for (int i = 0; i <= n; i++) o[i] = p[n - i];
}
// r_i^2=m(x_i+R), n<=4095: uv = interleaved u,v, q = prod(X-x_i), k.q=u^2-m(X+R)v^2
static F normw(const F* r, int n, const F& m, const F& R, F* uv, F* q) {
  static F g[4104], fa[2048], fi_[2048], a[2][4096], b[4096], w[2048];
  if (fa[0] == F0) {
    fa[0] = F1;
    for (int i = 1; i < 2048; i++) fa[i] = fa[i - 1] * fu(i);
    fi_[2047] = inv(fa[2047]);
    for (int i = 2047; i; i--) fi_[i - 1] = fi_[i] * fu(i);
  }
  int h = 32;
  while (2 * h <= n) h *= 2;
  memset(g, 0, 64 * h);
  roots2(g, r, n);
  pwF(R, h, w);
  vmul(w, w, fi_, h);
  memset(b, 0, 64 * h);
  b[0] = F1;
  for (int i = 1; i < h; i++) b[2 * h - i] = w[i];
  pwF(m, h, w);
  vmul(w, w, fa, h);
  memset(uv, 0, 32 * 4096);
  for (int j = 0; j < 2; j++) {
    F* x = a[j];
    for (int i = 0; i < h; i++) x[i] = g[2 * i + j];
    vmul(x, x, w, h);
    memset(x + h, 0, 32 * h);
    vpmul(x, x, b, 2 * h);
    vmul(x, x, fi_, h);
    memset(x + h, 0, 32 * h);
    for (int i = 0; i < h; i++) uv[2 * i + j] = x[i];
    vpmul(x, x, x, 2 * h);
  }
  F k = fpow(-m, n), ki = inv(k);
  memset(q, 0, 32 * 4096);
  vaxpy(q, a[0], a[1], -(m * R), 2 * h);
  vaxpy(q + 1, q + 1, a[1], -m, 2 * h - 1);
  vscale(q, q, ki, 2 * h);
  return k;
}
static F tick(const F& a, u64 e, const F& nm, const F& lh) { return Hn(G_ST, {a, fu(e), nm, lh}); }
static F sopen(u64 e) { return Hn(G_X0, {fu(e)}); }
static F sclose(const F& t, u64 e, const F& c, const F& bh) {
  return Hn(G_X1, {t, fu(e), c, bh});
}  // side chain of index e; T_e
static F zemp(int l) {
  static F z[17];
  if (z[0] == F0) {
    z[0] = Hn(G_X3, {F0});
    for (int i = 0; i < 16; i++) z[i + 1] = Hn(G_NODE, {z[i], z[i], z[i], z[i]});
  }
  return z[l];
}  // empty subtree of height l
// quaternary tree of depth CD over the chunk names of an index; w gets the path of leaf i. bh = H(hash of the closing
// block, root)
static F ctree(VF a, size_t i = 0, WPath* w = 0, size_t dp = CD, int zo = 0, int wo = 0) {
  if (a.size() > 1ULL << 2 * dp) {
    puts("ctree: too many leaves");
    abort();
  }
  std::vector<std::array<F, 4>> u;
  std::vector<int> d;
  do {
    a.resize((a.size() + 3) / 4 * 4 + 4 * a.empty(), zemp(zo + u.size()));
    u.push_back({a[i & ~3], a[(i & ~3) + 1], a[(i & ~3) + 2], a[i | 3]});
    d.push_back(i & 3);
    i /= 4;
    for (size_t k = 0; k < a.size(); k += 4) a[k / 4] = Hn(G_NODE, &a[k], 4);
    a.resize(a.size() / 4);
  } while (u.size() < dp);
  if (w) {
    if (!wo) memset(w, 0, sizeof *w);
    for (size_t l = wo; l < wo + u.size() && l < 16; l++) {
      size_t k = wo + u.size() - 1 - l;
      w->a[l] = F1;
      memcpy(w->c[l], &u[k], 128);
      w->b[2 * l] = fu(d[k] >> 1);
      w->b[2 * l + 1] = fu(d[k] & 1);
    }
  }
  return a[0];
}
#ifdef VALTREE
const int CKD = 5;
static_assert(CHUNK == 1024 && CD == 16);
static F rtree(const VF& n) { return ctree(n, 0, 0, CD - CKD, CKD); }
static void vpath(const VF& n, size_t i, const VF& v, const F& c, WPath* w) {
  ctree(n, i, w, CD - CKD, CKD);
  ctree(v, (std::find(v.begin(), v.end(), c) - v.begin()) % v.size(), w, CKD, 0, CD - CKD);
}
#endif
static F bhof(const F& bk, const VF& names) { return Hn(G_LEAF, {bk, ctree(names)}); }
// NoteInit input: names of all chunks of e0, the chunk i holding cm, final side state sc, closing block hash bk; s3 =
// caller's 8192 words
static Sw ninit(const F& c, const F& mk, const VF& names, size_t i, const VF& rt, const F& sc, const F& bk, F* s3) {
  Sw p;
  memset(&p, 0, sizeof p);
  p.id = S_NINIT;
  auto& w = wv<WOld>(p);
  w.cm = c;
  w.mk = mk;
  w.bk = bk;
  w.sc = sc;
#ifdef VALTREE
  vpath(names, i, rt, c, &w.p);
  return p;
#endif
  ctree(names, i, &w.p);
  memset(s3, 0, 32 * 8192);
  roots2(s3, rt.data(), rt.size());
  p.s3 = s3;
  p.hn = 1;
  p.nm = names[i];
  return p;
}
static F nfat(const F& mk, u64 e) {
  F x[2] = {mk, fu(e & ~3ULL)}, y[4];
  Hn(G_NF, x, 2, y);
  return y[e & 3];
}
struct Chunk {
  VF rt;
  F lh;
};  // lists of one epoch in chain order
static double TSY;  // native time outside the node
// evidence of one epoch. O = object type; pv(step,child0,child1) proves and returns the object
template <class O>
struct Net {
  typedef std::shared_ptr<O> P;
  std::function<P(Sw&, P, P)> pv;
  struct Cl {
    P o;
    int c;
    VF rt, q;
  };
  struct Nq {
    F c[4];
    int k[4];
  };
  struct Tr {
    P o;
    F x, y;
    int kx, ky;
  };  // k>=0 node, ~k bucket
  u64 e;
  F R, fp, bk = F0, bh, sc;
  VF cn; /* set bk before build */
  int cap = 4095, mg = CHUNK + 128, cnt[4] = {};
  std::vector<Nq> nq;
  std::vector<VF> bq;
  VF bn;
  Tr top;
  F s1[8192], s2[8192], s3[8192];
  static VF poly(const VF& r) {
    VF q(4097, F0);
    roots2(q.data(), r.data(), r.size());
    q.pop_back();
    return q;
  }
  Sw sw(int id) {
    Sw p;
    memset(&p, 0, sizeof p);
    p.id = id;
    p.s1 = s1;
    p.s2 = s2;
    p.s3 = s3;
    return p;
  }
  void names(Sw& p) {
    p.hn = 1;
    p.nm = namecol(s3);
    p.nm2 = namecol(s3 + 4096);
  }
  Tr mk4(P o, int dep, F a, int ka, F b, int kb, F c, int kc, F d, int kd) {
    if (dep & 1) return Tr{o, a, c, ka, kc};
    nq.push_back(Nq{{a, b, c, d}, {ka, kb, kc, kd}});
    return Tr{o, Hn(G_NODE, {a, b, c, d}), F0, (int)nq.size() - 1, 0};
  }
  // one Route node; false if a side would exceed lim
  bool route(Cl& a, Cl* b, int dep, bool sp, bool sl, Cl* o, Tr* t, size_t lim = 4095) {
    double t0 = now();
    Sw p = sw(sl ? S_STORE : S_ROUTE);
    auto& w = wv<WRoute>(p);
    VF x = a.rt, r[2];
    if (b) x.insert(x.end(), b->rt.begin(), b->rt.end());
    int n = x.size();
    Cl c[2];
    memset(s2, 0, sizeof s2);
    if (sp) {
      VF y(n), q(n);
      std::vector<char> k(n);
      F d = R + fu(dep);
      for (int i = 0; i < n; i++) y[i] = x[i] + d;
      vsqrt(y.data(), n, q.data(), k.data());
      for (int i = 0; i < n; i++) {
        c[k[i]].rt.push_back(x[i]);
        r[k[i]].push_back(q[i]);
      }
      if (r[0].size() > lim || r[1].size() > lim) return 0;
      w.k0 = normw(r[0].data(), r[0].size(), F1, d, s1, s3);
      w.k1 = normw(r[1].data(), r[1].size(), fu(5), d, s2, s3 + 4096);
    } else {
      memset(s1, 0, 32 * 4096);
      memset(s3, 0, sizeof s3);
      s3[0] = F1;
      c[1].rt = x;
      if (b) pmul(s3 + 4096, a.q.data(), a.rt.size(), b->q.data(), b->rt.size());
      else memcpy(s3 + 4096, a.q.data(), 32 * 4096);
    }
    if (sl && !(admc(s3) && admc(s3 + 4096))) return 0;
    memcpy(s1 + 4096, a.q.data(), 32 * 4096);
    if (b) memcpy(s2 + 4096, b->q.data(), 32 * 4096);
    w.c0 = fu(a.c);
    w.c1 = fu(b ? b->c : 0);
    w.sp = fu(sp);
    w.fp = fp;
    w.bh = bh;
    for (int i = 0; i < 2; i++) c[i].c = i, c[i].q.assign(s3 + 4096 * i, s3 + 4096 * (i + 1));
    TSY += now() - t0;
    if (sl) names(p);
    P z = pv(p, a.o, b ? b->o : P());
    cnt[sp ? 1 : 2]++;
    if (!sl) {
      for (int i = 0; i < 2; i++) c[i].o = z, o[i] = c[i];
      return 1;
    }
    int k[2];
    F m[2] = {sp ? p.nm : p.nm2, p.nm2};
    for (int i = 1; i >= 0; i--) {
      if (i || sp) bq.push_back(c[i].q), bn.push_back(m[i]);
      k[i] = ~((int)bq.size() - 1);
    }
    *t = mk4(z, dep, m[0], k[0], m[0], k[0], m[1], k[1], m[1], k[1]);
    return 1;
  }
  Tr go(std::vector<Cl> L, int dep, u64 bits) {
    Cl o[2];
    Tr t;
    for (size_t i = 0; L.size() > 2 && i + 1 < L.size();)
      if (L[i].rt.size() + L[i + 1].rt.size() <= mg) {
        route(L[i], &L[i + 1], dep, 0, 0, o, 0);
        L[i] = o[1];
        L.erase(L.begin() + i + 1);
      } else i++;
    if (L.size() < 3) {
      Cl* b = L.size() > 1 ? &L[1] : 0;
      size_t n = L[0].rt.size() + (b ? b->rt.size() : 0);
      if (n <= cap && route(L[0], b, dep, 0, 1, 0, &t)) return t;
      if ((n <= 2 * cap || dep == 31) && route(L[0], b, dep, 1, 1, 0, &t, dep == 31 ? 4095 : cap)) return t;
    }
    if (dep == 31) return Tr{P(), zemp(0), zemp(0)}; /* cannot be stored: left out of the tree */
    std::vector<Cl> S[2];
    for (size_t i = 0; i < L.size(); i++) {
      if (i + 1 < L.size() && route(L[i], &L[i + 1], dep, 1, 0, o, 0)) i++;
      else route(L[i], 0, dep, 1, 0, o, 0);
      S[0].push_back(o[0]);
      S[1].push_back(o[1]);
    }
    L.clear();
    o[0] = o[1] = Cl();
    Tr a = go(std::move(S[0]), dep + 1, 2 * bits), b = go(std::move(S[1]), dep + 1, 2 * bits + 1);
    if (!a.o && !b.o) return a;
    Sw p = sw(S_TJOIN);
    p.s1 = p.s2 = p.s3 = 0;
    wv<WTJoin>(p).pi = fu(bits);
    wv<WTJoin>(p).sw = fu(!a.o);
    cnt[3]++;
    return mk4(a.o ? pv(p, a.o, b.o) : pv(p, b.o, P()), dep, a.x, a.kx, a.y, a.ky, b.x, b.kx, b.y, b.ky);
  }
  // fp = T_{e-1} (0 for e=0); returns T_e
  F build(u64 e_, const F& fp_, const F& R_, const std::vector<Chunk>& ch) {
    e = e_;
    fp = fp_;
    R = R_;
    F a = sopen(e);
    std::vector<Cl> L;
    size_t i = 0;
    do {
      Sw p = sw(S_INGEST);
      auto& w = wv<WIngest>(p);
      bool g0 = i < ch.size(), ad = g0 && L.size() && L.back().rt.size() + ch[i].rt.size() <= mg,
           g1 = !ad && i + 1 < ch.size() && ch[i].rt.size() + ch[i + 1].rt.size() > mg;
      double t0 = now();
      Cl c[2];
      if (g0) c[0].rt = ch[i].rt, w.lh[0] = ch[i].lh;
      if (g1) c[1].rt = ch[i + 1].rt, w.lh[1] = ch[i + 1].lh;
      c[0].q = poly(c[0].rt);
      memset(s1, 0, sizeof s1);
      memset(s2, 0, sizeof s2);
      P k;
      if (ad) {
        Cl& b = L.back();
        c[1].rt = b.rt;
        c[1].rt.insert(c[1].rt.end(), c[0].rt.begin(), c[0].rt.end());
        c[1].q.assign(4096, F0);
        pmul(c[1].q.data(), b.q.data(), b.rt.size(), c[0].q.data(), c[0].rt.size());
        memcpy(s1 + 4096, b.q.data(), 32 * 4096);
        memcpy(s2, c[0].q.data(), 32 * 4096);
        w.c = fu(b.c);
        k = b.o;
        L.pop_back();
      } else c[1].q = poly(c[1].rt), p.s1 = p.s2 = 0;
      for (int j = 0; j < 2; j++) memcpy(s3 + 4096 * j, c[j].q.data(), 32 * 4096), c[j].c = j;
      w.e = fu(e);
      w.R = R;
      w.g0 = fu(g0);
      w.g1 = fu(g1);
      w.prev = a;
      TSY += now() - t0;
      names(p);
      if (g0) a = tick(a, e, p.nm, w.lh[0]), cn.push_back(p.nm);
      if (g1) a = tick(a, e, p.nm2, w.lh[1]), cn.push_back(p.nm2);
      c[0].o = c[1].o = pv(p, k, P());
      cnt[0]++;
      if (!ad) L.push_back(c[0]);
      if (ad || g1) L.push_back(c[1]);
      i += 1 + g1;
    } while (i < ch.size());
    sc = a;
    bh = bhof(bk, cn);
    top = go(std::move(L), 0, 0);
    return sclose(fp, e, a, bh);
  }
  // path of x by its own classes; returns the bucket or -1
  int find(const F& x, WPath& w, int D) const {
    F y[32];
    char b[32];
    memset(&w, 0, sizeof w);
    for (int j = 0; j < 32; j++) y[j] = x + R + fu(j);
    vsqrt(y, 32, w.s, b);
    F t = F1, u[32];
    for (int j = 0; j < 32; j++) u[j] = t, t *= y[j];
    t = inv(t);
    for (int j = 31; j >= 0; j--) w.s[j] *= u[j] * t, t *= y[j], w.b[j] = fu(b[j]);
    int k = top.kx;
    for (int l = 0; k >= 0; l++) {
      if (l == D) return -1;
      int i = 2 * b[2 * l] + b[2 * l + 1];
      w.a[l] = F1;
      memcpy(w.c[l], nq[k].c, 128);
      if (nq[k].c[i] == zemp(0)) return -1;
      k = nq[k].k[i];
    }
    return ~k;
  }
  P pair(Net& n) {
    Sw p = sw(S_PAIR);
    p.s1 = p.s2 = p.s3 = 0;
    return pv(p, top.o, n.top.o);
  }
  bool fill(Sw& p, int j, const F& x, WPath& w, int D, F* s) const {
    int k = find(x, w, D);
    if (k < 0) return 0;
    memcpy(s + 4096 * j, bq[k].data(), 32 * 4096);
    (j ? p.nm2 : p.nm) = bn[k];
    p.hn = 1;
    return 1;
  }
  // step inputs (s3 points into this Net): extend by epoch e; by e,e+1 (child 1 = pair(n)); start a note (children:
  // segment, top.o)
  Sw ext(const F& x) {
    Sw p = sw(S_SEG1);
    p.s1 = p.s2 = 0;
    auto& w = wv<WSeg>(p);
    memset(s3, 0, sizeof s3);
    w.x[0] = x;
    if (!fill(p, 0, x, w.p[0], PD1, s3)) p.id = -1;
    return p;
  }
  Sw ext2(const Net& n, const F& x, const F& y) {
    Sw p = sw(S_SEG2);
    p.s1 = p.s2 = 0;
    auto& w = wv<WSeg>(p);
    w.x[0] = x;
    w.x[1] = y;
    if (!fill(p, 0, x, w.p[0], PD2, s3) || !n.fill(p, 1, y, w.p[1], PD2, s3)) p.id = -1;
    return p;
  }
  Sw old(const F& c, const F& mk) {
    Sw p = sw(S_OLD);
    p.s1 = p.s2 = 0;
    auto& w = wv<WOld>(p);
    memset(s3, 0, sizeof s3);
    w.cm = c;
    w.mk = mk;
    if (!fill(p, 0, c, w.p, PDO, s3)) p.id = -1;
    return p;
  }
};
static Sw bindw() {
  Sw p;
  memset(&p, 0, sizeof p);
  p.id = S_BIND;
  return p;
}
// for rprove: App.lo, App.sw from a sync step (s1 set); App.s2 stays 0
static inline const F* synlo(const Sw& p, i64& sw) {
  static F x[8192];
  sw = 0;
  if (!p.s1) return 0;
  memcpy(x, p.s1, 1 << 17);
  memcpy(x + 4096, p.s2, 1 << 17);
  sw = p.id == S_INGEST ? wv<WIngest>(p).c == F0 : (wv<WRoute>(p).c0 == F0) + 2 * (wv<WRoute>(p).c1 == F0);
  return x;
}
