// wiring.h: the public map Psi, its transpose, and the slot vectors
#pragma once
#include "relation.h"
AI K M_(K a, K b) { return mul(a, b); }
AI V4 M_(V4 a, V4 b) { return vmul(a, b); }
template <class V> V B_(K a);
template <> inline K B_<K>(K a) { return a; }
template <> inline V4 B_<V4>(K a) { return vbc(a); }
template <class V> struct AC;
template <> struct AC<K> : Acc {};
template <> struct AC<V4> : VAcc {
  inline void add(V4 a) { l = l ^ a; }
};
struct V8 {
  V4 a, b;
  V8 operator^(const V8 &o) const { return {a ^ o.a, b ^ o.b}; }
};
AI V8 M_(const V8 &x, const V8 &y) { return {vmul(x.a, y.a), vmul(x.b, y.b)}; }
template <> inline V8 B_<V8>(K a) {
  V4 t = vbc(a);
  return {t, t};
}
template <> struct AC<V8> {
  AC<V4> a, b;
  inline void add(const V8 &x) {
    a.add(x.a);
    b.add(x.b);
  }
  inline void mac(const V8 &x, const V8 &y) {
    a.mac(x.a, y.a);
    b.mac(x.b, y.b);
  }
  inline V8 get() const { return {a.get(), b.get()}; }
};
template <class V> static void mono(V *o, const V *z, int n) {
  o[0] = B_<V>(1);
  for (int b = 0; b < n; b++)
    for (int i = 0; i < 1 << b; i++) o[i | 1 << b] = i ? M_(o[i], z[b]) : z[b];
}
template <class V> static void lagV(V *L, const V *s, int n, int hi) {
  L[0] = B_<V>(1);
  for (int i = n - 1, m = 1; i >= 0; i--, m *= 2)
    for (int p = m - 1; p >= 0; p--) {
      V a = L[p], t = M_(a, s[i] ^ B_<V>(om((hi * m + p) * 2)));
      L[2 * p + 1] = t;
      L[2 * p] = t ^ a;
    }
}
template <class V> static void lagN(V *L, const V *s, const vector<Pol> &c) {
  V X[64];
  int n = c[0].size();
  mono(X, s, top(n - 1) + 1);
  for (size_t a = 0; a < c.size(); a++) {
    AC<V> t;
    for (int i = 0; i < n; i++)
      if (c[a][i]) t.mac(X[i], B_<V>(c[a][i]));
    L[a] = t.get();
  }
}
template <class V> struct Ctx {
  V mu, mu2, mu3, nl[256], nh[128 * NS], L1[256], L2[64 * NS], cf[NS][6], La[128], Lb[16 * NS], Lc[2 * NS + 1], th[128],
      tl[8][16], w[128 * NS];
  void nus(const V *nu) {
    mono(nl, nu, 8);
    mono(nh, nu + 8, 7 + SB);
    mono(w, nu + 5, 7 + SB);
  }
  void ax1(const V *s) {
    lagV(L1, s, P.S1, 0);
    V h[8];
    lagN(h, s + 4, C.n1h);
    for (int i = 0; i < P.nh; i++) {
      lagV(La + 16 * i, s, 4, i);
      for (int l = 0; l < 16; l++) La[16 * i + l] = M_(La[16 * i + l], h[i]);
    }
  }
  void ax2(const V *s) {
    lagV(L2, s, P.S2, 0);
    lagN(Lb, s, C.n2);
    lagN(Lc, s, C.n5);
  }
  void batch(V m, const V *t) {
    mu = m;
    mu2 = M_(m, m);
    mu3 = M_(mu2, m);
    mono(th, t, 7);
    for (int c = 0; c < NS; c++) {
      cf[c][0] = nh[128 * c];
      cf[c][5] = th[0];
      for (int k = 1; k < 5; k++) cf[c][k] = th[P.cfi(c, k)];
    }
    for (auto &x : th) x = M_(x, mu3);
    for (int k = 0; k < 8; k++) {
      tl[k][0] = B_<V>(0);
      for (int i = 1; i < 16; i++) tl[k][i] = tl[k][i ^ 1 << top(i)] ^ th[4 * k + top(i)];
    }
  }
  V tgv(u32 t) const {
    V r = tl[0][t & 15];
    for (int k = 1; k < 8; k++) r = r ^ tl[k][t >> 4 * k & 15];
    return r;
  }
  void set(const V *T) {
    nus(T + 1);
    ax1(T + 1 + P.NR);
    ax2(T + 1 + P.NR + P.S1);
    batch(T[0], T + 1 + P.NR + P.S1 + P.S2);
  }
  // masks of claims 0.(c,k), claims 2 and 3 on W: f(coefficient, place)
  // with zm (monomials of the mirror bits, for evaluation only) the cells of all slots are summed into those of the
  // last
  template <class F> void terms(const Tab &t, F &&f, const V *zm = 0) const {
    AC<V> one[4 * NS + 1];
    int G = P.G, n1 = P.n1;
    size_t d0 = zm ? t.dset.size() / NS * (NS - 1) : 0;
    V ds[7 * 64 * NS];
    for (size_t i = 7 * d0; i < 7 * t.dset.size(); i++) ds[i] = B_<V>(0);
    for (int b = 0; b < G + NS; b++) {
      int J = P.wide(b) ? 8 : 2;
      V wb[8], wc[8], lc = Lb[b];
      for (int j = 0; j < J; j++) wc[j] = wb[j] = M_(mu2, w[8 * b + j]);
      if (b >= G) {
        for (int j = 0; j < J; j++) f(wb[j], t.Y[b - G][j]);
        continue;
      }
      bool last = b < NS * P.gc && b % NS == NS - 1;
      if (zm && last)
        for (int c = 1; c < NS; c++) {
          lc = lc ^ M_(Lb[b - c], zm[c]);
          V u = M_(mu2, zm[c]);
          for (int j = 0; j < J; j++) wc[j] = wc[j] ^ M_(u, w[8 * (b - c) + j]);
        }
      AC<V> tk[5];
      for (int a = 0; a < n1; a++) {
        const Cellt &e = t.ce[a + n1 * b];
        if (e.c < 0) {
          for (int j = 0; j < J; j++) f(M_(La[a], wb[j]), e.y[j]);
          if (e.tag[0]) tk[0].mac(La[a], tgv(e.tag[0]));
          continue;
        }
        if (last)
          for (int k = 1; k < 5; k++)
            if (e.tag[k]) tk[k].mac(La[a], tgv(e.tag[k]));
        if (zm && !last) continue;
        for (int j = 0; j < J; j++) f(M_(La[a], wc[j]), e.y[j]);
        if (e.ds >= 0) ds[7 * e.ds + e.l0] = ds[7 * e.ds + e.l0] ^ M_(La[a], lc);
      }
      one[4 * NS].mac(tk[0].get(), Lb[b]);
      if (last)
        for (int k = 1; k < 5; k++) {
          V u = tk[k].get();
          for (int c = 0; c < NS; c++) one[4 * c + k - 1].mac(u, Lb[b - NS + 1 + c]);
        }
    }
    for (size_t k = d0; k < t.dset.size(); k++) {
      const Dset &d = t.dset[k];
      V c = ds[7 * k];
      for (int l = 0; l < d.nl; l++) {
        V u = M_(c, th[3 * l]), w = M_(c, th[3 * l + 1]);
        f(u, d.o[l][1]);
        f(w, d.o[l][2]);
        f(u ^ w, d.o[l][3]);
        f(M_(c, th[3 * l + 2]), d.o[l][4]);
        c = c ^ ds[7 * k + l + 1];
      }
      if (d.top != NO) f(M_(c, th[18]), d.top);
    }
    for (int i = 0; i <= 4 * NS; i++) f(one[i].get(), i < 4 * NS ? P.flagp(i / 4, i % 4) : t.pub[0]);
    for (int c = 0; c < NS; c++) {
      f(cf[c][0], t.pp[c]);
      for (int k = 1; k < 5; k++) f(cf[c][k], t.mk[c][k - 1]);
    }
    for (int c = 0; c <= NS; c++)
      for (int i = 0; i < 32; i++) f(M_(th[i], Lb[G + c]), t.Zt[c][i]);
    for (int n = 0; n < P.NN; n++)
      for (int i = 0; i < P.NT; i++) f(M_(th[P.IT + i], Lc[n]), t.T[n][i]);
    for (int i = 0; i < 11; i++) f(th[P.IP + i], t.pub[i]);
    for (int n = 0; n < 2 * NS; n++) f(th[P.IV + n], t.val[n]);
  }
  V eval(const Tab &t, const V *lo, const V *hi, const V *zf, V *E, V *S) const {
    AC<V> tot, I;
    const K *kt = t.kt.data();
    V Lc_[6][64], zm[NS], f[NS];
    mono(zm, zf, SB);
    for (int k = 0; k < 6; k++) {
      for (int c = 0; c < NS; c++) f[c] = M_(cf[c][k], zm[NS - 1 - c]);
      for (int h = 0; h <= (int)(t.ns - 1) >> 8; h++) {
        AC<V> a;
        for (int c = 0; c < NS; c++) a.mac(f[c], L2[h + 64 * c]);
        Lc_[k][h] = a.get();
      }
    }
    for (const Chunk &c : t.ch) {
      const V *l2 = c.cls < 5 ? Lc_[c.cls] : L2, *li = c.cls < 5 ? Lc_[5] : L2;
      for (size_t i = 0; i < c.pos.size(); i++) E[i] = M_(hi[c.pos[i] >> 8], lo[c.pos[i] & 255]);
      for (size_t i = 0; i < c.sl.size(); i++) S[i] = M_(L1[c.sl[i] & 255], l2[c.sl[i] >> 8]);
      for (size_t i = 0; i < c.ip.size();) {
        int h = c.ip[i] >> 8;
        AC<V> a;
        for (; i < c.ip.size() && c.ip[i] >> 8 == h; i += 2) a.mac(L1[c.ip[i] & 255], E[c.ip[i + 1]]);
        I.mac(a.get(), li[h]);
      }
      const u16 *p = c.st.data();
      for (size_t r = 0; r < c.row.size();) {
        AC<V> bl;
        int h = c.row[r] >> 8;
        for (; r < c.row.size() && c.row[r] >> 8 == h; r++) {
          AC<V> ro;
          for (int g = *p++; g; g--) {
            int s = p[0], n = p[1], m = p[2];
            p += 3;
            V x;
            if (n == 1 && !m)
              x = E[*p++];
            else {
              x = B_<V>(0);
              for (; n; n--) x = x ^ E[*p++];
              if (m) {
                AC<V> in;
                in.add(x);
                for (; m; m--, p += 2) in.mac(E[p[0]], B_<V>(kt[p[1]]));
                x = in.get();
              }
            }
            ro.mac(S[s], x);
          }
          bl.mac(ro.get(), nl[c.row[r] & 255]);
        }
        tot.mac(bl.get(), nh[h]);
      }
    }
    tot.mac(I.get(), mu);
    terms(t, [&](V c, u32 q) { tot.mac(c, M_(hi[q >> 8], lo[q & 255])); }, zm);
    return tot.get();
  }
  V nur(u32 r) const { return M_(nl[r & 255], nh[r >> 8]); }
  V la(u32 s) const { return M_(L1[s & 255], L2[s >> 8]); }
};
static Prog PN, PT, PX;
static Tab TB;
static K H0[8]; // node, top, top of the terminal form
template <class V> static V psiV(const V *T) {
  static thread_local V *E, *S;
  static thread_local Ctx<V> *c;
  if (!E) E = balloc<V>(1 << 15), S = E + (1 << 14), c = balloc<Ctx<V>>(1);
  c->set(T);
  const V *z = T + P.NT - P.cb - P.lw;
  V lo[256], hi[256 * NS];
  int hb = P.cb + P.lw - 8;
  mono(lo, z, 8);
  mono(hi, z + 8, hb);
  std::reverse(lo, lo + 256);
  std::reverse(hi, hi + (1 << hb));
  return c->eval(TB, lo, hi, z + P.lw + 8, E, S);
}
static K psi1(const K *T) { return psiV<K>(T); }
static void psi2(const K *a, const K *b, K *o) {
  V4 tv[64];
  for (int i = 0; i < P.NT; i++) {
    K t[4] = {a[i], b[i], 0, 0};
    tv[i] = vld(t);
  }
  K r[4];
  vst(r, psiV<V4>(tv));
  o[0] = r[0];
  o[1] = r[1];
}
// the curve through the points T^n, n in nd; points of slots that hold no child are put on it
struct Cur {
  vector<int> nd;
  K iv[P.NN], T[P.NN][64];
  void init() {
    for (int a : nd) {
      K d = 1;
      for (int b : nd)
        if (a != b) d = mul(d, om(a ^ b));
      iv[a] = inv(d);
    }
  }
  void at(u32 t, K *o, int st) const {
    K L[P.NN];
    for (int a : nd) {
      L[a] = iv[a];
      for (int b : nd)
        if (a != b) L[a] = mul(L[a], om(t ^ b));
    }
    for (int i = 0; i < P.NT; i++) {
      Acc s;
      for (int a : nd) s.mac(L[a], T[a][i]);
      o[i * st] = s.get();
    }
  }
};
template <class V> static void ptb(const Cur &c, int i0, K *val) {
  const int n = sizeof(V) / 16;
  V tv[64];
  for (int l = 0; l < n; l++) c.at(i0 + l, (K *)tv + l, n);
  V r = psiV<V>(tv);
  memcpy(val + i0, &r, sizeof r);
}
// values on w_base..w_(base+n-1) -> the n coefficients
static void tint(K *v, int n, u32 base) {
  int b = top(n), h = 1 << b;
  ifft(v, 1, b, base);
  if (n == h) return;
  vector<K> u(v, v + h);
  fft(u.data(), 1, b, base + h);
  for (int i = h; i < n; i++) v[i] ^= u[i - h];
  tint(v + h, n - h, base + h);
  axpy(v, om(base >> b), v + h, n - h);
}
static void pTpoly(const Cur &c, K *out) {
  int n = (c.nd.size() - 1) * (P.DT / 2 / NS) / 4 + 1, h = pool.n < 7 ? n / 2 : 0;
  pool.run(n - h, [&](int id, int) {
    if (id < h)
      ptb<V8>(c, 8 * id, out);
    else
      ptb<V4>(c, 4 * (id + h), out);
  });
  tint(out, 4 * n, 0);
  for (int i = 4 * n; i < 1 << P.lT; i++) out[i] = 0;
}
template <class F> static void rows(const Tab &t, F &&f) {
  int n = pool.n * 4;
  pool.run(n, [&](int id, int th) {
    for (u32 r = (u64)t.nrows * id / n; r < (u64)t.nrows * (id + 1) / n; r++)
      for (int c = 0; c < (t.rc[r] < 5 ? NS : 1); c++) f(r, c, t.rc[r], th);
  });
}
static void xsum(vector<vector<K>> &a, K *o) {
  size_t n = a[0].size();
  int m = n > 99 ? 16 : 1;
  pool.run(m, [&](int id, int) {
    for (auto &v : a)
      for (size_t i = n * id / m; i < n * (id + 1) / m; i++) o[i] ^= v[i], v[i] = 0;
  });
}
static vector<vector<K>> &bufs(int k, int n, size_t l) {
  static vector<vector<K>> b[3];
  if ((int)b[k].size() != n || b[k][0].size() != l) b[k].assign(n, vector<K>(l, 0));
  return b[k];
}
static void avec(const Tab &t, const Ctx<K> &x, const K *W, K *a) {
  auto &o = bufs(0, pool.n, NS * t.HS);
  rows(t, [&](u32 r, int c, int k, int th) {
    K f = t.fl(c, k, W);
    if (!f) return;
    K nu = mul(f, x.nur(t.ri[r] + c * t.HR));
    for (u32 g = t.rp[r]; g < t.rp[r + 1]; g++) o[th][t.gs[g] + c * t.HS] ^= mul(nu, t.in(t, g, c * P.flip(), W));
  });
  xsum(o, a);
}
static void ahat(const Tab &t, const Ctx<K> &x, const K *S, const K *W, K *al) {
  auto &o = bufs(1, pool.n, 4 * NS);
  rows(t, [&](u32 r, int c, int k, int th) {
    if (!k || k > 4) return;
    Acc s;
    for (u32 g = t.rp[r]; g < t.rp[r + 1]; g++) s.mac(S[t.gs[g] + c * t.HS], t.in(t, g, c * P.flip(), W));
    o[th][4 * c + k - 1] ^= mul(s.get(), x.nur(t.ri[r]));
  });
  for (int i = 0; i < 4 * NS; i++) al[i] = W[t.mk[i / 4][i % 4]];
  xsum(o, al);
}
static void wvec(const Tab &t, const Ctx<K> &x, const K *S, K *A) {
  int n = std::min(pool.n, 6);
  auto &o = bufs(2, n, P.kd << P.lw);
  pool.run(n + 1, [&](int id, int) {
    if (!id--) {
      for (u32 s = 0; s < NS * t.HS; s++)
        if (t.spos[s] != NO) A[t.spos[s]] ^= mul(x.mu, S[s]);
      x.terms(t, [&](K k, u32 q) { A[q] ^= k; });
      return;
    }
    K *a = o[id].data();
    for (u32 r = (u64)t.nrows * id / n; r < (u64)t.nrows * (id + 1) / n; r++)
      for (int c = 0; c < (t.rc[r] < 5 ? NS : 1); c++) {
        K nu = mul(x.nur(t.ri[r]), x.cf[c][t.rc[r]]);
        u32 f = c * P.flip();
        for (u32 g = t.rp[r]; g < t.rp[r + 1]; g++) {
          K y = mul(nu, S[t.gs[g] + c * t.HS]);
          for (u32 i = t.g1[g]; i < t.g1[g + 1]; i++) a[t.p1[i] ^ f] ^= y;
          for (u32 i = t.gk[g]; i < t.gk[g + 1]; i++) a[t.pk[i] ^ f] ^= mul(y, t.kk[i]);
        }
      }
  });
  xsum(o, A);
}
static K IVK[2];
static void compile() {
  P.init();
  for (u64 q : {3ULL, 5ULL, 17ULL, 257ULL, 641ULL, 65537ULL, 274177ULL, 6700417ULL, 67280421310721ULL})
    if (kpow(2, ~(K)0 / q) == 1) DIE("X is not primitive");
  for (int i = 0; i < 32; i++) GI[i] = inv(sqr(GRC[i]));
  C.init();
  PN = PT = PX = Prog();
  mknode(PN);
  mktop(PX, 1);
  mktop(PT, 0);
  TB = Tab();
  TB.build(PN);
  // IVK, the digest of the index (idx on the page): a hash chain over the format and the node table TB
  vector<u8> d;
  auto ad = [&](const void *p, size_t n) {
    u64 l = n;
    d.insert(d.end(), (u8 *)&l, (u8 *)&l + 8);
    d.insert(d.end(), (u8 *)p, (u8 *)p + n);
  };
  ad(&P, (char *)&P.D - (char *)&P);
  {
    auto &t = TB;
    for (auto v : {&t.spos, &t.rp, &t.gs, &t.g1, &t.gk, &t.p1, &t.pk}) ad(v->data(), 4 * v->size());
    ad(t.kk.data(), 16 * t.kk.size());
    for (auto &e : t.ce) ad(&e, 64);
    for (auto &e : t.dset) ad(&e, 128);
    ad(t.Y, sizeof t.Y);
    ad(t.Zt, sizeof t.Zt);
    for (auto &r : t.T) ad(r, 4 * P.NT);
    ad(t.val, sizeof t.val);
    ad(t.pub, 44);
    ad(t.mk, 20 * NS);
    if (SB > 1)
      ad(t.ri.data(), 4 * t.nrows);
    else
      ad(vector<u16>(t.ri.begin(), t.ri.end()).data(), 2 * t.nrows);
    ad(t.rc.data(), t.nrows);
  }
  d.resize((d.size() + 127) & ~127);
  K x[10] = {};
  auto lg = logf_;
  logf_ = 0;
  hash1(x, 0, 8, H0);
  for (size_t i = 0; i < d.size(); i += 128) {
    memcpy(x, &d[i], 128);
    hash1(x, TIV | i >> 7, 2, x + 8);
  }
  logf_ = lg;
  IVK[0] = x[8];
  IVK[1] = x[9];
}
