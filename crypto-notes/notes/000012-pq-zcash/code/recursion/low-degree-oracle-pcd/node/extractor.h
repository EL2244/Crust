// extractor.h: extractor that reads the log of cube calls only (no call of f, no prover state)
#pragma once
#include "step.h"
#include <unordered_map>
#include <set>
struct Rec {
  K x[10], y[8];
  u32 tag;
  int J;
};
static vector<Rec> LOG;
static std::mutex LM;
static int LSTR = 1;
static u64 LALL;
static void logger(const K *x, u32 tag, const K *y, int J, int bulk) {
  std::lock_guard<std::mutex> l(LM);
  LALL++;
  if (bulk && (int)(tag >> 19 & 63) >= LSTR) return;
  Rec r;
  memcpy(r.x, x, 160);
  memcpy(r.y, y, 16 * J);
  r.tag = tag;
  r.J = J;
  LOG.push_back(r);
}
struct Ex {
  std::unordered_multimap<u64, u32> by, bx;
  std::set<Dg> seen;
  int nodes = 0, leaves = 0, bad = 0, depth = 0;
  u64 gates = 0, fitn = 0;
  VK secrets;
  static u64 hx(const K *x, u32 t) {
    u64 h = t;
    const u64 *p = (const u64 *)x;
    for (int i = 0; i < 20; i++) h = (h ^ p[i]) * 0x9e3779b97f4a7c15ULL, h ^= h >> 29;
    return h;
  }
  Ex() {
    for (u32 i = 0; i < LOG.size(); i++)
      if (!fw(LOG[i].x, LOG[i].tag, LOG[i].J))
        by.insert({(u64)LOG[i].y[0] ^ LOG[i].tag, i}), bx.insert({hx(LOG[i].x, LOG[i].tag), i});
  }
  const Rec *fw(const K *x, u32 t, int J) {
    auto r = bx.equal_range(hx(x, t));
    for (auto i = r.first; i != r.second; ++i) {
      const Rec &e = LOG[i->second];
      if (e.tag == t && e.J >= J && !memcmp(e.x, x, 160)) return &e;
    }
    return 0;
  }
  const Rec *bk(const K *d, u32 t) {
    auto r = by.equal_range((u64)d[0] ^ t);
    for (auto i = r.first; i != r.second; ++i) {
      const Rec &e = LOG[i->second];
      if (e.tag == t && e.y[0] == d[0] && e.y[1] == d[1]) return &e;
    }
    return 0;
  }
  typedef std::unordered_map<u32, VK> Cols;
  void walk(const Shape &h, int q, int tp, int lev, u32 dg, int v0, int v1, const K *d, Cols &o) {
    u32 ex = dg | tp << 18;
    if (lev) {
      const Rec *r = bk(d, h.tag(h.nblk() + lev - 1, q) | ex);
      if (r)
        for (int i = 0; i < 5; i++)
          walk(h, q, tp, lev - 1, dg | i << 3 * (lev - 1), lev <= 3 ? 5 * v0 + i : 0, lev > 3 ? 5 * v1 + i : v1,
               r->x + 2 * i, o);
      return;
    }
    VK c(h.nrow);
    for (int k = h.nblk() - 1; k >= 0; k--) {
      const Rec *r = bk(d, h.tag(k, q) | ex);
      if (!r) return;
      for (int j = 0; j < 10; j++) {
        int w = h.rowof(k, j);
        if (w >= 0) c[w] = r->x[j];
      }
      d = r->x + 8;
    }
    o[(q + h.off) << h.ib() | tp << (7 + VB[h.d1]) | v1 << 7 | v0] = c;
  }
  Cols tree(int k, const K *v) {
    Cols o;
    const Shape &h = P.sh[k];
    for (int t = 0; t < h.ntop(); t++) {
      K d[2] = {v[XV.tp[k][2 * t]], v[XV.tp[k][2 * t + 1]]};
      walk(h, t >> h.tb, t & ((1 << h.tb) - 1), h.nlev(), 0, 0, 0, d, o);
    }
    return o;
  }
  // decoder. pts: fitting points with full columns (w words). Takes k+2e of them, finds the <= e wrong columns on a
  // combination of all rows (syndromes, Berlekamp-Massey), interpolates rows r0..r0+R-1 on k right ones. out[2^lg][R] =
  // coefficients.
  int tamper = 0, nerr = 0;
  static void binv(K *a, size_t n, K *t) {
    K s = 1;
    for (size_t i = 0; i < n; i++) t[i] = s, s = mul(s, a[i]);
    s = inv(s);
    for (size_t i = n; i--;) {
      K x = mul(s, t[i]);
      s = mul(s, a[i]);
      a[i] = x;
    }
  }
  static VK bary(const VK &x) {
    int n = x.size();
    VK u(n), t(n);
    pool.run(64, [&](int id, int) {
      for (int i = id; i < n; i += 64) {
        V4 p = vbc(1), xi = vbc(x[i]);
        K s = 1, q[4];
        int j = 0;
        for (; j + 4 <= n; j += 4)
          if (j >> 2 != i >> 2)
            p = vmul(p, xi ^ vld(&x[j]));
          else
            for (int l = j; l < j + 4; l++)
              if (l != i) s = mul(s, x[i] ^ x[l]);
        for (; j < n; j++)
          if (j != i) s = mul(s, x[i] ^ x[j]);
        vst(q, p);
        u[i] = mul(mul(s, q[0]), mul(q[1], mul(q[2], q[3])));
      }
    });
    binv(u.data(), n, t.data());
    return u;
  }
  bool decode(vector<std::pair<u32, VK>> &pts, int k, int e, int r0, int R, int lg, K *out) {
    int n = k + 2 * e, w;
    if ((int)pts.size() < n) return 0;
    pts.resize(n);
    w = pts[0].second.size();
    VK x(n), c(w), y(n), S(2 * e);
    c[0] = 1;
    for (int i = 1; i < w; i++) c[i] = rk();
    for (int i = 0; i < n; i++) x[i] = om(pts[i].first);
    VK u = bary(x);
    for (int i = 0; i < n; i++) y[i] = mul(u[i], dot(c.data(), pts[i].second.data(), w));
    for (int j = 0; j < 2 * e; j++) {
      K s = 0;
      for (int i = 0; i < n; i++) s ^= y[i], y[i] = mul(y[i], x[i]);
      S[j] = s;
    }
    VK C_ = {1}, B_ = {1};
    int L = 0, m = 1;
    K b = 1;
    for (int i = 0; i < 2 * e; i++) {
      K d = S[i];
      for (int j = 1; j <= L && j < (int)C_.size(); j++) d ^= mul(C_[j], S[i - j]);
      if (!d) {
        m++;
        continue;
      }
      VK T = C_;
      K f = mul(d, inv(b));
      C_.resize(std::max(C_.size(), B_.size() + m), 0);
      for (size_t j = 0; j < B_.size(); j++) C_[j + m] ^= mul(f, B_[j]);
      if (2 * L <= i)
        L = i + 1 - L, B_ = T, b = d, m = 1;
      else
        m++;
    }
    if (L > e) return 0;
    C_.resize(L + 1, 0);
    vector<int> g;
    int bad = 0;
    for (int i = 0; i < n; i++) {
      K s = 0;
      for (int j = 0; j <= L; j++) s = mul(s, x[i]) ^ C_[j];
      if (s)
        g.push_back(i);
      else
        bad++;
    }
    if (bad != L) return 0;
    nerr += L;
    g.resize(k);
    VK xs(k);
    for (int i = 0; i < k; i++) xs[i] = x[g[i]];
    u = bary(xs);
    vector<VK> v(R, VK(k));
    for (int r = 0; r < R; r++)
      for (int i = 0; i < k; i++) v[r][i] = r0 + r < w ? mul(u[i], pts[g[i]].second[r0 + r]) : 0;
    u32 ob = 1 << 22;
    pool.run(64, [&](int id, int) {
      VK d(4 * k), t(4 * k), col(k);
      for (u32 p = 4 * id; p < 1u << lg; p += 256) {
        K tp[4], q[4];
        for (int l = 0; l < 4; l++) tp[l] = om(ob + p + l);
        V4 T = vld(tp), s = vbc(1);
        for (int i = 0; i < k; i++) {
          vst(&t[4 * i], s);
          s = vmul(s, T ^ vbc(xs[i]));
        }
        s = vbc(1);
        for (int i = k; i--;) {
          vst(&d[4 * i], vmul(s, vld(&t[4 * i])));
          s = vmul(s, T ^ vbc(xs[i]));
        }
        for (int r = 0; r < R; r++) {
          VAcc a;
          for (int i = 0; i < k; i++) a.mac(vld(&d[4 * i]), vbc(v[r][i]));
          vst(q, a.get());
          for (int l = 0; l < 4; l++) out[(p + l) * R + r] = q[l];
        }
      }
    });
    ifft(out, R, lg, ob);
    return 1;
  }
  // points whose columns exist in all trees and fit the word d (len coefficients) under the fold zm
  vector<std::pair<u32, VK>> fit(vector<Cols> &c, const VK &zm, const K *d, int len, int lg) {
    vector<u32> ix;
    for (auto &e : c[0]) ix.push_back(e.first);
    std::sort(ix.begin(), ix.end());
    vector<std::pair<u32, VK>> r;
    VK ev;
    u32 cur = NO;
    for (u32 i : ix) {
      VK a;
      size_t k = 0;
      for (; k < c.size(); k++) {
        auto e = c[k].find(i);
        if (e == c[k].end()) break;
        a.insert(a.end(), e->second.begin(), e->second.end());
      }
      if (k < c.size()) continue;
      if (i >> lg != cur) {
        cur = i >> lg;
        ev.assign(1 << lg, 0);
        memcpy(ev.data(), d, 16 * len);
        fft(ev.data(), 1, lg, cur << lg);
      }
      if (dot(a.data(), zm.data(), a.size()) == ev[i & ((1 << lg) - 1)]) r.push_back({i, a});
    }
    // tests only: wrong columns that fit
    for (int i = 0; i < tamper; i++) {
      VK &a = r[7 * i + 3].second;
      K f = rk();
      a[0] ^= mul(f, zm[1]);
      a[1] ^= mul(f, zm[0]);
    }
    return r;
  }
  bool go(const VK &pf, int dep, VK *list = 0) {
    VK v(PT.nv);
    Io io;
    io.s[0] = pf.data();
    io.n[0] = pf.size();
    io.psi = psiq;
    io.ask = 0;
    io.H = [&](const K *x, u32 t, int J, K *y) {
      auto r = fw(x, t, J);
      if (r) memcpy(y, r->y, 16 * J);
      return r != 0;
    };
    v[1] = IVK[0];
    v[2] = IVK[1];
    if (PT.run(io, v.data())) return ++bad, puts("ex: proof not in log"), 0;
    if (!seen.insert({v[XV.last], v[XV.last + 1]}).second) return 1;
    nodes++;
    depth = std::max(depth, dep);
    K zm[64], z[6];
    VK D1(1 << P.cb), d2(512, 0), W((size_t)P.kd << P.lw, 0);
    {
      vector<Cols> c = {tree(3, v.data())};
      for (int i = 0; i < P.fb; i++) z[i] = v[XV.zc[i]];
      tensor(zm, P.fb, 0, z, 1);
      for (int i = 0; i < P.k1; i++) d2[i] = v[XV.D2[i]];
      auto p = fit(c, VK(zm, zm + (1 << P.fb)), d2.data(), P.k1, 9);
      if (!decode(p, P.k1, P.fb * P.e1, 0, 1 << P.fb, 9, D1.data())) return ++bad, puts("ex: level 1"), 0;
    }
    {
      vector<Cols> c;
      VK m, a(P.wW << P.cb);
      for (int i = 0; i < 6; i++) z[i] = v[XV.zr[i]];
      tensor(zm, 6, 0, z, 1);
      for (int k = 0; k < 3; k++)
        c.push_back(tree(k, v.data())), m.insert(m.end(), zm + P.row0(k), zm + P.row0(k) + P.sh[k].nrow);
      auto p = fit(c, m, D1.data(), P.k0, P.cb);
      fitn = p.size();
      if (!decode(p, P.k0, 6 * P.e0, 0, P.wW, P.cb, a.data())) return ++bad, puts("ex: level 0"), 0;
      for (int i = 0; i < P.kd; i++)
        for (int r = 0; r < P.wW; r++) W[i << P.lw | r] = a[P.wW * i + r];
    }
    if (TB.badrows(W.data()) || W[TB.pub[0]] != 1 || W[TB.pub[1]] != IVK[0] || W[TB.pub[2]] != IVK[1])
      return ++bad, puts("ex: rows"), 0;
    for (int i = 0; i < 8; i++)
      if (W[TB.pub[3 + i]] != v[TOPX[i]]) return ++bad, puts("ex: statement"), 0;
    for (int i = 0; i < P.n1 * P.G; i++) {
      const Cellt &e = TB.ce[i];
      K x[10];
      for (int j = 0; j < 10; j++) x[j] = W[P.cell(i % P.n1, i / P.n1, j)];
      int J = P.wide(i / P.n1) ? 8 : 2;
      auto r = fw(x, TB.tagw(e, W.data()), J);
      if (!r) return ++bad, printf("ex: gate %d not in log\n", i), 0;
      for (int j = 0; j < J; j++)
        if (r->y[j] != W[e.y[j]]) return ++bad, puts("ex: false gate"), 0;
      gates++;
    }
    for (int n = 0; n < 2 * NS; n++) {
      K t[64];
      for (int i = 0; i < P.NT; i++) t[i] = W[TB.T[n][i]];
      if (psi1(t) != W[TB.val[n]]) return ++bad, puts("ex: table row"), 0;
    }
    VK s[NS + 1];
    auto w = [&](u32 x) { return W[TB.pos[x]]; };
    for (auto &o : PN.ops)
      if (w(PN.unit[o.sec])) {
        if (o.t == IN) s[o.x].push_back(w(o.v));
        if (o.t == INB) {
          K a = 0;
          for (u32 i = 0; i < o.e0; i++) a ^= mul(w(o.v + i), BAS[i]);
          s[o.x].push_back(a);
        }
        if (o.t == PLACE)
          for (int i = 0; i < 5; i++)
            if (!w(PN.aux[o.x + 2 + i])) s[o.e0].push_back(w(o.v + 2 * i)), s[o.e0].push_back(w(o.v + 2 * i + 1));
      }
    for (int c = 0; c < NS; c++)
      if (TB.fl(c, 1, W.data())) {
        if (!go(s[c], dep + 1)) return 0;
      } else if (s[c].size())
        leaves++, secrets.insert(secrets.end(), s[c].begin(), s[c].end());
    return 1;
  }
};
