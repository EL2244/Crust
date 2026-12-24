// commit_verifier.h: verifier of the child's commitment, on forms.h
#pragma once
#include "forms.h"
#include "commit.h"
static u64 ch(int i) { return pcs_cheat == i; } // test hook: is planted fault i switched on?
static VF tenf(const F *r, int n, int len = 1 << 30) {
  VF o = {F(1)};
  for (int b = 0; b < n; b++)
    for (int i = 0, m = o.size(); i < m && o.size() < len; i++) o.push_back(mul(o[i], r[b]));
  return o;
}
static F alu(u32 b, const F &x, const F &Y) {
  u64 *p = &cx.at(b), a = x.v.a[0], y = Y.v.a[0];
  p[22] = a;
  p[23] = y;
  p[24] = a + y ^ a ^ y;
  p[25] = a + y < a;
  p[26] = a & y;
  if (trace) trace->push_back({'a', b});
  az(wd(b | 22) + x, "tie");
  az(wd(b | 23) + Y, "tie");
  return wd(b | 26);
}
static F rcv(VT &t, VF &e, int n, int w) {
  if (!w) return t.recv(e, n);
  VF m;
  F r = t.recvw(m, 3 * n + 1);
  e.clear();
  for (int i = 0; i < n; i++) e.push_back(pk3(m[3 * i], m[3 * i + 1], m[3 * i + 2]));
  az(alu(t.lq, t.gw, F((u64)(1ull << w) - 1)), "grind");
  return r;
} // n values and a nonce; w ground bits
static F srnd(VT &t, F &c, int w) {
  VF e;
  F r = rcv(t, e, 2, w);
  c = mul(r, mul(r, e[1], c), e[0]);
  return r;
}
static F evt(const VF &f, vector<VF> &tt, int i = 0) {
  if (f.size() == 1) return f[0];
  VF o;
  int n = tt[i].size();
  for (int a = 0; a < f.size(); a += n) o.push_back(dot(&f[a], &tt[i][0], std::min<int>(n, f.size() - a)));
  return evt(o, tt, i + 1);
} // f at a tensor given in groups
static void each(int t, std::function<void(int)> f) {
  for (int g = 0; g + 4 <= t; g += 4) rep([&](int c) { f(g + c); });
  for (int j = t & ~3; j < t; j++) f(j);
}
static F sumd(int t, VF &a, VF &b) {
  F s;
  VF p(4);
  if (t > 3)
    rep([&](int c) {
      VF x, y;
      for (int j = c; j < (t & ~3); j += 4) x.push_back(a[j]), y.push_back(b[j]);
      p[c] = dot(x, y);
    });
  for (auto &x : p) s += x;
  return dot(&a[t & ~3], &b[t & ~3], t & 3, s);
}
static VF barf(const VF &x) {
  VF w, o;
  for (auto &e : x)
    for (int j = 0; j < 3; j++) w.push_back(co(e, j));
  int n = w.size();
  vector<VF> a(4, VF(n)), b = a;
  rep([&](int k) {
    for (int i = 0; i < n; i += 3) {
      F y = a[k][i] = hint(E(ksq(w[i].v.a[0], 8 * k + 1), ksq(w[i + 1].v.a[0], 8 * k + 1), ksq(w[i + 2].v.a[0], 8 * k + 1)));
      for (int j = 1; j < 8; j++) {
        F z = hint(E(ksq(y.v.a[0], 1), ksq(y.v.a[1], 1), ksq(y.v.a[2], 1)));
        azm(y, y, pk3(co(z, 0), co(z, 2), co(z, 1) + co(z, 2)), "bar");
        y = z;
      }
      b[k][i] = y;
    }
  }); // 32 squarings of each coordinate
  for (int i = 0; i < n; i += 3) {
    for (int k = 0; k < 4; k++) {
      F y = k ? b[k - 1][i] : x[i / 3], z = a[k][i];
      azm(y, y, pk3(co(z, 0), co(z, 2), co(z, 1) + co(z, 2)), "bar");
    }
    o.push_back(mat(b[3][i]));
  }
  return o;
}
struct Pcv {
  Fmt Fm;
  Shape S;
  VF top[4], g[4], s0[4];
  F c, mk;
  VF r0;
  Pcv(Fmt f, Shape s) : Fm(f), S(s) {}
  F commit(VT &t, F m) {
    if (TAGS) mk = m;
    return t.recvw(top[0], 4 * S.t[0] << cap(S.d[0]));
  } // m (one top word, absorbed earlier by the caller): mask of the low LR-4 index bits
  void query(VT &t, int l, F gam, VF cr) {
    int n = S.t[l], d = S.d[l], per = S.per(l), w = S.w[l];
    F gw = t.gw;
#ifdef EXTRACT
    EX_.mk = mk.v.a[0];
    EX_.r0 = r0[0].v;
    EX_.top[l].clear();
    EX_.cr[l].clear();
    for (auto &x : top[l]) EX_.top[l].push_back(x.v.a[0]);
    for (auto &x : cr) EX_.cr[l].push_back(x.v);
#endif
    VF cw, V(n), idx(n), cs(4), ck(4), im(n), cb_(n);
    int jm = TAGS ? Fm.LR - 4 : 0;
    u64 hi = (1 << d) - (1 << jm);
    vector<u32> b0(n), b1(n), b2(n), e(n);
    for (int j = 0; 8 * j < S.nw(l); j++)
      for (auto &x : t.sqz(j)) {
        cw.push_back(x);
        if (cw.size() > S.nw(l) && (cw.size() - 1) % 8 > 3) cx.row({0, {x, F(), F()}});
      }
    g[l].resize(n);
    s0[l].resize(n);
    E gv = gam.v;
    rep([&](int k) {
      cs[k] = hintk(om((u64)k << d) ^ ch(9));
      if (TAGS) ck[k] = hintk((u64)k << d);
      g[l][k] = hint(gv = gv * gam.v);
    });
    for (int k = 0; k < 4; k++)
      az(pk3(cs[k] + F(om((u64)k << d)), ck[k] + F((u64)k * TAGS << d), F()), "stratum"), azm(k ? g[l][k - 1] : gam, gam, g[l][k], "gam");
    F g4 = mat(g[l][2]);
    VF cb, gb(n), Vb(n);
    F h4;
    if (!l) {
      VF y(r0.begin() + 1, r0.end());
      y.push_back(gam);
      y = barf(y);
      cb = tenf(&y[0], y.size() - 1, w);
      F h = y.back();
      rep([&](int k) { gb[k] = hint(bar(g[0][k].v)); });
      for (int k = 0; k < 4; k++) azm(k ? gb[k - 1] : h, h, gb[k], "gam");
      h4 = mat(gb[2]);
    }
    const u64 v0 = LF0 | 3ull << 57, c1 = 15ull << 57, c2 = 51ull << 57;
    each(n, [&](int j) {
      u64 x = cw[j / per].v.a[0] >> j % per * d & (1 << d) - 1;
      if (pcs_cheat == 5) x ^= 1;
      u64 xo = x & ~(hi | mk.v.a[0] ^ pcs_cheat == 8);
      x ^= xo;
      F tp;
      u32 pv = 0;
      VF u;
      for (int a = 0; a < ncol(w); a++) {
        Call q;
        for (int i = 0; i < 12; i++) {
          int o = i < 4 ? wK + i : wM + i - 4;
          if (a && i < 4) q.tie(o, wd(pv | wOUT + i), "chain");
          else if (u.size() < w) q.set(o, rd()), u.push_back(q.w(o));
          else q.set(o, 0);
        }
        if (TAGS && !a) q.set(wT, TG(K_COL, l, 0) | (u64)j << d | x), tp = q.w(wT) + F(TG(K_COL, l, 0));
        else q.tie(wT, tp + F(TG(K_COL, l, a)), "tag");
        q.tie(wLF, F(LF0));
        q.run();
        pv = q.b;
        if (a < 3) (a ? a > 1 ? b2 : b1 : b0)[j] = pv;
      }
      im[j] = tp;
      F tq;
      auto node = [&](int tg, int a, int ar, u64 z) {
        Call q;
        for (int i = 0; i < 4; i++) q.tie(wCUR + i, wd(pv | wOUT + i), "cur");
        for (int s = 0; s < 3; s++)
          for (int i = 0; i < 4; i++) q.set((s ? wM + 4 * s - 4 : wK) + i, s == a ? cx.at(pv | wOUT + i) : s < ar ? rd() : 0);
        if (TAGS) q.set(wT, TG(K_NODE, l, tg) | (u64)j << d | z | ch(10) << 31), tq = q.w(wT) + F(TG(K_NODE, l, tg));
        else q.tie(wT, F(TG(K_NODE, l, tg)));
        q.set(wLF, v0 ^ (a ? a > 1 ? c2 : c1 : 0));
        if (pcs_cheat == 7 && tg == 1) q.set(wLF, LF0);
        q.run();
        pv = q.b;
        return q.w(wLF);
      };
      F s = cx.cp < 0 ? F(om((u64)j << d)) : F(om((u64)(j & ~3) << d)) + cs[j & 3], id;
      auto bit = [&](const F &b, int h) {
        s += sc(b, E(CB[h]));
        id += sc(b, E(1ull << h));
      };
      auto lk = [&] {
        if (TAGS) az(tq + id + tp, "tag"), tp = tq, id = F();
      };
      for (int h = d, G = 0; h > cap(d); G++)
        if (h < 3) {
          h--;
          F y = node(2 * G, x >> h & 1, 2, x & (1 << h) - 1) + F(v0);
          azm(y, y + F(c1), F(), "bit");
          bit(sc(y, E(kinv(c1))), h);
          lk();
        } else {
          h -= 3;
          int k = x >> h & 7;
          F p = hintk(k >> 2), q = hintk(k >> 1 & 1), r = hintk(k & 1), B = pk3(p, q, r);
          azm(B, B, pk3(p, r, q + r), "bit");
          F lo = node(2 * G, k % 4 == 3 ? k / 4 : k % 4, 3, x & (1 << h) - 1 | (k % 4 == 3 ? 5 : k / 4) << h), tl = tq,
            up = node(2 * G + 1, k % 4 == 3 ? 2 : k / 4, 3, x & (1 << h) - 1), T = lo + up + sc(q, E(c2)) + sc(p + r, E(c1));
          azm(q, sc(r, E(c1)), T, "sel");
          azm(p + F(5), T, up + F(v0) + sc(p, E(c1)), "sel");
          bit(p, h + 2);
          bit(q, h + 1);
          bit(r, h);
          if (TAGS) az(sc(up + F(v0), E(km(kinv(c1), 1 << h))) + tq + tl, "tag");
          lk();
        }
      if (cap(d)) {
        F b = cb_[j] = hintk(x & 1);
        azm(b, b, b, "bit");
        bit(b, 0);
      }
      if (TAGS) {
        az((cx.cp < 0 ? F((u64)j << d) : F((u64)(j & ~3) << d) + ck[j & 3]) + id + tp, "tag");
        id = F();
        for (int h = 0; h < jm; h += 3) {
          F o[3];
          for (int i = 0; i < 3 && h + i < jm; i++) bit(o[i] = hintk(xo >> h + i & 1), h + i);
          F B = pk3(o[0], o[1], o[2]);
          azm(B, B, pk3(o[0], o[2], o[1] + o[2]), "bit");
        }
      } // masked-off bits enter the point only
      e[j] = pv;
      s0[l][j] = mat(s, 1);
      idx[j] = mat(id, 1);
      if (j > 3) g[l][j] = mul(g[l][j - 4], g4);
      VF y = u;
      if (l) {
        y.clear();
        for (int i = 0; i < w; i += 3) y.push_back(pk3(u[i], u[i + 1], u[i + 2]));
      }
      V[j] = dot(cr, y);
      if (!l) {
        Vb[j] = dot(cb, y);
        if (j > 3) gb[j] = mul(gb[j - 4], h4);
      }
    });
    for (int j = 0; j < n; j++)
      if (cap(d)) {
        F *p = &top[l][8 * j];
        auto o = [&](int i) { return wd(e[j] | wOUT + i) + p[i]; };
        azm(cb_[j], pk3(p[0] + p[4], p[1] + p[5], p[2] + p[6]), pk3(o(0), o(1), o(2)), "top");
        azm(cb_[j], p[3] + p[7], o(3), "top");
      } else
        for (int i = 0; i < 4; i++) az(wd(e[j] | wOUT + i) + top[l][4 * j + i], "top");
    for (int a = 0; a < S.nw(l); a++) {
      F s, y;
      u64 rp = 0;
      int k = std::min(per, n - a * per);
      for (int i = 0; i < k; i++) {
        s += sc(idx[a * per + i], E(1ull << i * d));
        rp |= 1ull << i * d;
        if (TAGS) y += sc(im[a * per + i] + F((u64)(a * per + i) << d), E(1ull << i * d));
      }
      if (TAGS) {
        F z = alu(b2[a * per], cw[a], sc(mk + F(hi), E(rp)));
        az(y + z, "mask");
      }
      az(s + y + (k * d == 64 ? cw[a] : alu(b0[a * per], cw[a], F((u64)(1ull << k * d) - 1))), "index");
    }
    az(alu(b1[0], gw, F((u64)(1ull << S.g[l]) - 1)), "grind");
    if (TAGS && !l) az(alu(b1[1], mk, F(-(u64)1 << jm)), "range");
    F p = sumd(n, g[l], V);
    c += p;
    if (!l) c = mul(r0[0] + F(BT[32]), p + barf({sumd(n, gb, Vb)})[0], c);
  }
  void open(VT &t, const VF &pt, const F &v) {
    int nb = 5 + Fm.LJ, m = S.m[0], J = S.nl - 1, nv = nb + m;
    VF u(nv + 1), r(nv + 1), s;
    F C(1); // variables: coefficient bits 0..m-1, row bits, sig
    for (int b = 0; b < nv; b++) {
      const F &x = pt[b >= m ? 5 + b - m : b < Fm.LR ? 5 + nb + S.LS + Fm.LR - 1 - b : 5 + nb + b - Fm.LR];
      u[b] = hint(x.v * inv(x.v + E(1)));
      azm(u[b], x + F(1), x, "norm");
      C = mul(C, x + F(1));
    }
    F sg = u[nv] = rcv(t, s, 32, S.wr);
    {
      VF lo = eqf(&pt[0], 3), hi = eqf(&pt[3], 2), p;
      for (int i = 0; i < 7; i++) lo[i] = mat(lo[i]);
      for (int i = 0; i < 4; i++) p.push_back(dot(&lo[0], &s[8 * i], 8));
      azm(dot(hi, p), C, v, "value");
    }
    auto cf = [](int z, int o, int j) {
      u64 a = 1;
      for (int b = 0; b < 3; b++)
        if (z >> b & 1) a = km(a, GI[o + b][j]);
      return E(a);
    };
    VF md(32);
    for (int i = 0; i < 32; i++) {
      F a;
      for (int z = 0; z < 8; z++) a += sc(s[i / 8 * 8 + z], cf(z, 0, i % 8));
      md[i] = mat(a);
    }
    c = F();
    for (int j = 32; j--;) {
      F y;
      for (int z = 0; z < 4; z++) y += sc(md[8 * z + j % 8], cf(z, 3, j));
      c = dot(VF{c, y}, VF{c, sg});
    }
    for (int b = nv; b-- > m;) r[b] = srnd(t, c, S.wf);
    r0.assign(r.begin() + m, r.begin() + nv);
    VF cr = tenf(&r[m + 1], nb - 1, S.nr[0]), w, zt(J + 1), zg(J + 1);
    F gam;
    long k = S.k[J];
    for (int l = 1; l <= J; l++) {
      zt[l] = t.recvw(top[l], 4 * S.t[l] << cap(S.d[l]));
      gam = zg[l] = t.recvw(w, 4);
      c = mul(gam, pk3(w[0], w[1], w[2]), c);
      query(t, l - 1, gam, cr);
      for (int b = 0; b < S.fb[l]; b++) r[--m] = srnd(t, c, S.wf);
      cr = tenf(&r[m], S.fb[l], S.nr[l]);
    }
    VF f;
    gam = t.recvw(w, 3 * k + 1);
    for (int i = 0; i < k; i++) f.push_back(pk3(w[3 * i], w[3 * i + 1], w[3 * i + 2]));
#ifdef EXTRACT
    EX_.f.clear();
    for (auto &x : f) EX_.f.push_back(x.v);
#endif
    query(t, J, gam, cr);
    for (int b = m; b--;) r[b] = srnd(t, c, 0);
    F A;
    {
      vector<VF> st(4, VF(nv + 1)), en = st;
      VF o(4);
      vector<E> x;
      for (auto &y : u) x.push_back(y.v);
      rep([&](int k) {
        VF y, a, z;
        for (auto &e : x) y.push_back(hint(e));
        st[k] = y;
        for (int j = 0; j < 8; j++) {
          if (j)
            for (auto &e : y) e = mul(e, e);
          F p = y[nv];
          for (int b = 1; b < nv; b++) p = mul(p, y[b] + r[b]);
          a.push_back(p);
          z.push_back(y[0] + r[0]);
        }
        en[k] = y;
        o[k] = dot(a, z);
        for (int b = 0; b <= nv; b++) x[b] = y[b].v * y[b].v;
      });
      for (int k = 0; k < 4; k++) {
        A += o[k];
        for (int b = 0; b <= nv; b++)
          if (k) azm(en[k - 1][b], en[k - 1][b], st[k][b], "conj");
          else az(st[0][b] + u[b], "conj");
      }
    }
    for (int l = 1; l <= J; l++) {
      F p = zg[l], x = zt[l];
      for (int b = 0; b < S.m[l - 1]; b++) {
        if (b) x = mul(x, x, x);
        p = mul(p, x + r[b]);
      }
      A += p;
    }
    vector<VF> tt;
    for (int b = 0; b < m; b += 3) tt.push_back(tenf(&r[b], std::min(3, m - b)));
    for (int l = 0; l <= J; l++) {
      int n = S.t[l];
      VF a(n), z(n);
      each(n, [&](int j) {
        F p = g[l][j];
        VF x = {s0[l][j]};
        for (int b = 1; b < S.m[l]; b++) {
          x.push_back(mulk(x[b - 1], x[b - 1], x[b - 1]));
          p = mul(p, x[b - 1] + r[b - 1]);
        }
        a[j] = p;
        z[j] = x.back() + r[S.m[l] - 1];
      });
      A += sumd(n, a, z);
    }
    dot(VF{evt(f, tt)}, VF{A}, c, "final");
  }
};
