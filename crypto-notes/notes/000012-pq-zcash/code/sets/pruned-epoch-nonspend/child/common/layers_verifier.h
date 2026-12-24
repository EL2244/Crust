// layers_verifier.h: verifier of the layers on forms.h
#pragma once
#include "forms.h"
#include "layers.h"
struct LF_ {
  VF c, ey, zl, zh;
}; // c[0] = coin c (weights c^(x+1)); factors of the pulled-back table
static VF eq8(const F *r) {
  VF t = eqf(r, 2), o(8);
  o[4] = r[2];
  for (int i = 4; i--;) {
    if (i) o[4] += o[i + 4] = mul(t[i], r[2]);
    o[i] = t[i] + o[i + 4];
  }
  return o;
}
static VF sc8(VF a) {
  for (int i = 0; i < 8; i++)
    for (int b = 0; b < 3; b++) a[i] = sc(a[i], i >> b & 1 ? IA1 : IA0);
  return a;
}
// (1/c) <U, lane (x) qh (x) ql> with al(x,y) = lane(x,y) + col(x-1), col(x) = sum_y lane(x,y)
static F tab0(const LF_ &f, const VF &al, const VF &col, const VF &ql, const VF &qh) {
  F L[8][2], H[8], cr[64];
  int hv[64] = {};
  for (int o = 0; o < 8; o++) {
    L[o][0] = dot(&ql[0], &f.zl[o], 8 - o);
    if (o) L[o][1] = dot(&ql[8 - o], &f.zl[0], o);
    VF t;
    for (int i = 0; i < 8; i++) t.push_back(f.zh[i + o & 7]);
    H[o] = dot(qh, t);
  }
  auto co_ = [&](int o) {
    o &= 63;
    if (!hv[o]++) cr[o] = dot({L[o & 7][0], L[o & 7][1]}, {H[o >> 3], H[(o >> 3) + 1 & 7]});
    return cr[o];
  };
  F g;
  for (int y = 5; y--;) {
    VF a = {f.c[0]}, b = {g};
    for (int x = 0; x < 5; x++) {
      int l = x + 5 * y;
      F p = co_(RHO[l]), q = co_(RHO[l] + 1);
      a.push_back(f.ey[(2 * x + 3 * y) % 5]);
      b.push_back(dot({al[l], col[(x + 1) % 5]}, {p, q}));
    }
    g = dot(a, b);
  }
  return g;
}
static F tab(const LF_ &f, const VF &lane, const VF &ql, const VF &qh, F acc = F()) {
  VF col(5), al(25);
  for (int l = 0; l < 25; l++) col[l % 5] += lane[l];
  for (auto &x : col)
    if (x.big_(6)) x = mat(x);
  for (int l = 0; l < 25; l++) al[l] = lane[l] + col[(l + 4) % 5];
  return mul(f.c[0], tab0(f, al, col, ql, qh), acc);
}
// four layers are four copies; what differs or crosses copies is written as top rows. v is the sum of all increments
template <class T> static void topr(T f) {
  int c = cx.cp;
  cx.cp = -1;
  f();
  cx.cp = c;
}
static F rstep(VT &t, VF &e, int n, int cross) {
  VF m;
  F c;
  for (int i = 0, L = 3 * n; i < L; i += 8) {
    Call q;
    for (int j = 0; j < 4; j++)
      if (cross && !i) topr([&] { q.tie(wK + j, t.st[j]); });
      else q.tie(wK + j, t.st[j]);
    for (int j = 0; j < 8; j++)
      if (i + j >= L) q.set(wM + j, 0);
      else q.set(wM + j, rd()), m.push_back(q.w(wM + j));
    int la = i + 8 >= L;
    topr([&] { q.tie(wT, F(TG(K_STEP, t.n++))); });
    q.tie(wLF, F(LF0 | (u64)la << 63));
    q.run();
    t.lq = q.b;
    for (int j = 0; j < 4; j++) t.st[j] = q.w(wOUT + j);
    if (la) c = pk3(q.w(wCUR), q.w(wCUR + 1), q.w(wCUR + 2)), t.gw = q.w(wCUR + 3);
  }
  e.clear();
  for (int i = 0; i < n; i++) e.push_back(pk3(m[3 * i], m[3 * i + 1], m[3 * i + 2]));
  return c;
}
static LF_ lav(VT &t, VF &r, const VF &wl, F &v) {
  static_assert(NRD % 4 == 0);
  LF_ f;
  VF ta, tb;
  for (int g = NRD / 4; g--;)
    rep([&](int cp) {
      int ly = 4 * g + 3 - cp, top = ly == NRD - 1;
      VF A, B, h, a;
      F w;
      auto ad = [&](const F &x, const F &y) {
        A.push_back(x);
        B.push_back(y);
      };
      for (auto &x : r) {
        F c = rstep(t, h, 2, &x == &r[0]);
        ta.push_back(x);
        tb.push_back(h[0] + h[1]);
        ad(c, mul(c, h[1], h[0]));
        x = c;
      }
      auto r3 = [&] {
        F c = rstep(t, h, 3, 0);
        ad(c, mul(c, mul(c, h[2], h[1]), h[0]));
        w += sc(h[0] + h[1] + h[2], EY);
        return c;
      };
      F z[6];
      for (int i : {5, 4, 3, 0, 1, 2}) z[i] = r3();
      F yh = r3(), x1 = rstep(t, h, 6, 0), x2 = mul(x1, x1);
      {
        F q = dot({x1, x2}, {h[4], h[5]}, h[3]);
        q = dot({x1, x2}, {h[2], q}, h[1]);
        ad(x1, h[0]);
        ad(x2, q);
        for (int i = 0; i < 6; i++) w += sc(h[i], P3[i + 1]);
      }
      LF_ n, o;
      n.zl = eq8(z);
      n.zh = eq8(z + 3);
      VF p, ql = sc8(n.zl), qh = sc8(n.zh);
      F P, m1 = mul(x1, yh), m2 = mul(x2, yh);
      for (int y = 0; y < 5; y++) {
        const E *l = L3[y % 3];
        F e = sc(yh, l[0]) + sc(m1, l[1]) + sc(m2, l[2]);
        if (y < 3) e += F(l[0]) + sc(x1, l[1]) + sc(x2, l[2]);
        n.ey.push_back(e);
        p.push_back(sc(e, y < 3 ? IA0 : IA1));
        P += p[y];
      }
      F c = rstep(t, a, 5, 0), rc;
      n.c = {c};
      topr([&] {
        F s0, s1;
        u64 k = RC[24 - NRD + ly];
        for (int j = 0; j < 8; j++)
          if (k >> j & 1) s0 += n.zl[j];
        for (int j = 1; j < 8; j++)
          if (k >> 8 * j + 7 & 1) s1 += n.zh[j];
        F s;
        s.v = s0.v * n.zh[0].v + s1.v * n.zl[7].v;
        cx.cp = cp;
        rc = hint(off("iota") ? E() : s.v);
        cx.cp = -1;
        dot({s0, s1}, {n.zh[0], n.zl[7]}, rc, "iota");
      });
      VF T;
      for (int x = 0; x < 5; x++) T.push_back(dot({a[(x + 1) % 5], x ? F() : rc}, {a[(x + 2) % 5], n.ey[0]}, a[x] + a[(x + 2) % 5]));
      if (!off("cx")) {
        F c2 = mul(c, c), q = dot({c, c2}, {a[3], a[4]}, a[2]);
        ad(c, dot({c, c2}, {a[1], q}, a[0]));
      }
      auto cy = [&](VF &d, VF &s, int m) {
        d.resize(m);
        if (m > 7) d[0] = F(1);
        for (int i = m > 7; i < m; i++) {
          d[i] = hint(top ? E() : s[i].v);
          if (m > 7) d[0] += d[i];
          if (!top || m < 2) topr([&] { az(top ? d[i] : d[i] + s[i], "copy"); });
        }
      };
      cy(o.c, f.c, 1);
      cy(o.ey, f.ey, 5);
      cy(o.zl, f.zl, 8);
      cy(o.zh, f.zh, 8); // top layer: c = 0, the table term vanishes
      VF col, al;
      for (int x = 0; x < 5; x++) col.push_back(mul(T[x], P));
      for (int l = 0; l < 25; l++)
        al.push_back(l < 20 ? mul(T[l % 5], p[l / 5], col[(l + 4) % 5])
                            : col[l % 5] + col[(l + 4) % 5] + al[l - 5] + al[l - 10] + al[l - 15] + al[l - 20]);
      ad(o.c[0], off("tab") ? F() : tab0(o, al, col, ql, qh));
      v += dot(A, B, w);
      if (top)
        topr([&] {
          F l, m;
          VF u;
          for (int i = 0; i < 8; i++) l += sc(ql[i], E(1ull << i)), m += sc(qh[i], E(1ull << 8 * i));
          for (int x = 0; x < 5; x++) {
            VF q;
            for (int y = 0; y < 5; y++) q.push_back(wl[x + 5 * y]);
            u.push_back(dot(q, p));
          }
          ta.push_back(dot(u, T));
          tb.push_back(mul(l, m));
        });
      f = n;
    });
  v = dot(ta, tb, v);
  for (VF *q : {&f.ey, &f.zl, &f.zh})
    for (auto &x : *q)
      if (x.big_(3)) x = mat(x);
  for (auto &x : r) x = mat(x);
  return f;
}
