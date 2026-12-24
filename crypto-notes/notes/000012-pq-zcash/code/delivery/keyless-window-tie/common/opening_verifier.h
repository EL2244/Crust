// The opening of Lemma 6 as constraints. Include after builder.h and node_verifier.h; Vf carries the transcript.
#pragma once
#include "shape.h"
struct Root {
  int id, rows, first; // the tree's rows are rows first, first + 1, ... of the word
  LV d;
};
static Root open_root(Vf &t, int id, int rows, int first) { return {id, rows, first, t.rcv(2)}; }
// n sum rounds on the top variables; y[b] is the challenge for bit b
static L sum_rounds(Vf &t, L v, LV &y, int top, int n, int grind) {
  R(i, n) {
    LV m = t.rcv(2);
    L r = y[top - 1 - i] = t.raw(grind, 1)[0];
    v = quad(v, &m[0], r);
  }
  return v;
}
// Checks v = sum_J alpha(J) f(J); alpha(y) gives the extension of the weights. Checks 20 to 22 can be deleted in tests.
static void open_verify(Vf &t, const OpenShape &s, vector<Root> tr, L v, function<L(const LV &)> alpha) {
  int top = s.vars();
  LV y(top), g, ga[6];
  vector<LV> pt[6];
  u32 half[4];
  R(h, 4) half[h] = mid([&](int i) { return i / 64 == (h & 1) ? (u128)1 << (i % 64 + 64 * (h >> 1)) : 0; });
  R(l, s.n) {
    sec = "open";
    v = sum_rounds(t, v, y, top, s.mu[l], s.fold_bits(l));
    top -= s.mu[l];
    vector<Root> nx;
    if (l + 1 < s.n)
      nx = {open_root(t, 4 * (l + 1), 1 << s.mu[l + 1], 0)};
    else
      g = t.rcv(1 << s.kf);
    int q = s.t[l], dp = s.lk[l] + s.lr[l], c0 = lg(q + 1) - 1, rows = 0;
    for (auto &r : tr) rows = max(rows, r.first + r.rows);
    LV o = t.raw(QUERY_BITS, 1 + (q + 3) / 4), e = eql(&y[top], s.mu[l], rows), xs;
    ga[l] = pw(o[0], q + 1);
    vector<vector<array<L, 2>>> hp(tr.size(), vector<array<L, 2>>(2 << c0));
    for (int gi = 10, i = 0; gi >= 0; gi--)
      if (q >> gi & 1)
        for (int j = 0; j < 1 << gi; j++, i++) {
          L w = o[1 + i / 4], a[6];
          int b0 = 32 * (i & 3), nb = dp - gi;
          u32 hi = j << nb;
          PV p;
          R(z, tr.size()) {
            auto &r = tr[z];
            auto key = [&](int k) {
              a[0] = t.k0;
              a[1] = t.k1 + L((u128)(r.id | k << 8) << 64 | (u128)(hi >> k) << 96) + ap(w, mid([&](int u) {
                       u -= b0;
                       return u >= k && u < nb ? (u128)1 << 96 + u - k : 0;
                     }));
            };
            sec = "columns";
            LV c;
            R(k, (r.rows + 7) / 8 * 8) c.push_back(in());
            R(k, r.rows) p.push_back({e[r.first + k], ap(c[k / 8 * 8 + k % 8 / 2], half[k & 1]) +
                                                          ap(c[k / 8 * 8 + 4 + k % 8 / 2], half[2 + (k & 1)])});
            key(0);
            R(k, c.size() / 4) {
              copy(&c[4 * k], &c[4 * k] + 4, a + 2);
              auto u = call(t.ct(KL_K, k), a);
              a[0] = u[0], a[1] = u[1];
            }
            sec = "paths";
            R(k, nb) {
              mux(bit(w, b0 + k), a, a + 2);
              key(k + 1);
              auto u = call(t.ct(KN_K), a);
              a[0] = u[0], a[1] = u[1];
            }
            auto &h = hp[z];
            if (gi == c0)
              h[(1 << gi) + j] = {a[0], a[1]};
            else
              R(k, 2) CK(20, a[k] + h[(1 << gi) + j][k]);
            if (i == (1 << c0) - 1) {
              for (int k = i; k >= 1; k--) {
                int u = lg(k + 1) - 1;
                L b[6] = {t.k0,        t.k1 + L((u128)(r.id | dp - u << 8) << 64 | (u128)(k - (1 << u)) << 96),
                          h[2 * k][0], h[2 * k][1],
                          h[2 * k + 1][0], h[2 * k + 1][1]};
                auto d = call(t.ct(KN_K), b);
                h[k] = {d[0], d[1]};
              }
              R(k, 2) CK(21, h[1][k] + r.d[k]);
            }
          }
          sec = "columns";
          xs.push_back(dot(p));
          LV z;
          R(b, top)
            z.push_back(L(omc(hi >> b) ^ 1) + ap(w, mid([&](int u) {
                          u -= b0;
                          return u >= b && u < nb ? fu(CB[u - b]) : 0;
                        })));
          pt[l].push_back(z);
        }
    v = dot(&xs[0], &ga[l][1], q, v);
    tr = nx;
  }
  sec = "open";
  v = sum_rounds(t, v, y, top, top, 0);
  PV p;
  R(l, s.n)
    R(i, s.t[l]) {
      L x = 1;
      R(b, s.lk[l]) x = x * (y[b] * pt[l][i][b] + 1);
      p.push_back({x, ga[l][i + 1]});
    }
  L w = dot(p);
  int lo = s.kf / 2;
  LV e = eql(&y[0], lo), f = eql(&y[lo], s.kf - lo), u;
  R(i, f.size()) u.push_back(dot(&g[i << lo], &e[0], 1 << lo));
  L gy = dot(&f[0], &u[0], f.size());
  L al = alpha(y);
  sec = "open";
  CK(22, {{w + al, gy}}, v);
}
