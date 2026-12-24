// reference.h: the reader and writer in plain code on mlkem_plain.c (standard Decaps, every key, early exits)
#pragma once
#include "setup.h"
#include <vector>
extern "C" long kem(int, const uint8_t *, long, const uint8_t *, long, uint8_t *);
namespace fs {
static W operator^(W x, W y) {
  for (int i = 0; i < 4; i++) x.a[i] ^= y.a[i];
  return x;
}
static bool operator==(W x, W y) { return !memcmp(&x, &y, 32); }
struct Adr {
  W j, pk, tau;
  u8 ek[1568];
};
struct Ref {
  int fmt, g, t, view;
  W par, au, vr, ik, ovk;
  std::vector<W> sd, he;
  std::vector<u8> ek;
  W key(W k, u64 r, W i) { return H(240, {k, par, N(r), i}); }
  Ref(int v, int g, int t, const W *a, W x)
      : fmt(v), g(g), t(t), view(!a), au(a ? *a : W{}), vr(x), sd(2 * g), he(g), ek(1568 * g) {
    par = N(v, g, t, 49);
    ik = a ? key(vr, 0, {}) : x;
    ovk = key(vr, 1, {});
    for (int i = 0; i < g; i++)
      sd[2 * i] = key(ik, 3, N(i)), sd[2 * i + 1] = key(ik, 4, N(i)), kem(0, (u8 *)&sd[2 * i], 64, 0, 0, &ek[1568 * i]),
             he[i] = H(241, &ek[1568 * i], 49);
  }
  W pk(W j) { return H(3, {H(1, {au, H(31, {vr, N(1), j})}), H(2, {H(31, {vr, N(2), j})})}); }
  int scope(W j) {
    W x = key(ik, 5, j);
    unsigned __int128 r = 0;
    for (int i = 4; i--;) r = ((r << 64) + x.a[i]) % g;
    return r;
  }
  W tau(W j, W p) { return H(240, {ik, par, N(11), j, p}); }
  Adr adr(W j, int i = -1) {
    Adr a = {j, pk(j)};
    a.tau = tau(j, a.pk);
    memcpy(a.ek, &ek[1568 * (i < 0 ? scope(j) : i)], 1568);
    return a;
  }
  W hr(W h, W p, W u) { return H(242, {h, p, u}); }
  W hr(const Adr &a) { return hr(H(241, a.ek, 49), a.pk, a.tau); }
  W rcm(W r, W fp, u64 v, const W *x, W q, W psi) { return H(36, {H(244, {r, fp, N(v), H(248, x, t), q}), psi}); }
  W cm(W p, W psi, W rc, u64 v) { return H(5, {H(4, {rc, p}), psi, N(v)}); }
  W cm(const Adr &a, const W *x, W r, u64 v, W psi) {
    return cm(a.pk, psi, rcm(r, H(243, {par, a.j, a.pk, hr(a)}), v, x, hr(a), psi), v);
  }
  // the words round a given (c, K)
  void seal(const Adr &a, const W *x, W r, u64 v, W psi, u64 p, W K, W *e) {
    W h = H(241, a.ek, 49), q = hr(a), c = cm(a, x, r, v, psi), hc = H(246, e + 6 + t, 49),
      k = H(247, {K, h, hc, N(5)});
    e[0] = N(a.j.a[0], a.j.a[1], p) ^ H(247, {k, N(0)}), e[1] = r ^ H(247, {k, c, N(6)}),
    e[2] = k ^ H(247, {ovk, hc, N(1)}), e[3] = a.pk ^ H(247, {k, c, N(7)}), e[4] = q ^ H(247, {ovk, hc, c, N(2)});
    e[5] = N(v, a.j.a[0], a.j.a[1], p) ^ H(247, {r, hc, N(3)});
    for (int i = 0; i < t; i++) e[6 + i] = x[i] ^ H(247, {r, hc, N(11 + 8 * i)});
  }
  W enc(const u8 *k, W m, W *e) {
    u8 o[1600];
    kem(1, k, 1568, (u8 *)&m, 32, o);
    memcpy(e + 6 + t, o, 1568);
    memcpy(&m, o + 1568, 32);
    return m;
  }
  W entry(const Adr &a, const W *x, W r, u64 v, W psi, u64 p, W *e) {
    W K = enc(a.ek, H(245, {ovk, H(243, {par, a.j, a.pk, hr(a)}), cm(a, x, r, v, psi), N(p)}), e);
    seal(a, x, r, v, psi, p, K, e);
    return K;
  }
  template <class F> int opn(const W *pr, u64 n, W r, const W *e, W hc, Row &y, F who) {
    W x = e[5] ^ H(247, {r, hc, N(3)}), q;
    memset(&y, 0, sizeof y);
    for (int i = 0; i < t; i++) y.text[i] = e[6 + i] ^ H(247, {r, hc, N(11 + 8 * i)});
    y.j = N(x.a[1], x.a[2]);
    if (x.a[3] >= n) return 0;
    y.p = x.a[3];
    y.cm = pr[2 * y.p];
    y.psi = pr[2 * y.p + 1];
    if (!who(y.j, y.cm, y.pk, q)) return 0;
    memcpy(y.v, &x, 8);
    y.fp = H(243, {par, y.j, y.pk, q});
    y.rcm = rcm(r, y.fp, x.a[0], y.text, q, y.psi);
    return y.ok = cm(y.pk, y.psi, y.rcm, x.a[0]) == y.cm;
  }
  int recv(const W *pr, u64 n, const W *e, int i, Row &y) {
    W K, hc = H(246, e + 6 + t, 49);
    kem(2, (u8 *)&sd[2 * i], 64, (u8 *)(e + 6 + t), 1568, (u8 *)&K);
    W k = H(247, {K, he[i], hc, N(5)}), x = e[0] ^ H(247, {k, N(0)}), j = N(x.a[0], x.a[1]);
    u64 p = x.a[2];
    if (p >= n || x.a[3] || j.a[1] >> 56 != fmt || scope(j) != i) return 0;
    W c = pr[2 * p], u = e[3] ^ H(247, {k, c, N(7)}), P = view ? u : pk(j), q = hr(he[i], P, tau(j, P));
    if (!(u == P)) return 0;
    int o = opn(pr, n, e[1] ^ H(247, {k, c, N(6)}), e, hc, y, [&](W a, W d, W &f, W &h) {
      f = P;
      h = q;
      return a == j && d == c;
    });
    y.mine = 1;
    y.key = i;
    return o;
  }
  int out(const W *pr, u64 n, const W *e, Row &y) {
    W hc = H(246, e + 6 + t, 49), k = e[2] ^ H(247, {ovk, hc, N(1)});
    W x = e[0] ^ H(247, {k, N(0)});
    if (x.a[2] >= n || x.a[3]) return 0;
    W c = pr[2 * x.a[2]], q = e[4] ^ H(247, {ovk, hc, c, N(2)});
    int o = opn(pr, n, e[1] ^ H(247, {k, c, N(6)}), e, hc, y, [&](W, W d, W &f, W &h) {
      f = e[3] ^ H(247, {k, c, N(7)});
      h = q;
      return d == c;
    });
    y.mine = y.j.a[1] >> 56 == fmt + 128 && y.pk == pk(y.j);
    return o;
  }
};
} // namespace fs
