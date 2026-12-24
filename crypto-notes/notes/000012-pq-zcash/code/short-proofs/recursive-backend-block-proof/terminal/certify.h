// the one accepted spelling of a parameter text, and the loader's own bounds for pin, projection and query rounds
// (doubles)
#define BAD(c)                                                                                                         \
  if (c) throw Reject{"image: " #c};
#ifdef TOY
#define TY 1
#else
#define TY 0
#endif
// The number of Keccak rounds that the loader requires outside the toy binary: the full 24 of SHAKE128.
// terminal-twelve takes the 12 of TurboSHAKE128. LAM is the least number of bits that it accepts for a round.
#ifndef KR
#define KR 24
#endif
#ifndef LAM
#define LAM 132
#endif
static string canon(const Params &p) {
  string o;
  auto one = [&](const LP &y, string in, string ul, string ls) {
    for (auto &[k, v] : y.m) {
      string w = " " + k + " ", s;
      BAD(v.size() > 99)
      if (in.find(w) + 1) {
        int x = y.I(k);
        BAD(x < 0 || x >> 26)
        s = to_string(x);
      } else if (ul.find(w) + 1)
        s = to_string(y.U(k));
      else if (k == "lw0" || k == "l0" || k == "l2") {
        long x = lround(1e4 * atof(v.c_str()));
        BAD(x < 0 || x > 2560000 || &y == &p.g)
        s = to_string(x / 10000) + "." + to_string(x % 10000 + 10000).substr(1);
      } else {
        BAD(!(ls.find(w) + 1))
        int n = 1 + count(v.begin(), v.end(), '/');
        BAD(n > 8 || n > 1 && k != "pa")
        for (int i = 0; i < n; i++) {
          VI a = y.V(k, i);
          BAD(a.empty() || a.size() > 64)
          for (size_t j = 0, e; j < a.size(); j = e) {
            for (e = j; e < a.size() && a[e] == a[j];) e++;
            BAD(a[j] < 0 || a[j] > 9999)
            s += (j ? "," : i ? "/" : "") + to_string(a[j]) + (e - j > 1 ? "x" + to_string(e - j) : "");
          }
        }
      }
      o += (o.empty() ? "" : " ") + k + "=" + s;
    }
    o += "\n";
  };
  one(p.g, " lam V R nb nw deg lag spg kc room ", "", " ai ab ");
  for (auto &y : p.ly)
    o += "layer",
        one(y,
            " mp s L D k k2 eta q a t t0 sig0 zk vg ht fr ns dz sp gst jb gw gv jc jsid js jq jnp jd jD ja0 jk jw jnodes jgx iid nodes gx tail up m31 maxpath Mx ",
            " thrpin thrgam thrq thrjp thrjf thrjq ", " ja jra jdep m0 dep fa ra pa ua sch ");
  return o;
}
static bool irr2(int t, VI tp) {
  int n = t / 64 + 2;
  typedef vector<u64> V;
  tp.push_back(0);
  for (int x : tp) BAD(2 * x >= t)
  auto dg = [&](const V &a) {
    for (int i = a.size(); i--;)
      if (a[i]) return 64 * i + 63 - __builtin_clzll(a[i]);
    return -1;
  };
  auto sx = [&](V &a, const V &b, int s) {
    for (int i = 0; i + s / 64 < n; i++) {
      a[i + s / 64] ^= b[i] << s % 64;
      if (s % 64 && i + s / 64 + 1 < n) a[i + s / 64 + 1] ^= b[i] >> 64 - s % 64;
    }
  };
  V m(n), a(n);
  m[t / 64] = 1ULL << t % 64;
  for (int x : tp) m[x / 64] ^= 1ULL << x % 64;
  a[0] = 2;
  for (int i = 1; i <= t; i++) {
    V s(2 * n + 2);
    for (int j = 0; j < n; j++)
      s[2 * j] = _pdep_u64(a[j], 0x5555555555555555), s[2 * j + 1] = _pdep_u64(a[j] >> 32, 0x5555555555555555);
    for (int e = 0; e < 2; e++) {
      V h(n);
      for (int j = 0; j < n; j++) h[j] = s[j + t / 64] >> t % 64 | (t % 64 ? s[j + t / 64 + 1] << 64 - t % 64 : 0);
      s[t / 64] &= (1ULL << t % 64) - 1;
      fill(s.begin() + t / 64 + 1, s.end(), 0);
      for (int x : tp)
        for (int j = 0; j < n; j++) {
          s[j + x / 64] ^= h[j] << x % 64;
          if (x % 64) s[j + x / 64 + 1] ^= h[j] >> 64 - x % 64;
        }
    }
    s.resize(n);
    a = s;
    if (i < t && t % i == 0) {
      V x = m, y = a;
      y[0] ^= 2;
      for (int d; (d = dg(y)) >= 0; swap(x, y))
        for (int c; (c = dg(x)) >= d;) sx(x, y, c - d);
      if (dg(x)) return 0;
    }
  }
  a[0] ^= 2;
  return dg(a) < 0;
} // Rabin's test over GF(2)
#include "staggered.h"
// Theorem 5 of the staggered test. A layer is admitted if staggered_table.h lists it with enough bits, or else if the
// certificate of that theorem passes here, which takes up to two minutes for a long layer.
#include <bits/stdc++.h>
#pragma push_macro("CL")
#undef CL
#define main unused_main
namespace theorem5 {
#include "../../projected-quotient-staggered/certificate.cpp"
}
#undef main
#pragma pop_macro("CL")
static bool proved(double n, int k, int L, int a, int t, int claim, int gap, array<double, 3> need) {
  static const double table[][10] = {
#include "staggered_table.h"
  };
  for (auto &r : table)
    if (array<double, 7>{r[0], r[1], r[2], r[3], r[4], r[5], r[6]} ==
            array<double, 7>{n, 1. * k, 1. * L, 1. * a, 1. * t, 1. * claim, 1. * gap} &&
        r[7] >= need[0] && r[8] >= need[1] && r[9] >= need[2])
      return 1;
  for (int i = 0; i < 1024; i++) theorem5::tab[i] = (u64)ceill(exp2l(40 + (i + 1) / 1024.L)) + 1;
  string s;
  return theorem5::Sh(n, k, L, a, claim, gap).best(t, need[0], need[1], need[2], s) <= theorem5::dn(-need[0]);
}
static vector<array<double, 4>> certify(const Params &p) {
  vector<array<double, 4>> o;
  int lam = p.g.I("lam");
#ifndef TOY
  BAD(lam < LAM || lam > 160 || p.g.I("V") < 9 || p.g.I("V") > 14 || p.g.I("lag", 0) != 1)
#endif
  for (auto &y : p.ly) {
    bool tm = &y == &p.ly.back();
    double n = 0;
    for (int h : y.V("dep")) {
      BAD(h > 32 || h != y.V("dep")[0])
      n += pow(tm ? 2 : AR, h);
    }
    int k = y.I("k"), L = y.I("L"), D = y.I("D"), t = y.I("t"), t0 = y.I("t0", 0), a = y.I("a"), q = y.I("q"),
        mp = y.I("mp", 0), R = 0;
    double lw = atof(y.S("lw0").c_str()), eq = 0;
    for (int x : y.V("sch"))
      R
        += x;
    BAD(L < 8 || L > 32 || D < 2 || D > 8 || L * D > 128 || y.I("s") > 128 || n > pow(2, L) || q < 1 || a <= q ||
        a + 2. * t + 9 > n || t < 2 || y.I("eta") != 2 || y.I("ns", 0) > !tm || y.I("fr", 0) > !tm ||
        y.I("ht", 0) > 1 ||
        y.I("ht", 0) && (tm || SPD || &y == &p.ly[0] || (&y)[-1].I("fr", 0) || (&y)[-1].I("vg", 0) ||
                         y.V("sch")[0] != 1 || y.V("ua").empty()) ||
        y.I("dz", 0) > 18 * !tm || y.I("iid", 0) != 1 || mp > 1 || R != (&y == &p.ly[0] ? 0 : p.g.I("R")) ||
        y.V("sch").size() % 2 || !y.U("thrq") ||
        !TY && !tm && (y.U("thrpin") - 1 >> 47 || y.I("jc", 0) && y.U("thrjp") - 1 >> 47) ||
        y.I("zk", 0) > (&y == &p.ly[0]) || !tm && !mp || (mp ? t % D || __gcd(t / D, L * D) > 1 : __gcd(t, L) > 1) ||
        !irr2(mp ? t / D : t, y.V("m0")))
    for (int j = 0; j < q; j++) eq += log2((a - 1. - j) / (n - j));
    BAD(y.I("gst", 0) > tm || y.I("sp", 0) > 1 || !TY && y.I("vg", 0) && (SPD || y.I("fr", 0) || p.g.I("R") != 24))
    if (y.I("sp", 0)) {
      BAD(y.I("zk", 0) || k > 4000 || a > 3 * k || a < k + 8 || t > 2 * k || y.I("sig0") != D + 1 || 3. * a > n)
      auto b = stag(n, k, a, L, D * y.I("k2"), D, atof(y.S("l0").c_str()), atof(y.S("l2").c_str()), t);
      o.push_back({-b[0], -b[2], eq, -b[1]});
      auto need = [&](const char *s) { return lam + 1e-4 + (y.U(s) ? log2(y.U(s)) - 64 : 0); };
      BAD(!TY && !proved(n, k, L, a, t, D * y.I("k2"), D, {need("thrpin"), need("thrpin"), need("thrgam")}))
    } else {
      BAD(t0 < 1 || t0 > t || k < 2 || a < k - 1 + t0)
      int m = a + 2 * t + 9, sm = 0;
      vector<double> lf(m), cn(m);
      for (int i = 1; i < m; i++) lf[i] = lf[i - 1] + log2(i), cn[i] = cn[i - 1] + log2((n - i + 1) / i);
      auto C = [&](int x, int z) { return lf[x] - lf[z] - lf[x - z]; };
      auto lse = [](vector<double> v) {
        double x = *max_element(v.begin(), v.end()), s = 0;
        for (double z : v) s += exp2(z - x);
        return x + log2(s);
      };
      double ex = n / exp2(2 * L) / log(2), ln = log2(n), mx[2] = {-1e9, -1e9}, su[2] = {}, c0 = -log2(1 - exp2(-L));
      for (int e = 0; e < 2; e++)
        for (int S = 0; S < t0; S++)
          for (int U = 0; S + U < t0; U++) {
            double w = -2. * L * (S + U) + U * ln - lf[U] + ex, N = L * S + c0 + cn[k + S] - C(a - U, k + S);
            if (a - U >= k + 2 * S) N = min(N, cn[k + 2 * S] - C(a - U, k + 2 * S));
            int l = !(w > -lw);
            if (l)
              N += w;
            else
              sm = max(sm, S);
            if (!e)
              mx[l] = max(mx[l], N);
            else
              su[l] += N - mx[l] > -60 ? exp2(N - mx[l]) : 0x1p-60;
          }
      BAD(!TY && sm > y.I("sig0") || y.I("sig0") >= D)
      double pc = log2(k + 2 * t0) - 1. * t * L + 1e-6;
      vector<double> r;
      for (int i = 0; i < t0; i++) r.push_back(cn[k - 1 + i] + cn[2] - 1. * t * L);
      o.push_back({lse({2 * (mx[0] + log2(su[0] + 1e-300)) + pc - 1, 2 * (mx[1] + log2(su[1] + 1e-300)) + pc + 2 * lw,
                        lw - 1 + lse(r), 1 - t * L / 2.}),
                   lse({cn[k - 1] + cn[t0] - C(a, k - 1) - 2. * t0 * L, 2 - lw, -2. * D * L + ex}), eq, -999});
    }
    int i = 0;
    for (auto s : {"thrpin", "thrgam", "thrq", "thrpin"}) {
      double e = o.back()[i++] + (y.U(s) ? log2(y.U(s)) - 64 : 0);
      BAD(!TY && !(e < -lam))
    }
  }
  return o;
}
// Johnson level with point pins: errors of pin, query, folds
static vector<double> jcert(const Params &p) {
  auto &y = p.ly[0];
  for (size_t i = 1; i < p.ly.size(); i++) BAD(p.ly[i].I("jc", 0))
  if (!y.I("jc", 0)) return {};
  VI ar = y.V("ja"), dp = y.V("jdep");
  BAD(y.I("vg", 0) || ar.empty() || dp.empty() || count(dp.begin(), dp.end(), dp[0]) != dp.size() || dp[0] > 13 ||
      y.V("jra").empty() || !y.U("thrjq"))
  for (int x : y.V("jra")) BAD(x < 2)
  int R = ar.size(), q = y.I("jq");
  long double n = dp.size() * pow(AR, dp[0]), k = y.I("jk"), a0 = y.I("ja0"), d = y.I("jd"), D = y.I("jD"),
              a = a0 + R * d, nu = k, e = 0, th = 0;
  BAD(n >= 0x1p32 || q < 1 || d < 1 || D < 64 || a0 * a0 <= n * (k - 1) || a0 - R * d < k || a > n || q >= k)
  for (int w : ar) nu += w - 1;
  double L = n * (a0 - k + 1) / (a0 * a0 - n * (k - 1));
  vector<double> o(2 + R);
  for (int i = R; i--;) {
    int w = ar[i];
    BAD(w < 2 || w > 16)
    o[2 + i] = log2l(((w - 1) * (n / d + 2) + D) * 0x1p-128 + th);
    th += exp2l(((w + 1) * (128 + log2(L / (D - w))) + y.I("jnp") * (log2l(nu) - 128 + 1e-9)) / (i + 1));
  }
  o[0] = log2l(th);
  for (int j = 0; j < q; j++) e += log2l((a - 1 - j) / (n - j));
  o[1] = log2l(exp2l(e) + 0x1p-128 + exp2l(-y.I("s")));
  for (int i = 0; i < 2 + R; i++) {
    u64 t = y.U(i > 1 ? "thrjf" : i ? "thrjq" : "thrjp");
    BAD(!TY && !(o[i] + (t ? log2(t) - 64 : 0) < -p.g.I("lam")))
  }
  return o;
}
