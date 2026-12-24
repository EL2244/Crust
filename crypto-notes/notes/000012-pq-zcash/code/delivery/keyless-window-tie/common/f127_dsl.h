// GF(2^127) in constraints over GF(2^128): a product is three products of 64-bit halves, which do not wrap, and a
// linear reduction. Include after builder.h and f127.h.
#pragma once
static u32 gLO, gHI, gMI, gR[3], gMASK, gFR[127];
static void gdsl_init() {
  g_init();
  auto one = [](int i) { return (u128)1 << i; };
  gLO = mid([&](int i) { return i < 64 ? one(i) : 0; });
  gHI = mid([&](int i) { return i < 64 ? 0 : one(i - 64); });
  gMI = mid([&](int i) { return one(i % 64); });
  gMASK = mid([&](int i) { return i < 127 ? one(i) : 0; });
  F x = uf(one(64)), c[3] = {x ^ F1, x, gm(x, x) ^ x};
  R(k, 3) gR[k] = mid([&](int i) { return i < 127 ? fu(gm(uf(one(i)), c[k])) : 0; });
  R(j, 127) gFR[j] = mid([&](int i) { return i < 127 ? fu(gfrob(uf(one(i)), j)) : 0; });
}
static L gfr(const L &a, int j) { return (j = (j % 127 + 127) % 127) ? ap(a, gFR[j]) : a; }
// c + sum a b; loose leaves the value as a form in three words
static L gdot(const PV &p, const L &c = L(), bool loose = false) {
  PV q[3];
  L s = c;
  for (auto &x : p) {
    auto &a = x.first, &b = x.second;
    if (a.empty() || b.empty()) continue;
    if (a.k() && a.kv() == 1) s += b;
    else if (b.k() && b.kv() == 1) s += a;
    else if (a.k() && b.k()) s += L(gm(uf(a.kv()), uf(b.kv())));
    else
      q[0].push_back({ap(a, gLO), ap(b, gLO)}), q[1].push_back({ap(a, gMI), ap(b, gMI)}),
          q[2].push_back({ap(a, gHI), ap(b, gHI)});
  }
  if (q[0].empty()) return cm(s, 4);
  R(k, 3) s += ap(cm(dot(q[k])), gR[k]);
  return loose ? s : cm(s);
}
static L gmul(const L &a, const L &b, bool loose = false) { return gdot({{a, b}}, L(), loose); }
static L gdot(const LV &a, const LV &b, const L &c = L()) {
  PV p;
  R(i, a.size()) p.push_back({a[i], b[i]});
  return gdot(p, c);
}
// eq table, coordinate b for bit b; the first c entries
static LV geq(const L *r, int n, long c = -1) {
  if (c < 0 || c > 1L << n) c = 1L << n;
  if (n < 2) return n ? c > 1 ? LV{r[0] + 1, r[0]} : LV{r[0] + 1} : LV{1};
  int lo = n / 2;
  LV a = geq(r, lo, c), b = geq(r + lo, n - lo, (c + (1 << lo) - 1) >> lo), o;
  R(i, c) o.push_back(gmul(a[i & ((1 << lo) - 1)], b[i >> lo]));
  return o;
}
static LV geq(const LV &r, long c = -1) { return geq(r.data(), r.size(), c); }
static L geq2(const LV &a, const LV &b, int j = 0) { // eq(a^(2^j), b)
  L x = 1;
  R(i, a.size()) x = gmul(x, gfr(a[i], j) + b[i] + 1, true);
  return x;
}
static L gexp(const L &e) { // psi to the low 127 bits of e
  L x = 1;
  R(j, 127) x = gmul(x, sc(bit(e, j), fu(gfrob(uf(2), j)) ^ 1) + 1, true);
  return cm(x);
}
// the polynomial over GF(2) whose coefficients are the bits of a, at the point whose powers are pw_
static L lift(const L &a, const LV &pw_, int n = 127) {
  if (a.k()) {
    LV s;
    R(i, n)
      if (a.kv() >> i & 1) s.push_back(pw_[i]);
    return sum(s.data(), s.size());
  }
  L b = cm(a);
  PV p;
  R(i, n) p.push_back({bit(b, i), pw_[i]});
  return dot(p);
}
