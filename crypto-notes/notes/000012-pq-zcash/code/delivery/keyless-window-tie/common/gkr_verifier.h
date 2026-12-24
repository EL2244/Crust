// Product trees over GF(2^127) as constraints; the mirror of gkr.h. Checks 30 and 31 can be deleted in tests.
#pragma once
static LV cat(LV a, const LV &b) { return a.insert(a.end(), b.begin(), b.end()), a; }
static LV sub(const LV &a, int o, int n) { return LV(a.begin() + o, a.begin() + o + n); }
static LV grcv(Vf &t, int n) {
  LV m = t.rcv(n);
  for (auto &x : m) x = ap(x, gMASK);
  return m;
}
static LV gchs(Vf &t, int n, int g = 0) {
  LV c = t.raw(g, n);
  c.resize(n);
  for (auto &x : c) x = ap(x, gMASK);
  return c;
}
static L gch(Vf &t, int g = 0) { return gchs(t, 1, g)[0]; }
static L ground(Vf &t, L &v, const L *r) {
  LV m = grcv(t, 2);
  L y = gch(t);
  v = r ? gdot({{*r, m[0] + m[1]}, {y, m[0]}, {gfr(y, 1), m[1]}}, v) : gdot({{y, v + m[1]}, {gfr(y, 1), m[1]}}, m[0]);
  return y;
}
// rounds on all n variables: first bits nx-1 .. nx-k, then the others from the top; eq rounds at r, or sum rounds
static LV grounds(Vf &t, L &v, int n, const LV *r, int nx = 0, int k = 0) {
  LV y(n);
  R(i, k) y[nx - 1 - i] = ground(t, v, r ? &(*r)[nx - 1 - i] : 0);
  for (int b = n; b--;)
    if (b >= nx || b < nx - k) y[b] = ground(t, v, r ? &(*r)[b] : 0);
  return y;
}
static void gzero(int n, const PV &p, const L &c) {
  L x = gdot(p, c, true);
  CK(n, x);
}
static void gdown(Vf &t, L &v, LV &r, int depth, int nx = 0, int k = 0) {
  R(j, depth) {
    LV y = grounds(t, v, r.size(), &r, nx, k), m = grcv(t, 2);
    gzero(30, {{m[0], m[1]}}, v);
    y.push_back(gch(t));
    v = gdot({{y.back(), m[0] + m[1]}}, m[0]);
    r = y;
  }
}
static void gleaf(Vf &t, L v, LV &r, L &b, L &o) {
  v += 1;
  LV y = grounds(t, v, r.size(), &r), m = grcv(t, 2);
  gzero(31, {{b = m[0], (o = m[1]) + 1}}, v);
  r = y;
}
static L gmle(const LV &a, const LV &r) { return gdot(a, geq(r, a.size())); }
