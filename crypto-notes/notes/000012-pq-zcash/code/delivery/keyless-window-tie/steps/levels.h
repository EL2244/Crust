// The circuits above the hash side: E and E2 verify links, M and Z gather, F closes, J joins.
static LV link(int t) { // verifies one link of table t, and returns what it exports
  static Fm f[3];
  link_fd(t, f[t].fd), f[t].rank = 1;
  L d0 = in(), d1 = in(), rw = in();
  LinkVerifier v(Layout(slice(t, 0)), f[t]);
  v.run({d0, d1}, rw);
  sec = "export";
  LV w = v.points;
  w.insert(w.end(), v.values.begin(), v.values.end());
  L2 d = chain(cFOLD, w);
  LV o{d0, d1, rw, v.value, d[0], d[1]};
  o.insert(o.end(), v.r.begin(), v.r.end());
  return o;
}
static LV verify(int i) {
  Vf *a = new Vf(ch[i]);
  a->run();
  sec = "gather";
  return a->S;
}
static void same(int n, const L *a, const L *b, int m) { R(i, m) MUST(n, a[i] + b[i]); }
static void put(const LV &x) { for (auto &y : x) out(y); }
static void add(LV &o, const L *x, long n) { o.insert(o.end(), x, x + n); }
// a proof of B or O: collects the lists and multiplies the quotients
static void pools(const LV &s, int g, LV &lists, L &q) { R(k, 1 << g) add(lists, &s[9 + 3 * k], 2), q = q * s[11 + 3 * k]; }
struct Tab { L c = 1, count = 1, share[2]; L2 cap; LV lists; };
static Tab table(int t, const LV &s, const LV *pt) { // a proof of X, TW or TN, with the whole points of its slices
  const Table &T = SH.t[t];
  int g = T.lgR - T.a, nc = common(t), ne = exports(t), sl = T.slices, m = 1 << max(0, T.d - T.a), in_ = inside(T);
  Tab o;
  LV cap;
  R(j, sl) same(60, &s[4 + j * in_], &pt[j][0], in_);
  R(k, 1 << g) {
    const L *y = &s[nc + k * ne];
    L live = t == WORDS ? L(1) : y[4 + sl];
    MUST(61, y[0] + (int)k);
    o.c = o.c * y[1];
    if (t != WORDS) {
      if (k) MUST(62, {{live, y[4 + sl - ne] + 1}}, 0);
      o.count = o.count * (sc(live, 3) + 1); // g to the number of runs in use
      add(o.lists, y + 5 + sl, 2);
    }
    if (k % m == 0) cap.push_back(live * y[2]), cap.push_back(live * y[3]);
    else R(j, 2) MUST(63, {{live, y[2 + j] + cap[cap.size() - 2 + j]}}, 0);
    if (t == TAGS) MUST(64, y[8 + sl] + (k + 1 < 1 << g ? y[ne + 7 + sl] : L()));
  }
  o.cap = chain(cFOLD, cap);
  R(j, sl) {
    LV e = eql(&pt[j][in_], g);
    PV p;
    R(k, 1 << g) p.push_back({e[k], s[nc + k * ne + 4 + j]});
    o.share[j] = dot(p);
  }
  return o;
}
// M exports: common words (9), lists (2), quotient, caps of Bodies and Words (4), count of Bodies, then (share, point) by slice
static void M() {
  LV lists, s0, o;
  L q = 1;
  R(i, SH.parts) {
    LV s = verify(0);
    if (i) same(65, &s[0], &s0[0], 9);
    else s0 = s;
    pools(s, SH.g[0], lists, q);
  }
  add(o, &s0[0], 9);
  Tab t[2];
  LV pt[2][2];
  R(j, 2) {
    LV s = verify(1 + j);
    same(65, &s[0], &s0[0], 4);
    R(i, SH.t[j].slices) R(b, point(SH.t[j])) pt[j][i].push_back(in());
    t[j] = table(j, s, pt[j]);
  }
  add(lists, &t[0].lists[0], t[0].lists.size());
  add(o, &chain(cFOLD, lists)[0], 2);
  o.push_back(q * inv(t[0].c * t[1].c));
  add(o, &t[0].cap[0], 2), add(o, &t[1].cap[0], 2), o.push_back(t[0].count);
  R(j, 2) R(i, SH.t[j].slices) o.push_back(t[j].share[i]), add(o, &pt[j][i][0], pt[j][i].size());
  put(o);
}
// Z exports: common words (9), lists (2), quotient, cap and filter of Tags (4), count of Tags, then the links' words
static void Z() {
  if (SH.t[WORDS].slices != 1) abort();
  LV e = verify(0), e2 = verify(1), tn = verify(2), o = verify(3), w = link(WORDS), lists, pt[2], x;
  sec = "gather";
  int n = linkwords(TAGS), sl = SH.t[TAGS].slices;
  L q = 1;
  pools(o, SH.g[1], lists, q);
  same(65, &tn[0], &o[0], 4);
  R(i, sl) pt[i] = LV(&e2[i * n + 6], &e2[0] + i * n + n);
  Tab t = table(TAGS, tn, pt);
  R(i, sl) MUST(66, t.share[i] + e2[i * n + 3]);
  add(x, &o[0], 9), add(x, &chain(cFOLD, lists)[0], 2), x.push_back(q * inv(t.c));
  add(x, &t.cap[0], 2), add(x, &chain(cFOLD, t.lists)[0], 2), x.push_back(t.count);
  add(x, &e[0], SH.t[BODIES].slices * linkwords(BODIES)), add(x, &w[0], w.size());
  R(i, sl) add(x, &e2[i * n], 6);
  put(x);
}
// F's public input hashes, in this order: the common words (9), lists (2), product of the surplus, both chain values (4),
// both parities, the last token's label, chain of boundaries (2), caps (6), filter (2), row counts (3), and for each slice
// the digests of its statement and of the wallet's words (4)
static L2 Fbody() {
  LV m = verify(0), z = verify(1), p;
  same(65, &m[0], &z[0], 9);
  GA = m[0], D1 = m[1], D2 = m[2], D3 = m[3];
  add(p, &m[0], 9);
  add(p, &chain(cFOLD, {m[9], m[10], z[9], z[10]})[0], 2);
  R(i, 9) p.push_back(in());
  const L *y = &p[11];
  L k = fld(y[6], fROW, 17, fROW) + fld(y[6], fNONE, 1, fNONE);
  L em = form({y[1], y[2]}, cls(cCHAIN, fld(y[5], 0, 1, fPAR))) * token(0, 1, L(ONE << fNONE)) * form(L2{}, cls(cBOUND, L(ONE << fNONE))),
    tk = form({y[3], y[4]}, cls(cCHAIN, fld(y[5], 1, 1, fPAR) + WINDOW)) * token(0, 1, k + WINDOW) * form({y[7], y[8]}, cls(cBOUND, k));
  MUST(67, {{m[11] * z[11], em * inv(tk * y[0])}}, 1);
  add(p, &m[12], 4), add(p, &z[12], 4);
  LV rows{in(), in(), in()};
  add(p, &rows[0], 3);
  for (int t : {BODIES, TAGS}) MUST(68, hs::gexp(fld(rows[t], SH.t[t].a, 11), 11) + (t ? z[16] : m[16]));
  const L *a = &m[17], *b = &z[17];
  R(t, 3) R(i, SH.t[t].slices) {
    MUST(69, b[2] + rows[t]);
    add(p, b, 2), add(p, b + 4, 2);
    if (t == TAGS) { b += 6; continue; }
    MUST(66, a[0] + b[3]);
    same(60, a + 1, b + 6, point(SH.t[t]));
    a += 1 + point(SH.t[t]), b += linkwords(t);
  }
  return chain(cFOLD, p);
}
#include "splice.h"
static void step(const string &n) {
  if (n == "probe") probe();
  if (n == "D") D();
  if (n == "G") G_();
  if (n == "Y") Y();
  if (n == "E" || n == "E2") put(link(n == "E" ? BODIES : TAGS));
  if (n == "M") M();
  if (n == "Z") Z();
  if (n == "F") out2(Fbody());
  if (n == "wrap") { LV s = verify(0); put(s); }
}
