// Product trees over GF(2^127), prover's side (Lemma 3). A table is an array of E8; coordinate b of a point goes with
// bit b of the index. A layer G(x) = G'(x, 0) G'(x, 1) puts its new variable on top.
#pragma once
typedef std::vector<F> Pt;
static Pt operator+(Pt a, const Pt &b) { return a.insert(a.end(), b.begin(), b.end()), a; }
static Pt sub(const Pt &a, int o, int n) { return Pt(a.begin() + o, a.begin() + o + n); }
static F gch(Tr *t, int g = 0) { return gmask(tr_ch(t, g)); }
static Pt gchs(Tr *t, int n, int g = 0) {
  Pt r(n + 4);
  tr_xof(t, g, r.data(), n);
  r.resize(n);
  for (auto &x : r) x = gmask(x);
  return r;
}
static E8 *tab(int n) { return (E8 *)huge(n < 3 ? 128 : 16L << n); }
static E8 *rawtab(int n) { return (E8 *)raw_block(n < 3 ? 128 : 16L << n); }
static void untab(E8 *p, int n) { unhuge(p, n < 3 ? 128 : 16L << n); }
static E8 *geq8(const F *r, int n, F c = F1) {
  E8 *o = rawtab(n);
  F s[8];
  int lo = n < 3 ? n : 3;
  geq(r, lo, s, c);
  FOR(i, 1 << lo) e8put(o, i, s[i]);
  for (int b = 3; b < n; b++) {
    long h = 1L << (b - 3);
    E8 z = e8b(r[b]);
#pragma omp parallel for if (h > 1024)
    FOR(i, h) o[h + i] = g8m(o[i], z), o[i] = e8x(o[i], o[h + i]);
  }
  return o;
}
// sends the coefficients of t and t^2 (in a sum round, h(0) and that of t^2), given h(0) and the top coefficient; a null r means a sum round
static F send_round(Tr *t, F *v, F h0, F c2, const F *r) {
  F m[2] = {r ? gm(*v ^ h0, ginv(*r)) ^ c2 : h0, c2}; // eq round: v = h0 + r (c1 + c2); sum round: v = c1 + c2
  tr_send(t, m, 2);
  F y = gch(t), c1 = r ? m[0] : *v ^ c2;
  *v = h0 ^ gm(y, c1 ^ gm(y, c2));
  return y;
}
// One round on bit m-1 of rows of 2^m entries, 2^no rows at the given stride. Weights eq(r), or none if r is null;
// r[0..m) are the row's coordinates and ro those of the rows.
static F round_rows(Tr *t, F *v, E8 *a, E8 *b, int no, long stride, int m, const F *r, const F *ro) {
  long h = 1L << (m - 1);
  F h0 = F0, c2 = F0, y;
  if (h < 8) { // no = 0, or a sum round
    F e[8];
    if (r) geq(r, m - 1, e, F1);
    FOR(z, h << no) {
      long i = z / h * stride + z % h;
      F a0 = e8get(a, i), b0 = e8get(b, i), p = gm(a0, b0), q = gm(a0 ^ e8get(a, h + i), b0 ^ e8get(b, h + i));
      h0 ^= r ? gm(p, e[i]) : p, c2 ^= r ? gm(q, e[i]) : q;
    }
    y = send_round(t, v, h0, c2, r ? r + m - 1 : 0);
    FOR(z, h << no) {
      long i = z / h * stride + z % h;
      e8put(a, i, e8get(a, i) ^ gm(y, e8get(a, i) ^ e8get(a, h + i)));
      e8put(b, i, e8get(b, i) ^ gm(y, e8get(b, i) ^ e8get(b, h + i)));
    }
    return y;
  }
  int lo = m - 1 < 10 ? m - 1 : 10, hi = m - 1 - lo;
  long nl = 1L << (lo - 3), H = h / 8, S = stride / 8;
  E8 *el = 0, *eh = 0;
  if (r) {
    Pt q(r + lo, r + m - 1);
    q.insert(q.end(), ro, ro + no);
    el = geq8(r, lo), eh = geq8(q.data(), hi + no);
  }
#pragma omp parallel if (H << no > 512)
  {
    F s0 = F0, s2 = F0;
#pragma omp for schedule(static)
    FOR(z, 1L << (hi + no)) {
      const E8 *p = a + (z >> hi) * S + (z & ((1L << hi) - 1)) * nl, *q = b + (p - a);
      A8 x = {}, w = {};
      FOR(i, nl) {
        A8 u = e8p(p[i], q[i]), s = e8p(e8x(p[i], p[i + H]), e8x(q[i], q[i + H]));
        if (r) u = e8p(g8r(u), el[i]), s = e8p(g8r(s), el[i]);
        x = a8x(x, u), w = a8x(w, s);
      }
      F c = e8sum(g8r(x)), d = e8sum(g8r(w));
      if (r) c = gm(c, e8get(eh, z)), d = gm(d, e8get(eh, z));
      s0 ^= c, s2 ^= d;
    }
#pragma omp critical
    h0 ^= s0, c2 ^= s2;
  }
  if (r) untab(el, lo), untab(eh, hi + no);
  y = send_round(t, v, h0, c2, r ? r + m - 1 : 0);
  E8 Y = e8b(y);
#pragma omp parallel for schedule(static) if (H << no > 512)
  FOR(z, 1L << (hi + no)) {
    E8 *p = a + (z >> hi) * S + (z & ((1L << hi) - 1)) * nl, *q = b + (p - a);
    FOR(i, nl) p[i] = e8x(p[i], g8m(Y, e8x(p[i], p[i + H]))), q[i] = e8x(q[i], g8m(Y, e8x(q[i], q[i + H])));
  }
  return y;
}
// rounds on the top cnt of n variables; a and b are folded in place
static void rounds(Tr *t, F *v, E8 *a, E8 *b, int n, int cnt, const F *r, F *y) {
  for (int m = n; m > n - cnt; m--) y[m - 1] = round_rows(t, v, a, b, 0, 0, m, r, 0);
}
// opens v = a b and merges the two factors at a new top coordinate
static void open_pair(Tr *t, F *v, F a, F b, Pt &y) {
  if (past(30)) a = gm(*v, ginv(b));
  F m[2] = {a, b};
  tr_send(t, m, 2);
  y.push_back(gch(t));
  *v = a ^ gm(y.back(), a ^ b);
}
// A tree held whole: level[j] has n + j variables, level[depth] is the leaves.
struct Forest {
  int n, depth;
  std::vector<E8 *> level;
  Forest(int n, int depth, E8 *leaves) : n(n), depth(depth), level(depth + 1) {
    level[depth] = leaves;
    for (int j = depth; j--;) {
      E8 *o = level[j] = rawtab(n + j), *s = level[j + 1];
      long h = 1L << (n + j - 3);
#pragma omp parallel for if (h > 1024)
      FOR(i, h) o[i] = g8m(s[i], s[i + h]);
    }
  }
  F top(long i) { return e8get(level[0], i); }
  void down(Tr *t, F *v, Pt &r) { // from a claim on the top to one on the leaves; n >= 3
    FOR(j, depth) {
      int m = n + j;
      E8 *a = level[j + 1], *b = a + (1L << (m - 3));
      Pt y(m);
      rounds(t, v, a, b, m, m, r.data(), y.data());
      open_pair(t, v, e8get(a, 0), e8get(b, 0), y);
      r = y;
      untab(a, m + 1);
    }
  }
};
// v is a claim on 1 + beta (omega + 1) at r; beta and om1 = omega + 1 are tables in the n variables of r
static void leaf_rounds(Tr *t, F v, E8 *beta, E8 *om1, Pt &r, F *b, F *o, bool weight = false) {
  int n = r.size();
  Pt y(n);
  v ^= F1;
  rounds(t, &v, beta, om1, n, n, r.data(), y.data());
  F m[2] = {e8get(beta, 0), e8get(om1, 0)};
  if (past(31)) m[weight] = gm(v, ginv(m[!weight]));
  *b = m[0], *o = m[1] ^= F1;
  tr_send(t, m, 2);
  r = y;
}
static F mle(const E8 *a, const Pt &r) {
  int n = r.size();
  E8 *e = geq8(r.data(), n);
  F s = F0;
  if (n < 3) FOR(i, 1 << n) s ^= gm(e8get(a, i), e8get(e, i));
  else {
#pragma omp parallel if (n > 12)
    {
      A8 x = {};
#pragma omp for
      FOR(i, 1L << (n - 3)) x = a8x(x, e8p(a[i], e[i]));
      F p = e8sum(g8r(x));
#pragma omp critical
      s ^= p;
    }
  }
  untab(e, n);
  return s;
}
// o += c eq(r, .) on the subcube at offset off
static void add_eq(E8 *o, long off, const Pt &r, F c) {
  E8 *e = geq8(r.data(), r.size(), c);
#pragma omp parallel for if (r.size() > 13)
  FOR(i, 1L << (r.size() - 3)) o[off / 8 + i] = e8x(o[off / 8 + i], e[i]);
  untab(e, r.size());
}
static Pt frob(Pt r, int j) {
  for (auto &x : r) x = gfrob(x, j);
  return r;
}
