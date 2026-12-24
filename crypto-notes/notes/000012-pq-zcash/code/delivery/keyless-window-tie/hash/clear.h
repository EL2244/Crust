// What the wallet sees of a window outside the box, and the values that it derives (native code)
#include <openssl/sha.h>
struct Clear {
  long h0, R[3];       // first height; rows in use
  W x0, x, last;       // hash of the block before the window; the last chain value and header, which headers() computes
  u128 end;            // label of the last token
  W lists;             // digest of the lists
  W hist, span, frontier[32]; // the rest of the last anchor, and the tree of roots to the left of the window
  vector<W> cap[3], heads, anchors, roots; // a test header is its parent's hash, H_head, the anchor and the branch
  vector<long> branches;
  vector<u128> bounds, surplus, filter; // surplus: bucket | entry << 32
  void io(FILE *f, bool wr) {
    auto bad = [] { puts("refused: the clear data cannot be read or written"), exit(3); };
    auto raw = [&](void *p, long n) { if (!f || n && (wr ? fwrite(p, 1, n, f) : fread(p, 1, n, f)) != n) bad(); };
    auto vec = [&](auto &v) { long n = v.size(); raw(&n, 8); if (n < 0 || n >> 24) bad(); v.resize(n); raw(v.data(), n * sizeof v[0]); };
    raw(this, (char *)cap - (char *)this);
    for (auto &c : cap) vec(c);
    vec(heads), vec(anchors), vec(branches), vec(roots), vec(bounds), vec(surplus), vec(filter);
    fclose(f);
  }
};
static W oracle(const char *domain, const void *x, long n) { // SHA-256, which no circuit computes
  W o;
  SHA256_CTX c;
  SHA256_Init(&c), SHA256_Update(&c, domain, strlen(domain) + 1), SHA256_Update(&c, x, n), SHA256_Final((u8 *)&o, &c);
  return o;
}
static W prf(const W &k, u128 a, u128 b) {
  L x[6] = {k.a, k.b, a, b};
  auto o = call(0, x, 0, 32, 27);
  return {o[0].v, o[1].v};
}
// The last header's anchor, from the blocks' roots and the tree of roots to their left
static L2 anchor(const Clear &c) {
  W f[32];
  memcpy(f, c.frontier, sizeof f);
  long n = c.h0;
  for (W r : c.roots) {
    L2 x = {r.a, r.b};
    int l = 0;
    for (; n >> l & 1; l++) x = H(tNODE, {{f[l].a, f[l].b}, x});
    f[l] = {x[0].v, x[1].v}, n++;
  }
  L2 x;
  bool some = 0;
  R(l, 32) {
    if (n >> l & 1) x = H(tNODE, {{f[l].a, f[l].b}, x}), some = 1;
    else if (some) x = H(tNODE, {x, {}});
  }
  return H(tANCHOR, {{(u128)(max(n - 512, 0L) >> 12), 0}, x, {c.hist.a, c.hist.b}, {c.span.a, c.span.b}});
}
static bool headers(Clear &c) { // sets the last header's hash and the last chain value
  if (c.heads.size() != WINDOW || c.anchors.size() != WINDOW || c.roots.size() != WINDOW || c.branches.size() != WINDOW) return 0;
  c.last = c.x = c.x0;
  R(h, WINDOW) {
    W q[4] = {c.last, c.heads[h], c.anchors[h], {(u128)c.branches[h]}};
    c.last = oracle("test header", q, 128);
    L a[6] = {c.x.a, c.x.b, q[1].a, q[1].b, c.roots[h].a, c.roots[h].b};
    auto v = call(cVALUE, a, HI, 64, 0);
    c.x = {v[0].v, v[1].v};
  }
  return 1;
}
static W salt(const Clear &c) { return oracle("salt", &c.last, 32); }
static void keys(const Clear &c) {
  W s = salt(c), w = prf(s, 1, 0), n = prf(s, 2, VERSION | (u128)BRANCH << 64);
  KW[0] = w.a, KW[1] = w.b, KN[0] = n.a, KN[1] = n.b;
  long e = 4096 - c.h0 % 4096;
  HE = (u128)(e <= WINDOW ? e : 0);
}
static LV flat(const vector<W> &v) {
  LV o;
  for (auto &x : v) o.push_back(x.a), o.push_back(x.b);
  return o;
}
// what the runs of a table export for the cap, in the order in which the step above hashes it
static L2 capdigest(const Clear &c, int v) {
  const Table &t = SH.t[v];
  LV o;
  if (t.a <= t.d) o = flat(c.cap[v]), o.resize(2L << t.lgR - t.d);
  else R(k, 1L << t.lgR - t.a) {
      int m = 1 << t.a - t.d;
      L2 z = k << t.a < c.R[v] ? chain(cFOLD, flat(vector<W>(&c.cap[v][k * m], &c.cap[v][0] + k * m + m))) : L2{};
      o.insert(o.end(), z.begin(), z.end());
    }
  return chain(cFOLD, o);
}
static L2 filterdigest(const Clear &c) {
  const Table &t = SH.t[TAGS];
  long n = 17L << t.a;
  LV o(2L << t.lgR - t.a);
#pragma omp parallel for
  R(k, o.size() / 2) {
    LV x(n);
    R(i, n) if (k * n + i < c.filter.size()) x[i] = c.filter[k * n + i];
    L2 z = chain(cFILTER, x);
    o[2 * k] = z[0], o[2 * k + 1] = z[1];
  }
  return chain(cFOLD, o);
}
static L2 boundchain(const Clear &c) {
  L a[6] = {};
  for (u128 b : c.bounds) {
    a[2] = b;
    auto v = call(cBOUNDS, a, HI, 64, 0);
    a[0] = v[0], a[1] = v[1];
  }
  return {a[0], a[1]};
}
static L value(L a, L b, L label, L e) { return GA + a + D1 * b + D2 * label + D3 * e; }
static L surplusproduct(const Clear &c) {
  L p = 1;
  for (u128 s : c.surplus) p = p * value((u128)(u32)s, s >> 32, cls(cWORD, 0), 0);
  return p;
}
