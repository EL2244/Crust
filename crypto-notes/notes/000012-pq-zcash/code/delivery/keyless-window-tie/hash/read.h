// The wallet's rules for reading rows, for tests against the blocks (native code)
struct Reader {
  const Clear &c;
  const u128 *T;
  W unit(long r, long o) const { return {T[2 * (r * UNITS + o)], T[2 * (r * UNITS + o) + 1]}; }
  struct Object { int kind; u32 place; long off, size; int n, c, m; bool last, wa, wm; u128 tag; };
  Object object(long r, long o) const {
    W d = unit(r, o);
    Object x = {(int)d.b & 3, (u32)(d.b >> 2) & 0x7fffff, o, 2, 0, 0, 0, (bool)(d.b >> 25 & 1), 0, 0, d.b};
    if (x.kind == 2) return x;
    x.n = unit(r, o + 1).a & 4095, x.c = d.a & 2047, x.m = d.a >> 64 & 65535, x.wa = x.c > 32, x.wm = x.m > 128;
    x.size = 6 + (x.wa ? 288 : x.c + 2 * x.n) + (x.wm ? 0 : x.m);
    return x;
  }
  long boundary(u32 place) const { // the last boundary at or below the place
    return upper_bound(c.bounds.begin(), c.bounds.end(), place, [](u32 p, u128 b) { return p < (u32)b; }) - c.bounds.begin() - 1;
  }
  // the wtxid of the bundle at a place, from the rows that the wallet fetches; 0 for "none"
  W bundle(u32 place) const {
    long b = boundary(place);
    if (b < 0) return {};
    long r = c.bounds[b] >> 32;
    Object x = object(r, START);
    while (x.place < place && !x.last) x = object(r, x.off + x.size);
    if (x.place != place || x.kind != 1) return {};
    vector<W> a, p, k;
    R(j, x.c) {
      long q = r ^ j >> 5, o = x.off + 6 + 9 * (j & 31);
      vector<L2> y;
      R(i, 2 * min<long>(4, x.n - 4 * j)) y.push_back(toL(unit(q, o + 1 + i)));
      a.push_back(unit(q, o)), p.push_back(toW(H(tPAIRS, y)));
    }
    long rm = x.wm ? x.tag >> 32 & 0x1ffff : r, om = x.wm ? START + 256 * (x.tag >> 26 & 3) : x.off + x.size - x.m;
    R(j, (x.m + 7) / 8) {
      vector<L2> y;
      for (long i = 8 * j; i < x.m && i < 8 * j + 8; i++) y.push_back(toL(unit(rm ^ i >> 8, om + (i & 255))));
      k.push_back(toW(H(tCHUNK, y)));
    }
    auto u = [&](int i) { return toL(unit(r, x.off + i)); };
    return toW(H(tWTXID, {u(4), u(5), {}, H(tTXID, {u(1), {u(0)[0], 0}, u(2), u(3), toL(root(tree(tMEMO, k))), toL(root(tree(tCELLS, a)))}),
                          toL(root(tree(tPROVING, p)))}));
  }
  // the direct test on the row of boundary b: its leaves climb to their blocks' roots
  bool direct(long b) const {
    long r = c.bounds[b] >> 32, end = UNITS - DEPTH - LEAFD - 1, h = (u32)c.bounds[b] >> 14, from = unit(r, 0).a;
    Object x = object(r, START);
    if (x.wa) return 1;
    vector<W> l;
    auto climb = [&](bool first, bool tail) {
      long a = first ? from : 0;
      if (tail) l.push_back(unit(r, end));
      R(i, 25) {
        long e = a + l.size() - 1;
        if (a & 1) l.insert(l.begin(), unit(r, 1 + i)), a--;
        if (~e & 1) l.push_back(tail && i < LEAFD ? unit(r, end + 1 + i) : W{});
        R(j, l.size() / 2) l[j] = toW(H(tNODE, {toL(l[2 * j]), toL(l[2 * j + 1])}));
        l.resize(l.size() / 2), a /= 2;
      }
      bool ok = l[0].a == c.roots[h].a && l[0].b == c.roots[h].b;
      l.clear();
      return ok;
    };
    for (bool first = 1;; x = object(r, x.off + x.size)) {
      if (x.place >> 14 != h) {
        if (!climb(first, 0)) return 0;
        first = 0, h = x.place >> 14;
      }
      R(i, x.n) l.push_back(unit(r, x.off + 7 + 9 * (i / 4) + 2 * (i % 4)));
      l.push_back(unit(r, x.off + (x.kind == 1 ? 5 : 1)));
      if (x.last) return climb(first, b + 1 < c.bounds.size() && (u32)c.bounds[b + 1] >> 14 == h);
    }
  }
};
static void read_all(const Clear &c, const vector<u128> *T, const vector<Block> &K, const Plan &P) {
  Reader r{c, T[BODIES].data()};
  long n = 0, ok = 0, none = 0, nn = 0, dir = 0, w = 0, tg = 0;
  R(h, K.size()) {
    R(i, K[h].b.size()) { W x = r.bundle(h << 14 | i); n++, ok += x.a == K[h].b[i].wtxid.a && x.b == K[h].b[i].wtxid.b; }
    for (long i = K[h].b.size(); i <= K[h].obj[0].size(); i++) nn++, none += zero(r.bundle(h << 14 | i));
  }
  R(b, c.bounds.size()) dir += r.direct(b);
  for (auto &x : P.words) {
    u128 p = prf({KW[0].v, KW[1].v}, x.w.a, x.w.b).a, e = (p >> LGB & (ONE << 44) - 1) | ONE << 44 | (u128)x.place << 45;
    long b = p & (1 << LGB) - 1, f = count(c.surplus.begin(), c.surplus.end(), b | e << 32);
    R(j, 96) f += !memcmp((u8 *)&T[WORDS][b / 2 * SH.t[WORDS].words] + 9 * (b % 2 * 96 + j), &e, 9);
    w += f == 1;
  }
  for (auto &x : P.tags) {
    u64 nu = H(tNONCE, {toL(x.a), {(u128)x.n, 0}})[0].v;
    long k = lower_bound(c.filter.begin(), c.filter.end(), nu, [](u128 y, u64 v) { return (u64)y < v; }) - c.filter.begin();
    tg += !memcmp((u8 *)&T[TAGS][k / 17 * SH.t[TAGS].words] + 20 * (k % 17), &x.tag, 8);
  }
  printf("read back: bundles %ld of %ld, other places empty %ld of %ld, direct tests %ld of %ld, words %ld of %ld, tags %ld of %ld\n", ok, n, none,
         nn, dir, c.bounds.size(), w, P.words.size(), tg, P.tags.size());
}
