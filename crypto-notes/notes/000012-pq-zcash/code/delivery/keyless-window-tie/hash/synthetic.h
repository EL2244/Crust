// A synthetic window: blocks in the chain's format, with random contents and true hashes
static W toW(const L2 &x) { return {x[0].v, x[1].v}; }
static L2 toL(const W &x) { return {L(x.a), L(x.b)}; }
static bool zero(const W &x) { return !(x.a | x.b); }
struct Rng { // SplitMix64
  u64 s;
  u64 operator()() { u64 z = s += 0x9e3779b97f4a7c15; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9; z = (z ^ z >> 27) * 0x94d049bb133111eb; return z ^ z >> 31; }
  u128 w() { u128 a = (*this)(); return a << 64 | (*this)(); }
  W word() { u128 a = w(); return {a, w()}; }
};
typedef vector<vector<W>> Tree; // levels, from the leaves up
static Tree tree(int t, vector<W> x, int depth = -1) {
  Tree r{x};
  if (depth < 0) depth = lgc(x.size());
  R(l, depth) {
    vector<W> y((r[l].size() + 1) / 2);
    R(i, y.size()) y[i] = toW(H(t, {toL(r[l][2 * i]), 2 * i + 1 < r[l].size() ? toL(r[l][2 * i + 1]) : L2{}}));
    r.push_back(y);
  }
  return r;
}
static W root(const Tree &t) { return t.back().empty() ? W{} : t.back()[0]; }
static W at(const Tree &t, int l, size_t i) { return i < t[l].size() ? t[l][i] : W{}; }
struct Bundle {
  int n, c, m;
  u128 w1a, w1b, ef;
  W id, td, cm, wtxid;
  vector<W> tg, memo;
  Tree cells, prov, chunks;
  long bytes() const { return 60 + 32 * c + 64 * n + 32 * m; }
};
struct Block { vector<Bundle> b; vector<W> stamps, mints; Tree obj, leaves; W head, root; };
static Bundle bundle(Rng &g, int n, int m, int version, long epoch) {
  Bundle b{n, (n + 3) / 4, m};
  b.w1a = n | (u128)(g() >> 20) << 64, b.w1b = BRANCH | (u128)(g() >> 40) << 64; // n, vbal; branch, expiry
  b.ef = epoch - (epoch && g() % 8 == 0) | (u128)(g() >> 48) << 64;          // epoch, fee
  b.id = g() % 16 ? W{} : g.word(), b.td = zero(b.id) ? W{} : g.word(), b.cm = g.word();
  vector<W> a, p, c;
  R(i, 2 * n) b.tg.push_back(g.word());
  R(i, m) b.memo.push_back(i ? g.word() : W{version | (u128)g() << 64, 2 | (u128)49 << 64});
  auto run = [](int t, const vector<W> &x, int i) {
    vector<L2> y;
    for (size_t j = 8 * i; j < x.size() && j < 8 * i + 8; j++) y.push_back(toL(x[j]));
    return toW(H(t, y));
  };
  R(j, b.c) a.push_back(g.word()), p.push_back(run(tPAIRS, b.tg, j));
  R(j, (m + 7) / 8) c.push_back(run(tCHUNK, b.memo, j));
  b.cells = tree(tCELLS, a), b.prov = tree(tPROVING, p), b.chunks = tree(tMEMO, c);
  L2 tx = H(tTXID, {{b.w1a, b.w1b}, {b.c | (u128)m << 64, 0}, toL(b.id), toL(b.td), toL(root(b.chunks)), toL(root(b.cells))});
  b.wtxid = toW(H(tWTXID, {{b.ef, 0}, toL(b.cm), {}, tx, toL(root(b.prov))}));
  return b;
}
static void seal(Block &k) {
  vector<W> o, l;
  for (auto &b : k.b) {
    o.push_back(b.wtxid);
    R(i, b.n) l.push_back(b.tg[2 * i]);
    l.push_back(b.cm);
  }
  for (auto &x : k.stamps) o.push_back(x);
  for (auto &x : k.mints) o.push_back(x), l.push_back(x);
  k.obj = tree(tBLOCK, o), k.leaves = tree(tNODE, l, LEAFD);
  L2 z = toL(root(k.leaves));
  for (int i = LEAFD; i < 25; i++) z = H(tNODE, {z, {}});
  k.root = l.empty() ? W{} : toW(z);
  k.head = toW(H(tHEAD, {{k.b.size() | (u128)(o.size() - k.b.size()) << 64, (u128)l.size()}, toL(root(k.obj))}));
}
// kinds of junk, as (actions, memo words, version) repeated until the block's 2^21 bytes are full
struct Junk { const char *name; int k[2][3]; };
static const Junk JUNK[] = {{"payments", {{4, 60, VERSION}}},          {"memo129", {{1, 129, 2}}},
                            {"memo215", {{1, 215, 2}}},                {"memo-long", {{1, 32768, 2}}},
                            {"entries", {{128, 3 + 57 * 32, VERSION}}}, {"actions", {{4095, 0, 0}}},
                            {"small", {{1, 0, 0}}},                    {"memo1", {{1, 1, 2}}},
                            {"wide-small", {{129, 0, 0}, {1, 0, 0}}},  {"memo23", {{1, 23, 2}}},
                            {"mints", {{4, 60, VERSION}}}}; // the last also has 512 mints
// a block with a Poisson number of payments, of which a share has odd forms; or a block of junk
static Block block(u64 seed, long height, double mean, double odd, const Junk *j, long limit = 1 << 21) {
  Rng g{seed * 0x100000001b3 + height};
  Block k;
  long e = height >> 12, n = 0, used = 0;
  if (j)
    for (int i = 0;; i++) {
      auto *s = j->k[j->k[1][0] ? i & 1 : 0];
      if ((used += 60 + 32 * ((s[0] + 3) / 4 + s[1]) + 64 * s[0]) > limit - 40000) break;
      k.b.push_back(bundle(g, s[0], s[1], s[2], e));
    }
  else {
    for (double t = 0; (t -= log((g() + 1.) / 0x1p64)) < mean;) n++;
    R(i, n) {
      if (g() / 0x1p64 >= odd) { k.b.push_back(bundle(g, 4, 60, VERSION, e)); continue; }
      int c = 1 + g() % 5, a = 4 * c - g() % 4, u = g() % 16;
      if (u == 0) a = 129 + g() % 200;
      k.b.push_back(bundle(g, a, u < 2 ? g() % 300 : u < 4 ? g() % 20 : 3 + ENTRY * c, u == 5 ? 2 : VERSION, e));
    }
  }
  R(i, !k.b.empty() + (g() % 8 == 0 && k.b.size() > 1)) k.stamps.push_back(g.word());
  R(i, j && *j->name == 'm' && j->name[1] == 'i' ? 512 : g() % 4 == 0) k.mints.push_back(g.word());
  seal(k);
  return k;
}
