// The server's plan: it lays the objects out in rows and lists the gadgets that open the window
static const char *FAULT = ""; // tests: one planted fault
static bool fault(const char *s, bool here = 1) {
  static int done;
  return here && !done && !strcmp(FAULT, s) && ++done;
}
static vector<u128> GP; // powers of g
struct Plan {
  Pool p;
  vector<u128> T, flags; // Bodies
  vector<u128> bounds;   // place | row << 32
  struct Word { W w; u32 place, group; };
  struct Tag { W a; int n, c; u64 tag, mark; u32 place; };
  vector<Word> words;
  vector<Tag> tags;
  long rows = 0, cap[KINDS] = {}, units = 0;
  long held = 0;                       // tests: a row that is opened after a later one
  int force = -1;                      // tests: the next cut, if it is forced
  bool dry, over = 0, plain, ghost = 0, shared = 0; // dry: count only
  W x0, x, y = {};
  Tok t = {0, 1, ONE << fNONE}, end;
  long off = 0, lane[4] = {-1, -1, -1, -1}, laneparts[4] = {}; // rows kept for parts of wide memos
  u128 *last = 0;                                             // the word that holds the last object's flag
  int lastbit; long lastunit;
  long count[KINDS] = {};
  static const u128 ON = ONE << fON;
  int limit() { return UNITS - DEPTH - LEAFD - 1; }
  void put(long row, long o, W w) {
    units++;
    if (dry || row >> SH.t[0].lgR) return;
    T[2 * (row * UNITS + o)] = w.a, T[2 * (row * UNITS + o) + 1] = w.b;
    flags[row * (UNITS / 128) + o / 128] |= ONE << o % 128;
  }
  template <class A> A &add(int k, vector<A> &v) {
    count[k]++;
    if (dry) v.clear();
    v.push_back({});
    return v.back();
  }
  long row() { return t.lab >> fROW & 0x1ffff; }
  long fresh(int lg) { // an aligned group of unused rows
    long r = rows + (1L << lg) - 1 & -(1L << lg);
    rows = r + (1L << lg);
    return r;
  }
  static u128 unary(int l) { return (ONE << l) - 1; }
  void leaves(const Tree &r, int l, long i, u128 h) {
    if (!l) return;
    if (l == 3 && 8 * i + 8 <= r[0].size() && count[LRUN] < cap[LRUN]) {
      auto &a = add(LRUN, p.lrun);
      R(j, 8) a.x[j] = r[0][8 * i + j];
      a.lab = h | ON, a.e = GP[8 * i];
      return;
    }
    bool sk = 2 * i + 1 >= r[l - 1].size();
    add(LNODE, p.lnode) = {at(r, l - 1, 2 * i), at(r, l - 1, 2 * i + 1), h | unary(l) << fLEV | (u128)sk << fSKIP | ON, GP[i << l]};
    leaves(r, l - 1, 2 * i, h);
    if (!sk) leaves(r, l - 1, 2 * i + 1, h);
  }
  // opens a tree of kind k (0 block, 1 memo, 2 cells, 3 proving); leaf(l, i, label, e) may take a whole subtree
  template <class F> void nodes(const Tree &r, int k, int l, long i, u128 y, u128 e, F leaf) {
    static const int f[4] = {fLB, fLM, fLC, fLP};
    if (leaf(l, i, y, e) || !l) return;
    bool sk = 2 * i + 1 >= r[l - 1].size(), cheat = fault("skip-memo", k == 1 && !sk && plain);
    u128 z = y | ONE << fKIND + k | unary(l) << f[k] | (u128)i << fIDX;
    add(NODE, p.node) = {at(r, l - 1, 2 * i), at(r, l - 1, 2 * i + 1), z | (u128)(sk && !(ghost && !k && l == 1) || cheat) << fSKIP | ON, e};
    nodes(r, k, l - 1, 2 * i, y, e, leaf);
    if (!sk && !cheat) nodes(r, k, l - 1, 2 * i + 1, y ^ nodeFlip(z).v, mu(e, nodeStep(z).v), leaf);
  }
  void closerow() {
    if (last && !dry) *last |= ONE << lastbit, lastflag();
    last = 0, t.ptr = 0, off = 0;
  }
  void lastflag() { if (!dry && !(row() >> SH.t[0].lgR)) T[2 * (row() * UNITS + lastunit) + 1] |= ONE << 25; }
  vector<Tok *> since; // tokens read since the last object with units: they carry a null pointer if the row closes
  void cut(const Block &k, long leaf, long &ctr, int lg) {
    if (!dry) for (auto q : since) q->ptr = 0;
    closerow();
    auto &c = add(CUT, p.cut);
    rows += fault("first-row");
    long r = held && !lg ? exchange(held, 0) : fresh(lg);
    if (fault("rows-fall", r > 0 && !lg)) held = r, r = fresh(0);
    bool fake = fault("root");
    leaf ^= fault("leaf-index", (leaf | 1) < k.leaves[0].size());
    c.leaf = k.leaves[0][leaf], c.y = y, c.lf = t.leaf, c.lab = t.lab | ON, c.opt = leaf | (u128)r << fROW, c.ctr = fake ? 0 : GP[ctr++];
    bool first = t.lab >> fNONE & 1;
    put(r, 0, {(u128)leaf, 0});
    if (!first) put(row(), limit(), c.leaf);
    R(i, LEAFD) {
      c.sib[i] = at(k.leaves, i, leaf >> i ^ 1);
      if (fake && !i) c.sib[i].a ^= 1;
      put(r, 1 + i, c.sib[i]);
      if (!first) put(row(), limit() + 1 + i, c.sib[i]);
    }
    bounds.push_back(place(t.lab).v | (u128)r << 32);
    L a[6] = {y.a, y.b, bounds.back()};
    auto v = call(cBOUNDS, a, HI, 64, 0);
    y = {v[0].v, v[1].v};
    t = {GP[START], t.leaf, t.lab & ~(unary(17) << fROW | ONE << fNONE) | (u128)r << fROW | ONE << fFRESH};
    off = START;
  }
  void step(long leaves, long size) { // after an object
    t.lab = (t.lab & ~(ONE << fFRESH)) + (ONE << fPLACE);
    t.leaf = mu(t.leaf, GP[leaves]), t.ptr = GP[off += size];
    since.clear();
  }
  void bundle(const Block &k, const Bundle &b, u128 par, long &leaf, long &ctr) {
    bool wa = b.c > 32, wm = b.m > 128, fit = !wa && b.m == 3 + ENTRY * b.c, q = fit && (u64)b.memo[0].a == VERSION;
    long g = wa ? 288 : b.c + 2 * b.n, size = 6 + g + (wm ? 0 : b.m);
    if (force >= 0) cut(k, leaf, ctr, force), force = -1, shared = 1;
    else if (wa && shared) shared = 0;
    else if (!off || off + size > limit() || wa) cut(k, leaf, ctr, wa ? b.cells.size() - 6 : 0);
    long r = row(), rm = r, pm = off + 6 + g, ln = 0;
    if (wm) { // the first lane that has room, in rows kept for memos of this many parts
      int lg = lgc((b.m + 255) / 256), w = min(b.m, 256);
      while (ln < 4 && (lane[ln] < 0 || laneparts[ln] != lg || START + 256 * ln + w > UNITS - DEPTH)) ln++;
      if (ln == 4) {
        long z = fresh(lg);
        R(i, 4) lane[i] = z, laneparts[i] = lg;
        ln = 0;
      }
      rm = lane[ln], lane[ln] = -1, pm = START + 256 * ln;
    }
    if (fault("unfiled", fit)) fit = q = 0;
    bool drop = fault("untagged", q), early = fault("entries", q && b.c > 2);
    bool foreign = fault("foreign", fit && !q), gone = fault("skip-root", !fit && b.m), carry = fault("carry", q && b.c > 2);
    int cc = b.c - 2 * (carry || fault("count", q && b.c > 2)); // the number of entries that are filed
    q |= foreign, plain = !fit;
    auto &h = add(HEAD, p.head);
    u128 pl = place(t.lab).v, hp = t.lab & unary(24), sel = (par ^ b.ef & 1) << fPAR;
    h = {b.id, b.td, b.cm, root(b.chunks), root(b.cells), root(b.prov), b.w1a, b.w1b, b.c | (u128)b.m << 64, b.ef,
         unary(b.cells.size() - 1) << fLC | unary(b.chunks.size() - 1) << fLM | (u128)(!b.m || gone) << fSKIP | (u128)fit << 3 |
             (wm ? (u128)rm << fROW | ln : 0),
         {t.ptr, t.leaf, t.lab | par << fIDX + 4 | ON}, wa ? 0 : cc - 1, carry ? carries(cc - 1) ^ cc - 1 ^ b.c ^ 1 : 0};
    W x[6] = {{h.cm_, 1 | pl << 2 | (wm ? (u128)rm << 32 | ln << 26 : 0)}, {b.w1a, b.w1b}, b.id, b.td, {b.ef, 0}, b.cm};
    R(i, 6) put(r, off + i, x[i]);
    u128 y = hp | (u128)r << fROW | sel;
    int d = b.cells.size() - 1;
    nodes(b.cells, 2, d, 0, y, GP[off + 6], [](int, long, u128, u128) { return 0; });
    nodes(b.prov, 3, d, 0, y, t.leaf, [&](int l, long j, u128 z, u128 e) {
      if (l) return 0;
      auto &a = add(GROUP, p.group);
      int n = min(4L, b.n - 4 * j), o = off + 6 + 9 * (j & 31);
      a.a = b.cells[0][j], a.p = GP[o], a.lf = e;
      a.lab = z | (u128)j << fIDX | unary(n - 1) << 112 | (u128)(fit && j == cc - 1) << 115 | ON;
      put(r ^ j >> 5, o, a.a);
      R(i, 2 * n) a.tg[i < 2 * n - 2 ? i : i + 8 - 2 * n] = b.tg[8 * j + i], put(r ^ j >> 5, o + 1 + i, b.tg[8 * j + i]);
      R(i, n) words.push_back({b.tg[8 * j + 2 * i + (sel && !fault("other-word") && strcmp(FAULT, "first-word"))], (u32)pl, (u32)count[GROUP] - 1});
      return 1;
    });
    auto pending = [&](long i) { return fit && (!i || q && !drop && i % ENTRY == 8 && i < ENTRY * cc && !(early && i > 8 + ENTRY)); };
    if (b.m && !gone)
      nodes(b.chunks, 1, b.chunks.size() - 1, 0, (u128)rm << fROW, GP[pm], [&](int l, long i, u128 z, u128 e) {
        long a = i << l + 3, n = min<long>(b.m - a, 8L << l);
        int kind = !l ? CHUNK : l == 3 && n == 60 && count[RUN60] < cap[RUN60] ? RUN60 : l == 2 && n == 32 && count[RUN32] < cap[RUN32] ? RUN32 : 0;
        if (!kind) return 0;
        W *o;
        u128 *lab;
        if (kind == RUN60) { auto &s = add(kind, p.r60); o = s.x, lab = &s.lab, s.p = e; }
        else if (kind == RUN32) { auto &s = add(kind, p.r32); o = s.x, lab = &s.lab, s.p = e; }
        else { auto &s = add(kind, p.chunk); o = s.x, lab = &s.lab, s.p = e; }
        *lab = z | (u128)i << fIDX | 1;
        int mid = (n - 1) / 2;
        bool moved = fault("chunk", !l && mid == 1 && wm && !ln && !fit);
        if (!l) *lab |= unary(mid) << 112 + 2 * moved | (u128)(n & 1) << 115;
        R(j, n) {
          int d = moved && j < 2 ? 4 : 0, s = l || j < 2 * mid ? j + d : 6 + j - 2 * mid;
          o[s] = b.memo[a + j], *lab |= (u128)pending(a + j) << 64 + s;
          put(rm ^ a + j >> 8, pm + (a + j + d & 255), o[s]);
        }
        return 1;
      });
    if (fit) {
      W A = b.cells[0][cc - 1], t0 = b.memo[8];
      u128 z = hp | (u128)(cc - 1) << fC1 | ON;
      t0.b ^= (u128)fault("false-tag", q) << 64;
      add(FILE_, p.file) = {A, b.memo[0], q && !drop ? t0 : W{}, GP[off + 6 + 9 * (cc - 1)], GP[pm],
                            z | (u128)r << fROW | (u128)rm << 64 | (u128)(q && !drop) << 112, foreign};
      R(a, q && !drop ? early ? 2 : cc : 0) {
        const W &tw = a ? b.memo[8 + ENTRY * a] : t0;
        if (a) add(ENTRY_, p.entry) = {A, tw, GP[pm], z | (u128)rm << fROW | ONE << fHOT + a | (u128)(a + 1 < cc && !early) << 112};
        tags.push_back({A, (int)a, cc, (u64)(tw.b >> 64), a ? (u64)a : (u64)(b.memo[0].a >> 64), (u32)pl});
      }
    }
    lasthead = count[HEAD] - 1, last = &h.opt, lastbit = 2, lastunit = off;
    step(b.n + 1, size), leaf += b.n + 1;
    if (wa && !fault("wide-open")) closerow();
  }
  long lasthead;
  void window(const vector<Block> &K, long h0, W start) {
    R(k, KINDS) cap[k] = SH.n[0][k] * runs(0) + SH.n[1][k] * runs(1);
    if (!dry) {
      T.assign((size_t)UNITS * 2 << SH.t[0].lgR, 0), flags.assign((size_t)UNITS / 128 << SH.t[0].lgR, 0);
      long n = 0; // no vector that holds a token may move
      for (auto &k : K) n += k.obj[0].size();
      p.head.reserve(n), p.mint.reserve(n), p.stamp.reserve(n + 1), p.blk.reserve(K.size());
    }
    x = x0 = start;
    R(h, K.size()) {
      auto &k = K[h];
      u128 par = h0 + h >> 12 & 1;
      long leaf = 0, ctr = 0, nb = k.b.size(), nr = k.obj[0].size() - nb;
      Blk &b = add(BLOCK, p.blk);
      b.x = x, b.tree = root(k.obj), b.r15 = root(k.leaves), b.wr = nb | (u128)nr << 64, b.l = k.leaves[0].size(), b.sum = nb + nr;
      b.sum += ghost = fault("ghost", k.mints.empty() && b.sum > 1 && b.sum % 2);
      b.lab = h | par << fPAR | unary(k.obj.size() - 1) << fLB | (u128)!b.sum << fSKIP | (u128)!!b.l << fSKIP - 1 | ON;
      if (b.sum) nodes(k.obj, 0, k.obj.size() - 1, 0, h | par << fPAR, 0, [](int, long, u128, u128) { return 0; });
      if (b.l) leaves(k.leaves, LEAFD, 0, h);
      bool swap = fault("reorder", nb > 2);
      R(i, nb) {
        if (fault("omit", h > 5 && i == nb - 1)) continue;
        if (fault("wide-shared", i + 1 < nb && k.b[i].n == 4 && k.b[i].m == 60 && k.b[i + 1].c > 32 && k.b[i + 1].m > 128)) force = k.b[i + 1].cells.size() - 6;
        bundle(k, k.b[swap && i < 2 ? 1 - i : i], par, leaf, ctr);
      }
      auto phase = [&](int j) {
        b.t[j] = t, since.push_back(&b.t[j]);
        t.lab = t.lab & ~((u128)3 << fPHASE) | (u128)(j + 1) % 3 << fPHASE;
      };
      phase(0);
      auto stamps = k.stamps;
      stamps.resize(stamps.size() + ghost);
      for (auto &s : stamps) {
        auto &o = add(STAMP, p.stamp) = {s, {t.ptr, t.leaf, t.lab | par << fIDX + 4 | ON}};
        since.push_back(&o.t), t.lab += ONE << fPLACE;
      }
      phase(1);
      for (auto &s : k.mints) {
        if (!off || off + 2 > limit()) cut(k, leaf, ctr, 0);
        auto &o = add(MINT, p.mint) = {s, {t.ptr, t.leaf, t.lab | par << fIDX + 4 | ON}};
        put(row(), off, {0, 2 | place(t.lab).v << 2}), put(row(), off + 1, s);
        last = &o.t.lab, lastbit = fSKIP, lastunit = off;
        step(1, 2), leaf++;
      }
      phase(2);
      b.ctr = GP[ctr];
      t.lab = (t.lab & ~unary(24)) | h + 1, t.leaf = 1;
      L a[6] = {x.a, x.b, k.head.a, k.head.b, k.root.a, k.root.b};
      auto v = call(cVALUE, a, HI, 64, 0);
      x = {v[0].v, v[1].v};
    }
    if (!dry) for (auto q : since) q->ptr = 0;
    closerow();
    end = t;
    R(k, KINDS) over |= count[k] > cap[k];
    over |= rows > 1L << SH.t[0].lgR;
  }
};
