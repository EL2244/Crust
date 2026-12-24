// master_table.h: the recursive design's master table M[row, block, word, matrix, id], with 19, 17, 8, 5 and 5 index
// bits. It evaluates the multilinear extension at a point, which decides an accumulator, and makes the suffix rounds
// that move an accumulator's claim to a short point. Include it after seal_tables.h, which has the field F, the two
// triples of bit matrices (id 0), the ledger's root and the suffix's chain.
//
// How the entries are stored. A row of a circuit's matrix is cut by tiles of four blocks, and each distinct piece is a
// form, stored once. A row that several circuits share is stored once, with the set of their ids. Rows that repeat
// over 2^e copies are stored once too: row index and block index are shifted right by e (only the row index, for a
// block that the copies share). A group holds pieces with one set of ids, one pair of shifts and one value of the high
// bits of the row and of the tile. It lists them by tile and then by matrix, so that nearby rows are read together.
#pragma once
struct MasterTable {
  enum { ROWB = 19, BLKB = 17, WRDB = 8, SELB = 10, VARS = 54, RLO = 14, TLO = 10, MAXSH = 7 };
  struct Group {
    u32 ids, sr, sb, rhi, thi, t0, t1; // set of ids, shifts, high bits, range of tiles
  };
  vector<Group> group;
  vector<u32> tile, first;  // low bits of a tile << 5 | matrix, and its range of pieces
  vector<u32> shared;       // where a tile's runs begin: pieces of several rows with one form, which share a product
  vector<u32> piece;        // form << 14 | low bits of the row
  vector<u32> start, entry; // a form's range of entries; coefficient << 10 | block in the tile << 8 | word
  vector<u8> uses;          // bit e: the form occurs with block shift e
  EV coef;                  // 0 to 2: 1, y, y^2; 3: the triple (1, y, y^2) on three words in a row
  const Cy *triples;

  void read(const u8 *&p, const u8 *e, const Cy *t) {
    triples = t;
    auto vi = [&] {
      u64 x = 0;
      for (int s = 0;; s += 7) {
        BAD(p == e || s > 35)
        x |= (u64)(*p & 127) << s;
        if (*p++ < 128) return x;
      }
    };
    u64 n = vi();
    BAD(n >> 20 || 24 * n > size_t(e - p))
    coef = {{1}, {0, 1}, {0, 0, 1}, {}};
    coef.resize(n + 4);
    for (u32 i = 4; i < n + 4; i++, p += 24) memcpy(&coef[i], p, 24);
    n = vi();
    BAD(n >> 18)
    for (start = {0}; n--; start.push_back(entry.size()))
      for (u64 z = vi(); z--;) {
        u64 x = vi();
        BAD(x >> 10 >= coef.size() || x >> 10 == 3 && (x & 255) > 253)
        entry.push_back(x);
      }
    uses.assign(start.size(), 0);
    first = {0};
    for (n = vi(); n--;) {
      Group g;
      for (u32 *x : {&g.ids, &g.sr, &g.sb, &g.rhi, &g.thi}) *x = vi();
      BAD(g.ids & 1 || g.sr >= MAXSH || g.sb && g.sb != g.sr)
      u32 rb = ROWB - g.sr, tb = BLKB - 2 - g.sb;
      BAD(g.rhi >> rb - min<u32>(rb, RLO) || g.thi >> tb - min<u32>(tb, TLO))
      g.t0 = tile.size();
      u64 y = 0, t = 0;
      for (u64 r = vi(); r--; first.push_back(piece.size())) {
        t += vi();
        BAD(t >> 5 + min<u32>(tb, TLO))
        tile.push_back(t);
        for (int runs = 0; runs < 2; runs++) { // single pieces, and then runs
          if (runs) shared.push_back(piece.size());
          for (u64 z = vi(); z--;) {
            u64 f = vi();
            BAD(f + 1 >= start.size())
            uses[f] |= 1 << g.sb;
            for (u64 m = runs ? vi() : 1; m--;) {
              u64 x = vi();
              y += x >> 1 ^ -(x & 1);
              BAD(y >> min<u32>(rb, RLO))
              piece.push_back(f << 14 | y);
            }
          }
        }
      }
      g.t1 = tile.size();
      group.push_back(g);
    }
  }

  // eq(x, index) over n coordinates, for one index
  static E3 eq1(const E3 *x, int n, u32 i) {
    E3 s{1};
    for (int b = 0; b < n; b++) s = s * (i >> b & 1 ? x[b] : x[b] ^ E3{1});
    return s;
  }
  // Tables for the row coordinates r and the block coordinates u, for each shift in use
  struct Weights {
    EV row[MAXSH], tile[MAXSH];
    const E3 *r, *u;
    E3 rowhi(const Group &g) const { return g.sr + RLO < ROWB ? eq1(r + g.sr + RLO, ROWB - RLO - g.sr, g.rhi) : E3{1}; }
    E3 tilehi(const Group &g) const {
      int o = g.sb + 2 + TLO;
      return o < BLKB ? eq1(u + o, BLKB - o, g.thi) : E3{1};
    }
    E3 copies(const Group &g) const { // the sum over the copies c of eq(r, c) eq(u, c)
      E3 s{1};
      for (u32 b = 0; b < g.sb; b++) s = s * (r[b] ^ u[b] ^ E3{1});
      return s;
    }
  };
  Weights weights(const E3 *r, const E3 *u) const {
    Weights w;
    w.r = r;
    w.u = u;
    for (auto &g : group) {
      if (r && w.row[g.sr].empty()) w.row[g.sr] = eq3(r + g.sr, min<int>(RLO, ROWB - g.sr));
      if (u && w.tile[g.sb].empty()) w.tile[g.sb] = eq3(u + g.sb + 2, min<int>(TLO, BLKB - 2 - g.sb));
    }
    return w;
  }
  // The value of every form that occurs with one of the given block shifts, when place (block in the tile, word) has
  // weight e
  EV forms(const EV &e, u32 shifts) const {
    EV d(4096), o(start.size());
    for (int i = 0; i < 1024; i++) d[i + 2048] = (d[i + 1024] = (d[i] = e[i]).my()).my();
    for (int i = 0; i < 1022; i++) d[i + 3072] = d[i] ^ d[i + 1025] ^ d[i + 2050];
    for (size_t f = 0; f + 1 < start.size(); f++)
      if (uses[f] & shifts) {
        E3 s;
        A3 a;
        bool any = 0;
        for (u32 i = start[f]; i < start[f + 1]; i++)
          if (u32 t = entry[i]; t >> 12)
            a.mac(d[t & 1023], coef[t >> 10]), any = 1;
          else
            s ^= d[t];
        o[f] = any ? s ^ a.red() : s;
      }
    return o;
  }
  static EV places(const E3 *u2, const E3 *word) { // eq over the word and two block coordinates
    E3 x[10];
    copy(word, word + 8, x);
    copy(u2, u2 + 2, x + 8);
    return eq3(x, 10);
  }
  EV selectors(const EV &es, const Group &g, const E3 &c) const { // c times the weight of each matrix
    EV s(32);
    for (int q = 0; q < 32; q++) {
      for (u32 m = g.ids; m; m &= m - 1) s[q] ^= es[32 * __builtin_ctz(m) + q];
      s[q] = s[q] * c;
    }
    return s;
  }
  // The linear forms of the triples at the weights eq(u, bit) eq(word), without the factor for the high bits of u
  EV wires(const E3 *u, const E3 *word) const {
    E3 x[14];
    copy(word, word + 8, x);
    copy(u, u + 6, x + 8);
    EV e = eq3(x, 14), n(16385 + triples->op.size() / 2);
    copy(e.begin(), e.end(), n.begin() + 1);
    auto &op = triples->op;
    for (size_t i = 0; i < op.size(); i += 2) n[16385 + i / 2] = n[op[i]] ^ n[op[i + 1]];
    return n;
  }
  // The transpose: weights on the bits (bit << 8 | word) of a block, from weights es[q] eq(r, row) on the rows
  EV bits(const E3 *r, const EV &es) const {
    EV e = eq3(r, 14), m(16385 + triples->op.size() / 2);
    E3 hi = eq1(r + 14, ROWB - 14, 0);
    for (u32 q = 0; q < 6; q++) {
      E3 s = es[q] * hi;
      for (int y = 0; y < 16384; y++)
        if (u32 x = triples->row[q][y]) m[x] ^= s * e[y];
    }
    auto &op = triples->op;
    for (size_t i = op.size(); i; i -= 2) m[op[i - 1]] ^= m[16384 + i / 2], m[op[i - 2]] ^= m[16384 + i / 2];
    return EV(m.begin() + 1, m.begin() + 16385);
  }

  // The table over (matrix, id) at the point x of the first 44 coordinates
  EV values(const E3 *x) const {
    const E3 *r = x, *u = x + ROWB, *word = u + BLKB;
    Weights w = weights(r, u);
    EV t(1 << SELB), o(32 * group.size());
    {
      EV n = wires(u, word);
      E3 hi = eq1(r + 14, ROWB - 14, 0) * eq1(u + 6, BLKB - 6, 0);
      EV own;
      const EV &e = w.row[0].empty() ? own = eq3(r, 14) : w.row[0];
      for (u32 q = 0; q < 6; q++) {
        A3 s;
        for (int y = 0; y < 16384; y++)
          if (u32 i = triples->row[q][y]) s.mac(e[y], n[i]);
        t[q] = s.red() * hi;
      }
    }
    vector<u64> a[MAXSH], b[MAXSH]; // three words and their three pairwise sums, for Karatsuba
    for (int s = 0; s < MAXSH; s++) {
      if (w.row[s].size()) a[s] = Cy::k6(w.row[s]);
      if (w.tile[s].size()) b[s] = Cy::k6(forms(places(u + s, word), 1 << s));
    }
    _Pragma("omp parallel for schedule(dynamic)")
    for (size_t i = 0; i < group.size(); i++) {
      auto &g = group[i];
      const u64 *e = &a[g.sr][0], *d = &b[g.sb][0];
      A3 s[32];
      for (u32 k = g.t0; k < g.t1; k++) {
        A3 v;
        Z l = v.a, h = l;
        u32 j = first[k], end = first[k + 1];
        for (; j < shared[k]; j++) {
          Z c = _mm512_loadu_si512(e + 6 * (piece[j] & 16383)), f = _mm512_loadu_si512(d + 6 * (piece[j] >> 14));
          l ^= CZ(c, f, 0);
          h ^= CZ(c, f, 17);
        }
        while (j < end) {
          u32 form = piece[j] >> 14;
          Z c = _mm512_setzero_si512(), f = _mm512_loadu_si512(d + 6 * form);
          do c ^= _mm512_loadu_si512(e + 6 * (piece[j++] & 16383));
          while (j < end && piece[j] >> 14 == form);
          l ^= CZ(c, f, 0);
          h ^= CZ(c, f, 17);
        }
        v.a = X3(_mm512_shuffle_i64x2(l, l, 0), _mm512_maskz_shuffle_i64x2(0x33, l, l, 0x21),
                 _mm512_shuffle_i64x2(h, h, 4)) ^
              _mm512_maskz_shuffle_i64x2(15, h, h, 10);
        s[tile[k] & 31].mac(w.tile[g.sb][tile[k] >> 5], v.red());
      }
      E3 c = w.rowhi(g) * w.tilehi(g) * w.copies(g);
      for (int q = 0; q < 32; q++) o[32 * i + q] = s[q].red() * c;
    }
    for (size_t i = 0; i < group.size(); i++)
      for (u32 m = group[i].ids; m; m &= m - 1)
        for (int q = 0; q < 32; q++) t[32 * __builtin_ctz(m) + q] ^= o[32 * i + q];
    return t;
  }
  E3 value(const E3 *x) const {
    EV t = values(x), e = eq3(x + VARS - SELB, SELB);
    A3 s;
    for (int i = 0; i < 1 << SELB; i++) s.mac(e[i], t[i]);
    return s.red();
  }

  // Runs f(group, buffer) over all groups. Groups with equal key(group) add into buffers of n elements, one for each
  // thread, and done(group, sum) receives the sum of these buffers.
  template <class A, class B, class C> void sweep(size_t n, A key, B f, C done) const {
    map<u64, vector<u32>> bucket;
    for (u32 i = 0; i < group.size(); i++) bucket[key(group[i])].push_back(i);
    for (auto &[k, v] : bucket) {
      EV sum(n);
      _Pragma("omp parallel")
      {
        EV q(n);
        _Pragma("omp for schedule(dynamic) nowait")
        for (size_t i = 0; i < v.size(); i++) f(group[v[i]], q);
        _Pragma("omp critical")
        for (size_t i = 0; i < n; i++) sum[i] ^= q[i];
      }
      done(group[v[0]], sum);
    }
  }
  // out[((hi << bits | i) << shift) + c] += v[i] times e[c], or times 1 if e is empty
  static void spread(EV &out, const EV &v, u32 hi, int bits, int shift, const EV &e) {
    _Pragma("omp parallel for")
    for (size_t i = 0; i < size_t(1) << bits; i++)
      if (const E3 &x = v[i]; x.a | x.b | x.c) {
        E3 *o = &out[((size_t)hi << bits | i) << shift];
        for (int c = 0; c < 1 << shift; c++) o[c] ^= e.size() ? x * e[c] : x;
      }
  }
  // The restrictions of M to the row, the block and the word coordinates, with the other coordinates taken from x
  EV over_rows(const E3 *x) const {
    const E3 *u = x + ROWB, *word = u + BLKB;
    EV es = eq3(word + WRDB, SELB), out(1 << ROWB), d[MAXSH], n = wires(u, word);
    Weights w = weights(0, u);
    for (int s = 0; s < MAXSH; s++)
      if (w.tile[s].size()) d[s] = forms(places(u + s, word), 1 << s);
    E3 hi = eq1(u + 6, BLKB - 6, 0);
    for (u32 q = 0; q < 6; q++) {
      E3 s = es[q] * hi;
      for (int y = 0; y < 16384; y++)
        if (u32 i = triples->row[q][y]) out[y] ^= s * n[i];
    }
    sweep(
        1 << RLO, [](auto &g) { return g.sr | g.sb << 4 | g.rhi << 8; },
        [&](auto &g, EV &o) {
          EV c = selectors(es, g, w.tilehi(g));
          for (u32 k = g.t0; k < g.t1; k++) {
            E3 s = c[tile[k] & 31] * w.tile[g.sb][tile[k] >> 5];
            for (u32 j = first[k]; j < first[k + 1]; j++) o[piece[j] & 16383] ^= s * d[g.sb][piece[j] >> 14];
          }
        },
        [&](auto &g, EV &o) { spread(out, o, g.rhi, min<int>(RLO, ROWB - g.sr), g.sr, g.sb ? eq3(u, g.sb) : EV()); });
    return out;
  }
  EV over_blocks(const E3 *x) const {
    const E3 *r = x, *word = x + ROWB + BLKB;
    EV es = eq3(word + WRDB, SELB), ew = eq3(word, WRDB), out(1 << BLKB), d[4], m = bits(r, es);
    Weights w = weights(r, 0);
    for (int i = 0; i < 16384; i++) out[i >> 8] ^= m[i] * ew[i & 255];
    vector<u8> in(start.size()); // d[b]: the part of each form in block b of the tile
    _Pragma("omp parallel for")
    for (int b = 0; b < 4; b++) {
      EV e(1024);
      copy(ew.begin(), ew.end(), e.begin() + 256 * b);
      d[b] = forms(e, 255);
    }
    for (size_t f = 0; f + 1 < start.size(); f++)
      for (u32 i = start[f]; i < start[f + 1]; i++) in[f] |= 1 << (entry[i] >> 8 & 3);
    sweep(
        4 << TLO, [](auto &g) { return g.sb | g.thi << 8; },
        [&](auto &g, EV &o) {
          EV c = selectors(es, g, w.rowhi(g));
          for (u32 k = g.t0; k < g.t1; k++) {
            A3 s[4];
            u32 any = 0;
            for (u32 j = first[k]; j < first[k + 1]; j++) {
              u32 f = piece[j] >> 14;
              any |= in[f];
              for (u32 z = in[f]; z; z &= z - 1) s[__builtin_ctz(z)].mac(w.row[g.sr][piece[j] & 16383], d[__builtin_ctz(z)][f]);
            }
            for (int b = 0; b < 4; b++)
              if (any >> b & 1) o[4 * (tile[k] >> 5) + b] ^= c[tile[k] & 31] * s[b].red();
          }
        },
        [&](auto &g, EV &o) { spread(out, o, g.thi, min<int>(TLO + 2, BLKB - g.sb), g.sb, g.sb ? eq3(r, g.sb) : EV()); });
    return out;
  }
  EV over_words(const E3 *x) const {
    const E3 *r = x, *u = x + ROWB;
    EV es = eq3(u + BLKB + WRDB, SELB), out(1 << WRDB), m = bits(r, es), eb = eq3(u, 6);
    Weights w = weights(r, u);
    E3 hi = eq1(u + 6, BLKB - 6, 0);
    for (auto &z : eb) z = z * hi;
    for (int i = 0; i < 16384; i++) out[i & 255] ^= m[i] * eb[i >> 8];
    sweep(
        1024, [](auto &g) { return g.sb; },
        [&](auto &g, EV &o) {
          EV c = selectors(es, g, w.rowhi(g) * w.tilehi(g) * w.copies(g));
          for (u32 k = g.t0; k < g.t1; k++) {
            E3 t = c[tile[k] & 31] * w.tile[g.sb][tile[k] >> 5];
            for (u32 j = first[k]; j < first[k + 1]; j++) {
              E3 s[3] = {t * w.row[g.sr][piece[j] & 16383]};
              s[2] = (s[1] = s->my()).my();
              for (u32 f = piece[j] >> 14, i = start[f]; i < start[f + 1]; i++) {
                u32 kind = entry[i] >> 10;
                E3 *z = &o[entry[i] & 1023];
                if (kind == 3)
                  z[0] ^= s[0], z[1] ^= s[1], z[2] ^= s[2];
                else
                  *z ^= kind < 3 ? s[kind] : *s * coef[kind];
              }
            }
          }
        },
        [&](auto &g, EV &o) {
          EV e = eq3(u + g.sb, 2);
          for (int i = 0; i < 1024; i++) out[i & 255] ^= o[i] * e[i >> 8];
        });
    return out;
  }
};

// The back end that the terminal sees: the ledger's root, the accumulator sent in the clear (G = 0) or moved by the
// suffix rounds (G = 18). compile-seal writes the header, with no id bits, and master-table writes the rest.
struct RecursiveDesign : Cy {
  MasterTable M;
  int ng = 0, bits[16], at0[17];
  RecursiveDesign(const u8 *p, const u8 *e, const u32 *pre, const u8 *net) {
    BAD(e - p < 149)
    G = p[0];
    ib = p[1];
    memcpy(um, p + 2, 128);
    memcpy(key, pre, 96);
    xe[0] = 1;
    memcpy(xe + 1, p + 130, 16);
    BAD(G && G != 18 || ib || memcmp(tag + 6, net, 8) || um[0] != M.VARS || um[1] != 1 || p[146] | p[147] | p[148])
    p += 149;
    for (char *s = (char *)(um + 10); ng < 16 && s[ng]; ng++) bits[ng] = s[ng] - 48;
    u64 ends = 0;
    at0[0] = 0;
    for (int g = 0; g < ng; g++) {
      BAD(bits[g] < 1 || bits[g] > 5)
      ends |= 1ULL << (at0[g + 1] = at0[g] + bits[g]) % 64;
    }
    BAD(at0[ng] != M.VARS || ~ends & (1ULL << 19 | 1ULL << 36 | 1ULL << 44)) // no round spans two kinds of index
    na = 3 * (M.VARS + 1);
    ns = G ? ng : (na + 1) / 2;
    nt = 1;
    numbered = 1;
    for (u32 g = 0; g < ns; g++) sg[g] = G ? 132 + bits[g] - G : 2 * g + 1 < na ? 128 : 64;
    M.read(p, e, this);
    BAD(p != e)
    setup();
  }
  static void load(const void *acc, E3 *a) {
    for (int i = 0; i <= MasterTable::VARS; i++) memcpy(a + i, (u64 *)acc + 3 * i, 24);
  }
  bool decide(const void *acc) override {
    E3 a[MasterTable::VARS + 1];
    load(acc, a);
    E3 y = M.value(a) ^ a[M.VARS];
    return !(y.a | y.b | y.c);
  }
  E3 last; // the prover's value at the end point, and that point's short form
  F lastp[16] = {};
  void tabs(F *pub, bool P) override {
    if (!G) {
      if (!P && !decide(pub + 3)) throw Reject{"decide"};
      return;
    }
    E3 x[MasterTable::VARS], t = last;
    for (int g = 0; g < ng; g++) pts(pub[3 + g], bits[g], x + at0[g]);
    if (!P || memcmp(lastp, pub + 3, 16 * ng)) t = M.value(x);
    F *o = pub + 3 + ng;
    for (u64 a : {t.a, t.b, t.c}) {
      F s = 0;
      for (; a; a &= a - 1) s ^= xe[__builtin_ctzll(a)];
      *o++ = s;
    }
  }
  // in = words 166 to 207 of the 1,984 blocks | acc | x. The cheats are those of Cy::wit.
  vector<u8> wit(const vector<u8> &in, const void *salt, F *sd, int cheat, u64 r) override {
    const u64 *ac = (u64 *)&in[0] + 83328;
    vector<u8> o = imported(in);
    if (!G) {
      dec = decide(ac);
      sd[ns - 1] = 0;
      memcpy(sd, ac, 8 * na);
      return o;
    }
    o.insert(o.end(), (u8 *)salt, (u8 *)salt + 32);
    u64 z[360] = {0x6c637963 | (u64)G << 32}, nz = 6 + (na + 1 & -2);
    memcpy(z + 2, salt, 32);
    if (cheat != 6) memcpy(z + 6, ac, 8 * na);
    memcpy(st, key, 32);
    rd = calls = 0;
    E3 x[MasterTable::VARS + 1]; // new coordinates below at0[g], and the accumulator's from there on
    load(ac, x);
    EV V;
    int end = 0; // V is the restriction to the coordinates from at0[g] up to end
    for (int g = 0; g < ng; g++) {
      int b = at0[g], k = bits[g], n = 1 << k;
      if (b == 0) V = M.over_rows(x), end = 19;
      if (b == 19) V = M.over_blocks(x), end = 36;
      if (b == 36) V = M.over_words(x), end = 44;
      if (b == 44) V = M.values(x), end = 54;
      EV e = eq3(x + b + k, end - b - k), m(n);
      _Pragma("omp parallel if(e.size() > 256)")
      {
        A3 s[32];
        _Pragma("omp for nowait")
        for (size_t h = 0; h < e.size(); h++)
          for (int i = 0; i < n; i++) s[i].mac(V[h << k | i], e[h]);
        _Pragma("omp critical")
        for (int i = 0; i < n; i++) m[i] ^= s[i].red();
      }
      if (!g) {
        E3 u = x[M.VARS];
        EV f = eq3(x, k);
        for (int i = 0; i < n; i++) u ^= m[i] * f[i];
        dec = !(u.a | u.b | u.c);
      }
      for (int j = 1; j < n; j *= 2) // to the basis of monomials
        for (int i = 0; i < n; i++)
          if (i & j) m[i] ^= m[i ^ j];
      bool here = g == r % ng;
      if (cheat == 1 && here) m[1 + r / ng % (n - 1)].a ^= r;
      for (int i = 1; i < n; i++) memcpy(z + nz + 3 * i - 3, &m[i], 24);
      z[nz + 3 * n - 3] = 0;
      o.insert(o.end(), (u8 *)(z + nz), (u8 *)(z + nz + 3 * n - 2) + 3);
      sd[g] = draw((u8 *)z, 8 * (nz + 3 * n - 2), &o.back() - 2, cheat == 7 && here) & ~(F)0 >> 128 - sg[g];
      nz = 0;
      if (cheat == 8 && here) sd[g] ^= r;
      pts(sd[g], k, x + b);
      EV f = eq3(x + b, k), W(e.size());
      _Pragma("omp parallel for if(e.size() > 256)")
      for (size_t h = 0; h < e.size(); h++) {
        A3 s;
        for (int i = 0; i < n; i++) s.mac(V[h << k | i], f[i]);
        W[h] = s.red();
      }
      V.swap(W);
    }
    last = V[0];
    memcpy(lastp, sd, 16 * ng);
    return o;
  }
};
static Cy *open_back_end(const u8 *p, const u8 *e, const u32 *pre, const u8 *net) {
  return e - p > 1 && !p[1] ? new RecursiveDesign(p, e, pre, net) : new Cy(p, e, pre, net);
}
