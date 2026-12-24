// tables.h: layout and tables. Slot c mirrors slot 0 (place ^ c flip, slot + c 2^14, row + c 2^15); kinds of a slot
// share places, slots and rows.
// c = slot, or -1 (global: index 0)
struct Cellt {
  u32 y[8], tag[5];
  int ds, l0, c, call[5];
};
struct Chunk {
  int cls;
  vector<u32> pos, row;
  vector<u16> sl, ip, st;
};
#define CHK_ 3000
struct Tab {
  vector<Chunk> ch;
  vector<K> kt;
  u32 nrows, ns, ng, nwords, nent, nk, kw[5], kr[6], kc[5], pool;
  int nfree;
  vector<u32> pos, spos, rp, gs, g1, gk, p1, pk, ri;
  vector<u8> rc;
  vector<K> kk;
  vector<Cellt> ce;
  vector<Dset> dset; // rc: 0..4 kind, 5 global
  u32 Y[NS][8], Zt[NS + 1][32], T[2 * NS + 1][64], val[2 * NS], pub[11], mk[NS][4], pp[NS];
  enum { HS = 1 << 14, HR = 1 << 15 };
  void build(Prog &p) {
    int n1 = P.n1, N = n1 * P.G, gc = P.gc, nc = p.calls.size(), dc = p.c0[1] - p.c0[0], dm = -1, dl = -1;
    u32 dv = p.v0[1] - p.v0[0], F = P.flip(), nv0 = p.nv;
    if (p.v0[NS] - p.v0[0] != NS * dv || (int)(p.c0[NS] - p.c0[0]) != NS * dc) DIE("slots differ");
    ce.assign(N, Cellt());
    for (auto &e : ce) {
      memset(&e, 0, sizeof e);
      e.c = -2;
      e.ds = -1;
      for (auto &x : e.y) x = NO;
      for (auto &x : e.call) x = -1;
    }
    vector<u8> tv(nv0, 0), keep(N, 0);
    for (u32 v : p.Zt[0]) tv[v] = 1;
    for (int i = 0; i < P.NT; i++) tv[p.T[0][i]] = 1;
    tv[p.val[0]] = 1;
    auto at = [&](int i) { return i % n1 + n1 * NS * (i / n1); };
    auto set = [&](int k, int i, int cl) {
      for (int c = 0; c < NS; c++) {
        Call &a = p.calls[i + c * dc];
        Cellt &e = ce[a.cell = cl + c * n1];
        e.c = c;
        e.call[k] = i + c * dc;
        e.tag[k] = a.tag;
        if (k == 1) e.ds = a.ds, e.l0 = a.l0;
      }
    };
    {
      int w = n1 * (gc - 1), n = 0;
      for (int ps = 0; ps < 4; ps++)
        for (int i = p.c0[0]; i < (int)p.c0[1]; i++) {
          Call &a = p.calls[i];
          if (a.sec != 2 || a.cell >= 0) continue;
          bool t = 0;
          for (u32 v : a.x) t |= tv[v];
          if (!ps) {
            if (a.cls >= 0)
              set(1, i, at((a.cls & 15) + n1 * (a.cls >> 4 & 7)));
            else if (a.cls == -2)
              set(1, i, at(w++));
          } else if (ps == 1 ? a.cls == -1 : ps == 3 || !t) {
            while (n < gc * n1 && ce[at(n)].c >= 0) n++;
            if (n >= gc * n1) DIE("child too large");
            set(1, i, at(n));
          }
          if (a.cell >= 0) keep[a.cell] = t;
        }
    }
    for (int k = 1; k < 5; k++) {
      int n = 0;
      kc[k] = 0;
      for (int i = p.c0[0]; i < (int)p.c0[1]; i++)
        if (p.calls[i].sec == 1 + k) {
          kc[k]++;
          if (k > 1) {
            while (n < gc * n1 && (ce[at(n)].c < 0 || keep[at(n)])) n++;
            if (n >= gc * n1) DIE("kind %d too large", k);
            set(k, i, at(n++));
          }
        }
    }
    {
      int n = N - 1;
      for (int ps = 0; ps < 3; ps++)
        for (int i = 0; i < nc; i++) {
          Call &a = p.calls[i];
          if (a.sec || ps != (a.cls == -3 ? 0 : a.cls < -4 ? 2 : 1)) continue;
          int m = ps ? n : NS * gc * n1 - 1;
          while (m >= 0 && ce[m].c != -2) m--;
          if (m < 0 || (!ps && !P.wide(m / n1))) DIE("too many calls");
          if (ps)
            n = m;
          else
            dm = dl = m;
          if (a.cls == -5) dl = m;
          ce[a.cell = m].c = -1;
          ce[m].call[0] = i;
          ce[m].tag[0] = a.tag;
        }
    }
    for (auto &a : p.calls)
      if (P.wide(a.cell / n1) && a.J == 2) {
        p.sec = a.sec;
        u32 y = p.var(6);
        for (int j = 2; j < 8; j++) a.y[j] = y + j - 2;
        a.J = 8;
      }
    p.sec = 0;
    pos.assign(p.nv, NO);
    vector<u8> use((size_t)P.kd << P.lw, 0);
    for (size_t q = 0; q < use.size(); q++) use[q] = (int)(q & ((1 << P.lw) - 1)) >= P.wW;
    for (int i = 0; i < N; i++)
      for (int j = 0; j < 10; j++) use[P.cell(i % n1, i / n1, j)] = 1;
    for (auto &a : p.calls)
      for (int j = 0; j < 10; j++) pos[a.x[j]] = P.cell(a.cell % n1, a.cell / n1, j);
    for (int u = 0; u < 1280; u++) use[P.plane(NS, u / 10, u % 10)] = 1;
    for (int c = 0; c < NS; c++)
      for (int k = 0; k < 4; k++) use[pos[p.unit[2 + 5 * c + k]] = P.flagp(c, k)] = 1;
    for (int i = 0; i < N; i++)
      if (ce[i].c >= 0)
        for (int j = 0; j < (P.wide(i / n1) ? 6 : 2); j++) use[ce[i].y[j] = P.cell(i % n1, i / n1, 10 + j)] = 1;
    vector<u32> pl;
    for (u32 q = 0; q < use.size(); q++) {
      int b = q >> (8 + P.lw);
      bool g = b % NS == 0 && (b < NS * gc || b >= P.Gf);
      for (int c = 0; c < NS; c++) g = g && q + c * F < use.size() && !use[q + c * F];
      if (g) pl.push_back(q);
    }
    pool = pl.size();
    u32 pi = 0;
    auto take = [&](u32 i) {
      if (i >= pl.size()) DIE("slot words full");
      for (int c = 0; c < NS; c++) use[pl[i] + c * F] = 1;
      return pl[i];
    };
    for (int i = 0; i < N; i++)
      if (!ce[i].c && P.wide(i / n1))
        for (int j = 6; j < 8; j++) {
          u32 q = take(pi++);
          for (int c = 0; c < NS; c++) ce[i + c * n1].y[j] = q + c * F;
        }
    for (auto &a : p.calls)
      if (a.sec)
        for (int j = 0; j < a.J; j++) pos[a.y[j]] = ce[a.cell].y[j];
    for (u32 v = p.v0[0]; v < p.v0[1]; v++)
      if (pos[v] == NO && p.res[v]) pos[v] = take(pi++);
    kw[0] = pi;
    auto isrow = [&](const Op &o) { return (o.t == DEF || o.t == CHK) && o.sec < 6 && !(P.del >> o.fam & 1); };
    auto mir = [&](u32 v) { return v >= p.v0[1] && v < p.v0[NS] ? p.v0[0] + (v - p.v0[0]) % dv : v; };
    vector<u32> dgr(p.nv, 0), sl(p.nv, NO);
    vector<u8> is(p.nv, 0);
    is[0] = is[p.ub] = 1;
    for (int s = 1; s < 6; s++) is[p.unit[s]] = 1;
    for (int ps = 0; ps < 3; ps++)
      for (auto &o : p.ops)
        if (isrow(o))
          for (u32 e = o.e0; e < o.e1; e++) {
            u32 a = mir(p.en[e].a), b = mir(p.en[e].b);
            if (o.sec && (!p.own[a] || !p.own[b])) DIE("global word in a slot row");
            if (!ps) {
              if (b != p.unit[o.sec]) dgr[a]++, dgr[b]++;
            } else if (ps == 1) {
              if (p.en[e].a == p.en[e].b) is[a] = 1;
            } else if (!is[a] && !is[b])
              is[(pos[a] == NO) != (pos[b] == NO) ? (pos[a] == NO ? a : b) : dgr[a] > dgr[b] ? a : b] = 1;
          }
    for (int k = 1; k < 5; k++) {
      u32 i = pi;
      for (int ps = 1; ps >= 0; ps--)
        for (u32 v = p.v0[0]; v < p.v0[1]; v++)
          if (p.own[v] == 1 + k && pos[v] == NO && is[v] == ps) pos[v] = take(i++);
      kw[k] = i;
    }
    for (u32 v = p.v0[0]; v < p.v0[1]; v++)
      for (int c = 1; c < NS; c++) {
        u32 &q = pos[v + c * dv];
        if (pos[v] == NO || (q != NO && q != pos[v] + c * F)) DIE("mirror %u", v);
        q = pos[v] + c * F;
      }
    u32 f = 0, fr = 0;
    for (u32 v = 0; v < p.nv; v++)
      if (pos[v] == NO) {
        while (f < use.size() && use[f]) f++;
        if (f >= use.size()) DIE("W full at var %u of %u", v, p.nv);
        use[pos[v] = f] = 1;
      }
    for (u8 x : use) fr += !x;
    nwords = fr;
    nfree = 0;
    for (auto &e : ce)
      if (e.c == -1) {
        const Call &a = p.calls[e.call[0]];
        for (int j = 0; j < a.J; j++) e.y[j] = pos[a.y[j]];
      }
    for (int i = 0; i < N; i++)
      if (ce[i].c == -2) ce[i] = ce[i < NS * gc * n1 ? dm : dl], nfree++;
    spos.assign(NS * HS, NO);
    ns = ng = 0;
    {
      vector<u32> sp(use.size(), NO);
      for (u32 v = p.v0[0]; v < p.v0[1]; v++)
        if (is[v]) {
          u32 &s = sp[pos[v]];
          if (s == NO) {
            if (ns >= HS) DIE("slots");
            s = ns++;
          }
          for (int c = 0; c < NS; c++) spos[sl[v + c * dv] = s + c * HS] = pos[v] + c * F;
        }
      for (u32 v = 0; v < p.nv; v++)
        if (is[v] && !p.own[v]) {
          u32 s = HS - 1 - ng / NS + ng % NS * HS;
          ng++;
          if (spos[s] != NO) DIE("slots");
          spos[sl[v] = s] = pos[v];
        }
    }
    for (int c = 0; c < NS; c++) {
      for (int j = 0; j < 8; j++) Y[c][j] = pos[p.Y[c][j]];
      for (int k = 0; k < 4; k++) mk[c][k] = pos[p.mk[c][k]];
      pp[c] = pos[p.pp[c]];
    }
    for (int c = 0; c <= NS; c++)
      for (int j = 0; j < 32; j++) Zt[c][j] = pos[p.Zt[c][j]];
    for (int c = 0; c < P.NN; c++)
      for (int j = 0; j < P.NT; j++) T[c][j] = pos[p.T[c][j]];
    for (int c = 0; c < 2 * NS; c++) val[c] = pos[p.val[c]];
    for (int c = 0; c < 11; c++) pub[c] = pos[c];
    dset = p.dset;
    for (auto &d : dset) {
      if (d.top != NO) d.top = pos[d.top];
      for (int l = 0; l < 6; l++)
        for (auto &o : d.o[l]) o = l < d.nl ? pos[o] : 0;
    }
    vector<u32> loc(p.nv, 0);
    struct E {
      u32 s, q;
      K k;
    };
    vector<E> r;
    rp = {0};
    g1 = {0};
    gk = {0};
    u32 nx = 0, km = 1;
    for (int cl : {1, 2, 3, 4, 0, 5}) {
      if (cl == 0)
        nx = km;
      else if (cl < 5)
        nx = 0;
      else
        km = nx;
      kr[cl] = 0;
      for (auto &o : p.ops)
        if (isrow(o) && o.sec == (cl + 1) % 6) {
          r.clear();
          for (u32 e = o.e0; e < o.e1; e++) loc[p.en[e].a]++, loc[p.en[e].b]++;
          for (u32 e = o.e0; e < o.e1; e++) {
            u32 a = p.en[e].a, b = p.en[e].b;
            if (b != p.unit[o.sec] && (sl[b] == NO || (sl[a] != NO && loc[a] > loc[b]))) std::swap(a, b);
            r.push_back({sl[b], pos[a], p.en[e].k});
          }
          for (u32 e = o.e0; e < o.e1; e++) loc[p.en[e].a] = loc[p.en[e].b] = 0;
          if (o.t == DEF) r.push_back({sl[p.unit[o.sec]], pos[o.v], 1});
          std::sort(r.begin(), r.end(), [](const E &x, const E &y) { return x.s != y.s ? x.s < y.s : x.q < y.q; });
          for (size_t i = 0; i < r.size();) {
            u32 s = r[i].s;
            while (i < r.size() && r[i].s == s) {
              u32 q = r[i].q;
              K k = 0;
              while (i < r.size() && r[i].s == s && r[i].q == q) k ^= r[i++].k;
              if (k == 1)
                p1.push_back(q);
              else if (k)
                pk.push_back(q), kk.push_back(k);
            }
            gs.push_back(s);
            g1.push_back(p1.size());
            gk.push_back(pk.size());
          }
          if (cl == 5 && nx % HR == 0) nx += km;
          if (nx >= (cl == 5 ? 1u * NS * HR : cl == 3 || !cl ? HR : HR / 2)) DIE("rows of class %d", cl);
          rp.push_back(gs.size());
          ri.push_back(nx++);
          rc.push_back(cl);
          kr[cl]++;
        }
      if (cl && cl < 5) km = std::max(km, nx);
    }
    nrows = ri.size();
    nk = pk.size();
    nent = nk + p1.size();
    // the same table in chunks with local numbers, for evaluation: row = groups; group = slot, n1, nk, places, (place,
    // constant)
    std::map<K, u32> cm;
    vector<u32> lp(use.size(), NO), ls(NS * HS, NO);
    vector<u8> did(NS * HS, 0);
    Chunk c;
    auto P_ = [&](u32 q) {
      if (lp[q] == NO) lp[q] = c.pos.size(), c.pos.push_back(q);
      return (u16)lp[q];
    };
    auto S_ = [&](u32 s, int cl) {
      if (ls[s] == NO) {
        ls[s] = c.sl.size();
        c.sl.push_back(s);
        if (!did[s]) {
          did[s] = 1;
          if (cl < 5)
            for (int e = 1; e < NS; e++) did[s + e * HS] = 1;
          c.ip.push_back(s);
          c.ip.push_back(P_(spos[s]));
        }
      }
      return (u16)ls[s];
    };
    for (u32 r = 0; r < nrows; r++) {
      int cl = c.cls = rc[r];
      c.row.push_back(ri[r]);
      c.st.push_back(rp[r + 1] - rp[r]);
      for (u32 g = rp[r]; g < rp[r + 1]; g++) {
        c.st.push_back(S_(gs[g], cl));
        c.st.push_back(g1[g + 1] - g1[g]);
        c.st.push_back(gk[g + 1] - gk[g]);
        for (u32 i = g1[g]; i < g1[g + 1]; i++) c.st.push_back(P_(p1[i]));
        for (u32 i = gk[g]; i < gk[g + 1]; i++) {
          c.st.push_back(P_(pk[i]));
          auto e = cm.insert({kk[i], kt.size()});
          if (e.second) kt.push_back(kk[i]);
          c.st.push_back(e.first->second);
        }
      }
      if (r + 1 == nrows)
        for (u32 s = 0; s < NS * HS; s++)
          if (!did[s] && spos[s] != NO) S_(s, 5);
      if (r + 1 == nrows || rc[r + 1] != cl || c.pos.size() + c.sl.size() > CHK_) {
        for (u32 q : c.pos) lp[q] = NO;
        for (u32 s : c.sl) ls[s] = NO;
        if (c.pos.size() > 16384 || kt.size() > 65535) DIE("chunk");
        if (cl < 5)
          for (auto &q : c.pos) q |= (NS - 1) * F;
        ch.push_back(c);
        c = Chunk();
      }
    }
  }
  K fl(int c, int k, const K *W) const { return k && k < 5 ? W[P.flagp(c, k - 1)] : 1; }
  u32 tagw(const Cellt &e, const K *W) const {
    u32 t = e.tag[0];
    if (e.c >= 0)
      for (int k = 1; k < 5; k++)
        if (fl(e.c, k, W) & 1) t ^= e.tag[k];
    return t ^ (e.ds < 0 ? 0 : dtag(dset[e.ds], e.l0, W));
  }
  AI K in(const Tab &t, u32 g, u32 x, const K *W) {
    Acc a;
    for (u32 i = t.g1[g]; i < t.g1[g + 1]; i++) a.add(W[t.p1[i] ^ x]);
    for (u32 i = t.gk[g]; i < t.gk[g + 1]; i++) a.mac(W[t.pk[i] ^ x], t.kk[i]);
    return a.get();
  }
  u32 badrows(const K *W) const {
    u32 n = 0;
    for (u32 r = 0; r < nrows; r++)
      for (int c = 0; c < (rc[r] < 5 ? NS : 1); c++)
        if (fl(c, rc[r], W)) {
          Acc s;
          for (u32 g = rp[r]; g < rp[r + 1]; g++) s.mac(in(*this, g, c * P.flip(), W), W[spos[gs[g] + c * HS]]);
          n += s.get() != 0;
        }
    return n;
  }
};
