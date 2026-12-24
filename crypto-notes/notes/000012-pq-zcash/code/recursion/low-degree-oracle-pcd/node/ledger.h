// ledger.h: a small ledger, wallet, hash signer over App calls, and the witnesses of the kinds
#pragma once
#include "prover.h"
#include <array>
// test data only: keys, notes and the ledger come from this generator with a fixed seed
static u64 rs = 88172645463325252ULL;
static u64 r64() {
  rs ^= rs << 13;
  rs ^= rs >> 7;
  rs ^= rs << 17;
  return rs;
}
static K rk() { return r64() | (K)r64() << 64; }
typedef std::array<K, 2> Dg;
static const Dg Z2 = {0, 0};
static Dg rd2() {
  K a = rk();
  return {a, rk()};
}
static K nw(K x) { return b2w(x); }
static Dg N2(K a, K b = 0) { return {nw(a), nw(b)}; }
static Dg hw(u32 t, VK x) {
  x.resize(10, 0);
  Dg y;
  hash1(x.data(), t, 2, y.data());
  return y;
}
static Dg hh(u32 t, const vector<Dg> &a) {
  VK x;
  for (auto &d : a) x.push_back(d[0]), x.push_back(d[1]);
  return hw(t, x);
}
static void put(VK &w, std::initializer_list<Dg> l) {
  for (auto &d : l) w.push_back(d[0]), w.push_back(d[1]);
}
static bool less(const Dg &a, const Dg &b) {
  K x = w2b(a[1]), y = w2b(b[1]);
  return x != y ? x < y : w2b(a[0]) < w2b(b[0]);
}
struct Ledger {
  typedef std::map<std::pair<int, u64>, Dg> Tr_;
  Tr_ t;
  vector<Tr_> snap;
  vector<vector<vector<Dg>>> fl;
  vector<vector<Dg>> z;
  vector<Dg> c, an, rt, sp;
  int x; // files 0..x-1 closed; anchors of epoch x
  static Dg nd(const Tr_ &t, int l, u64 i) {
    auto e = t.find({l, i});
    return e == t.end() ? Z2 : e->second;
  }
  void add(u64 i, Dg d) {
    t[{0, i}] = d;
    for (int l = 0; l < PD; l++, i >>= 1) t[{l + 1, i >> 1}] = hh(H_node, {nd(t, l, i & ~1ULL), nd(t, l, i | 1)});
  }
  void file(vector<Dg> w) {
    std::sort(w.begin(), w.end(), less);
    int s = w.size() / 3, f = c.size();
    w.insert(w.begin(), Z2);
    w.resize(3 * s + 4, N2(~(K)0, ~(K)0));
    vector<vector<Dg>> L(1);
    for (int a = 0; a <= s; a++) L[0].push_back(hh(H_leaf, {w[3 * a], w[3 * a + 1], w[3 * a + 2], w[3 * a + 3]}));
    do {
      auto &l = L.back();
      l.resize((l.size() + 3) & ~3, Z2);
      vector<Dg> u;
      for (size_t a = 0; a < l.size(); a += 4) u.push_back(hh(H_quad, {l[a], l[a + 1], l[a + 2], l[a + 3]}));
      L.push_back(u);
    } while (L.back().size() > 1);
    c.push_back(hh(H_rec, {f ? c[f - 1] : Z2, L.back()[0], N2(f), N2(f), Z2}));
    fl.push_back(L);
    z.push_back(w);
  }
  const K *anc(int h) { return (h < 0 ? Z2 : an[h]).data(); }
  Dg hist() { return c.size() ? c.back() : Z2; }
  Dg span(int j, int i, VK *path) {
    vector<Dg> l(an.begin(), an.begin() + j);
    Dg e = Z2;
    for (int h = 0; h < P.ad; h++) {
      l.resize(std::max((size_t)i / 5 * 5 + 5, (l.size() + 4) / 5 * 5), e);
      if (path) {
        for (int d = 1; d < 5; d++) path->push_back(i % 5 == d);
        for (int d = 0; d < 5; d++)
          if (d != i % 5) put(*path, {l[i - i % 5 + d]});
        i /= 5;
      }
      vector<Dg> u(l.size() / 5);
      for (size_t k = 0; k < u.size(); k++) hash1(l[5 * k].data(), TA_ANN + h, 2, u[k].data());
      e = hh(TA_ANN + h, {e, e, e, e, e});
      l = u;
    }
    return l[0];
  }
  void blocks(int n) {
    x = c.size();
    for (int j = 0; j < n; j++) {
      add(((u64)x << 12 | (j + 1)) << 25, rd2());
      snap.push_back(t);
      rt.push_back(nd(t, PD, 0));
      sp.push_back(span(j, 0, 0));
      an.push_back(hh(H_anchor, {N2(x), rt[j], hist(), sp[j]}));
    }
  }
};
static Ledger LG;
struct Obj {
  VK pf, list;
  int h = -1;
};
struct Slot {
  int k = 0, h = -1;
  const Obj *o = 0;
  VK w;
  Dg mk[2] = {}, us[3] = {}, jn = {};
  Slot() {}
  Slot(const Obj &a) : k(1), h(a.h), o(&a) {}
};
// ---- signer; SID is a fixed domain constant
static const Dg SID = {(K)0x38 << 64 | 0x32316769732d7170, 0};
struct Signer {
  Dg sd, Pp, ak;
  K A(u64 at, int t, int l, int r) { return nw(at) ^ adw(t, l, r); }
  K th(u32 t, K a, K x, K y = 0) { return hw(t, {Pp[0], Pp[1], a, x, y})[0]; }
  K sk(K a, int c) { return hw(S_SK, {sd[0], sd[1], a, (K)c})[0]; }
  K tch(u32 t, K a, const VK &e) {
    Dg y;
    for (size_t i = 0, n; i < e.size(); i += n) {
      VK x;
      size_t r = e.size() - i;
      if (!i || r <= 5) x = {Pp[0], Pp[1], a};
      n = !i ? 7 : r <= 5 ? r : std::min(r - 1, (size_t)8);
      x.insert(x.end(), e.begin() + i, e.begin() + i + n);
      if (i) x.resize(8, 0), put(x, {y});
      y = hw(t++, x);
    }
    return y[0];
  }
  K ots(int l, u64 at, K (*x)[4]) {
    VK e(64);
    for (int c = 0; c < 64; c++) {
      x[c][3] = sk(A(at, 9, l, 0), c);
      for (int p = 2; p >= 0; p--) x[c][p] = th(S_F, A(at, 1, l, p), x[c][p + 1], BAS[c]);
      e[c] = x[c][0];
    }
    return tch(S_T, A(at, 2, l, 0), e);
  }
  Dg tree(int l, u64 at, VK *w) {
    int h = SH[l];
    u64 b = at >> h << h;
    VK v(1 << h);
    pool.run(1 << h, [&](int i, int) {
      K x[64][4];
      v[i] = ots(l, b + i, x);
    });
    Dg y;
    for (int j = 1; j <= h; j++) {
      int i = (at - b) >> j;
      if (w) w->push_back(v[2 * i]), w->push_back(v[2 * i + 1]);
      for (int k = 0; k < 1 << (h - j); k++)
        y = hw(S_N, {Pp[0], Pp[1], A((b >> j) + k, 3, l, j), v[2 * k], v[2 * k + 1]}), v[k] = y[0];
    }
    return y;
  }
  void gen() {
    sd = hh(S_SK, {rd2(), N2(3), SID});
    Pp = hh(S_SK, {sd, N2(1)});
    ak = tree(0, 0, 0);
  }
  void sign(Dg m, VK &w) {
    Dg R = hh(S_SK, {sd, N2(2), m}), D = hh(S_D, {Pp, R, ak, m});
    put(w, {Pp, R});
    K db[2] = {w2b(D[0]), w2b(D[1])};
    u64 ix = db[0];
    VK rt;
    for (int i = 0; i < SK_; i++) {
      int g = ((u8 *)db)[8 + i];
      K v[256];
      for (int j = 0; j < 256; j++) {
        K s = sk(A(ix, 10, 0, 512 * i), j);
        if (j == g) w.push_back(s);
        v[j] = th(S_FL, A(ix, 5, 0, 512 * i + j), s);
      }
      for (int h = 1; h <= 8; h++) {
        w.push_back(v[g >> h << 1]);
        w.push_back(v[g >> h << 1 | 1]);
        for (int k = 0; k < 256 >> h; k++) v[k] = th(S_FN, A(ix, 6, h, 512 * i + k), v[2 * k], v[2 * k + 1]);
      }
      rt.push_back(v[0]);
    }
    K M = tch(S_K, A(ix, 7, 0, 0), rt);
    for (int l = 11, sh = 0; l >= 0; sh += SH[l--]) {
      u64 at = ix >> sh;
      int a[64];
      for (u64 c = 0;; c++) {
        K y = w2b(th(S_C, A(at, 4, l, 0), M, nw(c)));
        int s = 0, ok = 1;
        for (int i = 0; i < 64 && ok; i++) {
          s += a[i] = (y >> i & 1) + 2 * (y >> (64 + i) & 1);
          if (a[i]) ok = s <= SD && i >= sbase(s - 1) && i - sbase(s - 1) < 15;
        }
        if (ok && s == SD) {
          w.push_back(nw(c));
          break;
        }
      }
      K x[64][4];
      ots(l, at, x);
      for (auto &e : x) w.push_back(e[0]);
      int j = 0;
      for (int c = 0; c < 64; c++)
        for (int p = a[c] - 1; p >= 0; p--, j++) {
          int n = c - sbase(j);
          w.insert(w.end(), {x[c][p + 1], BAS[c], nw(p || n % 5 == 0 ? 0 : 1 << (n % 5 - 1)), nw(p ? 2 << p : n / 5)});
        }
      M = tree(l, at, &w)[0];
    }
  }
};
// Acct: a t-of-n account. A member's leaf hashes its signing key with a second digest tk, which is random here and is
// used only to open the leaf
struct Acct {
  int t;
  vector<Signer> k;
  vector<Dg> tk;
  vector<vector<Dg>> L;
  Dg hv, avk;
  void gen(int t_, int n) {
    t = t_;
    k.resize(n);
    L = {vector<Dg>(16, Z2)};
    for (int i = 0; i < n; i++) k[i].gen(), tk.push_back(rd2()), L[0][i] = hh(H_keyleaf, {k[i].ak, tk[i]});
    while (L.back().size() > 1) {
      vector<Dg> u;
      for (size_t i = 0; i < L.back().size(); i += 2) u.push_back(hh(H_member, {L.back()[i], L.back()[i + 1]}));
      L.push_back(u);
    }
    hv = rd2();
    avk = hh(H_policy, {N2(t | (K)1 << 64, 4), L[4][0], hv});
  }
};
struct Note {
  Dg be, ak, nk, psi, rcm, cm, ka;
  u64 v, i;
  Dg hp = Z2;
  int lo = -1, top = -1;
  void mint(const Dg &avk, u64 v_, u64 ix) {
    be = rd2();
    ak = hh(H_ak, {avk, be});
    nk = rd2();
    psi = rd2();
    rcm = rd2();
    v = v_;
    i = ix;
    cm = hh(H_cm, {hh(H_own, {rcm, hh(H_pk, {ak, hh(H_nk, {nk})})}), psi, N2(v)});
    ka = hh(H_ka, {hh(H_mk, {nk, ak, rcm, psi})});
    LG.add(i, cm);
  }
  Dg nf(int e) const { return hh(H_fin, {ka, N2(e)}); }
  Dg hs() const { return top < 0 ? LG.hist() : LG.c[top - 1]; }
  Dg item() const { return hh(H_hs, {hs(), ka, hp, N2(lo)}); }
};
// up to nrd reads, from the file below n.lo (or the last file) down to the birth epoch, or to the top of an older run
static Slot reads(Note &n, const Note *old = 0) {
  Slot s;
  s.k = 4;
  VK &w = s.w;
  bool co = n.lo >= 0;
  put(w, {n.hs(), n.ka, n.hp});
  w.push_back(nw(co ? n.lo : 0));
  w.push_back(co);
  if (co) s.us[0] = n.item();
  int f = co ? n.lo : n.top < 0 ? LG.x : n.top, b = old ? old->top : n.i >> PB;
  for (int i = 0; i < P.nrd; i++) {
    bool lv = f > b;
    if (i) w.push_back(lv);
    if (!lv) {
      w.insert(w.end(), 14 + 9 * P.hd, 0);
      continue;
    }
    f--;
    n.lo = f;
    n.hp = f ? LG.c[f - 1] : Z2;
    auto &z = LG.z[f];
    int g = std::upper_bound(z.begin(), z.end(), n.nf(f), less) - z.begin() - 1, a = g / 3;
    put(w, {n.hp});
    w.push_back(nw(f));
    w.push_back(nw(f));
    w.push_back(0);
    put(w, {z[3 * a], z[3 * a + 1], z[3 * a + 2], z[3 * a + 3]});
    w.push_back(nw(g % 3));
    for (int h = 0; h < P.hd; h++, a /= 4)
      if (h + 1 < (int)LG.fl[f].size()) {
        const Dg *q = &LG.fl[f][h][a & ~3];
        put(w, {q[0], q[1], q[2], q[3]});
        w.push_back(nw(1 << a % 4));
      } else
        w.insert(w.end(), 9, 0);
  }
  if (old) n.hp = old->hp, n.lo = old->lo, s.us[1] = old->item();
  w.push_back(old != 0);
  put(w, {n.hp});
  w.push_back(nw(n.lo));
  s.mk[0] = n.item();
  return s;
}
// what the chain shows: admission and validators derive the items from it, exactly
struct Body {
  int n, e;
  u64 vbal, fee;
  u32 branch = 1, expiry = 0;
  Dg id, lane, cmc;
  vector<Dg> A, tg, memo;
  static Dg tr(u32 t, const Dg *l, int n, int d) {
    return n <= 0 ? Z2
           : !d   ? l[0]
                  : hh(t, {tr(t, l, std::min(n, 1 << (d - 1)), d - 1),
                           tr(t, l + (1 << (d - 1)), n - (1 << (d - 1)), d - 1)});
  }
  static Dg tree(u32 t, const vector<Dg> &l) {
    int d = 0;
    while (1u << d < l.size()) d++;
    return tr(t, l.data(), l.size(), d);
  }
  Dg txid() const {
    vector<Dg> m;
    auto w = [&](size_t i) { return i < memo.size() ? memo[i] : Z2; };
    for (size_t i = 0; i < memo.size(); i += 8)
      m.push_back(hh(H_chunk, {hh(H_ch0, {w(i), w(i + 1), w(i + 2), w(i + 3), w(i + 4)}), w(i + 5), w(i + 6), w(i + 7),
                               N2(std::min(memo.size() - i, (size_t)8))}));
    return hh(H_txid, {hh(H_tx0, {N2(n | (K)vbal << 64, branch | (K)expiry << 64), N2(A.size() | (K)memo.size() << 64),
                                  id, lane}),
                       tree(H_memo, m), tree(H_cells, A)});
  }
  int flags(int j) const {
    int f = !j | (j + 1 == (int)A.size()) << 1 | (id != Z2) << 2;
    for (int i = 0; i < 3; i++) f |= (3 * j + i < n) << (3 + i);
    return f;
  }
  const Dg &prev(int j) const { return A[(j + A.size() - 1) % A.size()]; }
  Dg itemV(int j) const {
    int f = flags(j);
    auto g = [&](int i) { return 6 * j + i < 2 * n ? tg[6 * j + i] : Z2; };
    return hh(H_V + 2, {g(3), g(4), g(5), Z2,
                        hh(H_V + 1, {N2(e), g(0), g(1), g(2),
                                     hh(H_V, {N2(f, (f & 1 ? vbal : 0) | (K)(f & 2 ? fee : 0) << 64), prev(j), A[j],
                                              f & 4 ? hh(H_lane, {id}) : Z2, f & 2 ? cmc : Z2})})});
  }
  Dg itemS(int j) const { return hh(H_S, {A[j], txid(), N2(j), prev(j)}); }
  Dg itemVS(int j) const { return hh(H_VS, {itemV(j), itemS(j)}); }
  bool shape() const { return n > 0 && (int)A.size() == (n + 2) / 3 && (int)tg.size() == 2 * n; }
};
// the notes are spent, the outputs paid (before the spends if outfirst), the change rides in the fee note; without
// notes a lane input funds it
struct Tx {
  Body b;
  vector<Slot> Vs;
  Slot V;
  vector<Dg> ga, be, rest;
  Tx(const vector<Note> &in, const Dg &avk, u64 pay, u64 fee, int h, u64 extra = 0)
      : Tx(in, avk, vector<u64>{pay}, fee, h, extra, 0) {}
  Tx(const vector<Note> &in, const Dg &avk, const vector<u64> &pay, u64 fee, int h, u64 extra, bool outfirst,
     bool unfunded = 0) { // tests only: extra adds to the change, and unfunded declares it as value coming in
    int ns = in.size(), no = pay.size(), n = b.n = ns + no, c = (n + 2) / 3, e = b.e = LG.x;
    u64 tot = 0, out = 0, em = ~0ULL, cap = 2 * fee;
    for (auto &a : in) tot += a.v;
    for (u64 v : pay) out += v;
    u64 wv = (ns ? tot - out : cap) + extra;
    b.vbal = !ns ? -(out + cap) : unfunded ? -extra : 0;
    b.fee = fee;
    b.id = ns ? Z2 : rd2();
    b.lane = ns ? Z2 : rd2();
    b.memo = {rd2(), rd2()};
    Dg u = ns ? Z2 : hh(H_lane, {b.id}), g = ns ? in[0].cm : u, tau = rd2(), rho = hh(H_rho, {tau, g}), kc = rd2();
    vector<VK> pw(c);
    vector<Dg> B(c), rk_(c);
    vector<u64> sg(c + 1);
    vector<int> ow(c), ka(c);
    sg[0] = r64();
    Vs.resize(c);
    int gj = ns && outfirst ? no / 3 : 0;
    for (int j = 0; j < c; j++) {
      Dg ak[3], al[3] = {};
      K L = (j ? 0 : b.vbal) + (K)(j + 1 == c ? wv : 0), R = sg[j];
      VK &w = pw[j];
      for (int i = 0; i < 3; i++) {
        int p = 3 * j + i, q = outfirst ? p - no : p, o = outfirst ? p : p - ns;
        Dg th = rd2();
        if (q >= 0 && q < ns) {
          const Note &a = in[q];
          be.push_back(a.be);
          ak[i] = a.ak;
          bool us = a.lo >= 0;
          w.insert(w.end(), {nw(1 | !q << 1 | us << 2), nw(a.v), nw(us ? a.lo : 0), nw(a.i)});
          put(w, {a.ak, th, a.nk, a.psi, a.rcm, a.hp});
          for (int l = 0; l < PD; l++)
            put(w, {LG.nd(LG.snap[h], l, a.i >> l & ~1ULL), LG.nd(LG.snap[h], l, a.i >> l | 1)});
          b.tg.push_back(a.nf(e));
          b.tg.push_back(a.nf(e + 1));
          al[i] = hh(H_as, {th, a.cm});
          if (us) Vs[j].us[i] = a.item();
          R += a.v;
        } else {
          u64 v = p < n ? pay[o] : 0;
          be.push_back(rd2());
          ak[i] = hh(H_ak, {avk, be.back()});
          Dg s = rd2(), k = rd2(), pad = hh(H_pad, {rho, s}), d = hh(H_cm, {k, pad, N2(v)});
          if (p < n) b.tg.push_back(d), b.tg.push_back(pad), al[i] = hh(H_ao, {th, d});
          L += v;
          w.insert(w.end(), {0, nw(v), 0, 0});
          put(w, {ak[i], th, s, k, Z2, Z2});
          for (int l = 0; l < PD; l++) put(w, {d, Z2}), d = hh(H_node, {d});
        }
      }
      sg[j + 1] = j + 1 == c ? sg[0] : (u64)(R - L);
      ka[j] = (L + sg[j + 1] + ((K)1 << 64) - R) >> 64;
      ow[j] = j < gj;
      ga.push_back(rd2());
      B[j] = hh(H_acts, {al[0], al[1], al[2], j + 1 == c ? hh(H_fee, {kc, N2(wv | (K)cap << 64)}) : Z2});
      rk_[j] = hh(H_rk, {ga[j], ak[0], ak[1], ak[2]});
      rest.push_back(hh(H_link, {B[j], rho, N2(sg[j + 1] | (K)ow[j] << 64, em)}));
      b.A.push_back(hh(H_cell, {rk_[j], rest[j]}));
    }
    b.cmc = hh(H_cm, {kc, b.A[c - 1], N2(wv - fee)});
    for (int j = 0; j < c; j++) {
      int p = (j + c - 1) % c;
      Slot &s = Vs[j];
      s.k = 2;
      s.h = h;
      VK &w = s.w;
      w = {nw(e)};
      put(w, {LG.rt[h], LG.hist(), LG.sp[h]});
      w.insert(w.end(), {nw(b.flags(j)), nw(j ? 0 : b.vbal), nw(j + 1 == c ? fee : 0)});
      put(w, {u, rk_[p], B[p], rho, N2(sg[j] | (K)ow[p] << 64, em), ga[j], rho, tau, g, kc});
      w.insert(w.end(), {nw(em), nw(!j | (!ns && !j) << 1), nw(wv), nw(cap), nw(sg[j + 1]), nw(ka[j])});
      w.insert(w.end(), pw[j].begin(), pw[j].end());
      w.insert(w.end(), 3 * JN, 0);
      s.mk[0] = b.itemV(j);
    }
    V = Vs[0];
  }
  // the slot that comes last joins the two items
  Slot J(Slot s, int j = 0) {
    if (JN) {
      s.jn = s.k == 2 ? b.itemS(j) : b.itemV(j);
      s.w.resize(s.w.size() - 3);
      s.w.push_back(1);
      put(s.w, {s.jn});
      s.mk[0] = b.itemVS(j);
    }
    return s;
  }
  Slot S(Acct &a, int i, int pi, int k, int j = 0) {
    Slot s;
    s.k = 3;
    VK &w = s.w;
    int c = b.A.size();
    Dg id = b.txid(), m = hh(H_msg, {id, N2((K)c << 64)});
    bool fin = k + 1 == a.t;
    w = {nw(a.t), 0, nw(c), nw(j), nw((k > 0) | fin << 1), nw(k ? pi : 0), nw(i)};
    put(w, {a.L[4][0], a.hv, ga[j], be[3 * j], be[3 * j + 1], be[3 * j + 2], rest[j], id, b.prev(j)});
    w.push_back((K)1 << k);
    put(w, {a.k[i].ak, a.tk[i]});
    for (int l = 0; l < 4; l++) put(w, {a.L[l][i >> l & ~1], a.L[l][i >> l | 1]});
    a.k[i].sign(m, w);
    w.insert(w.end(), 3 * JN, 0);
    if (k) s.us[0] = hh(H_R, {a.avk, m, N2(pi), {(K)1 << k, 0}});
    s.mk[0] = fin ? b.itemS(j) : hh(H_R, {a.avk, m, N2(i), {(K)2 << k, 0}});
    return s;
  }
};
