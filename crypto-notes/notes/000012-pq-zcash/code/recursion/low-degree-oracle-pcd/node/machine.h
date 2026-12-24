// machine.h: format, op list, interpreter, layout and tables
#pragma once
#include "base.h"
#include <map>
#ifndef SB
#define SB 1
#endif
#define JN (SB > 1)
enum { NS = 1 << SB }; // slots of a node; JN: V and S items of a cell are joined into one
struct Par {
  int lam = 128, nl = 11, n1 = 112, G = SB > 1 ? 51 : 25, t = 35, tb = SB - 1, d1 = 3, t1 = 26, tb1 = 1, d11 = 2,
      wW = 10, lw = 4, kdmin = SB > 1 ? 14784 : 7168, gc = 12, NC = SB > 1 ? 259 : 129, ad = 7, nrd = 11 - SB, hd = 14;
  int gnu = 15, gr1 = 19, gr2 = 16 + SB, gb = 8, gf = 14, gp = 4, z0 = 16 + SB, z1 = 7 + SB, gt = 3, tt = 27,
      ti = 15 + SB, tz = 22, tt1 = 19, ti1 = 16, tz1 = 19 + SB; // the g and z fields, tz and tz1: zero bits of a round
  u32 del = 0; // deleted families (tests only)
  int D, e0 = SB > 1 ? 134 : 36, Gf, RN, e1 = 10, R2, nh, kq1, cP1, kq2, cP2, cT, kd, k0, k1, NT;
  Shape sh[8]; // 4..7: terminal form
  enum {
    cb = 12 + SB,
    cb1 = 9,
    fb = cb - cb1,
    l1 = 6 - SB,
    lb = 4 + SB,
    lT = 7 + SB,
    R = 6,
    NR = 15 + SB,
    S1 = 8,
    S2 = 6 + SB,
    IT = 32,
    IP = IT + 12 + NR + S1 + S2 + cb,
    IV = IP + 11,
    MB = 164,
    M = 1312,
    gbe = 6,
    NN = 2 * NS + 1,
    DT = 2 * NS * (NR + S1 + S2 + cb + 4)
  };
  void init() {
    D = 1 << nl;
    R2 = G + NS + 1;
    RN = R2 + 2 * (SB > 1);
    Gf = (G + NS) & -NS;
    nh = n1 / 16;
    int w1 = 512 >> l1, w2 = 16 << SB;
    kq1 = ((n1 - 1) * D + (1 << l1) - 1) >> l1;
    cP1 = (kq1 + w1 - 1) & -w1;
    kq2 = ((RN - 1) * D + (1 << lb) + 7) / 8;
    cP2 = (kq2 + w2 - 1) & -w2;
    cT = cP2 + w2;
    kd = (std::max({cP1 + w1, cT + w2, 256 * (Gf + NS), kdmin}) + 63) & ~63;
    k0 = kd + 64;
    k1 = k0 >> fb;
    NT = 1 + NR + S1 + S2 + 7 + cb + lw;
    if (n1 % 16 || nh > 8 || nh < 2 || nh >= wW || RN > 1 << lb || 2 * R2 <= 1 << lb || !(G & 1) || k0 > 1 << cb ||
        lw != 4 || t + 12 + 1 > 61 || t1 > 63 || NT > IP - IT || wW > 10 || gc < 9 || NS * gc >= G || G % NS == 0 ||
        wW > 1 << lw || DT >= 1 << lT)
      DIE("format");
    sh[0] = {wW, 12, k0, t, tb, d1, 0, 0};
    sh[1] = {1 << l1, 1 << l1, k0, t, tb, d1, 0, 0};
    sh[2] = {9, 12, k0, t, tb, d1, 0, 0};
    sh[3] = {1 << fb, 1 << fb, k1, t1, tb1, d11, 0, 0};
    int c = 0;
    for (int i = 0; i < 4; i++) {
      sh[i].code = c;
      c += sh[i].nblk() + sh[i].nlev();
      if (i < 3) sh[i].off = std::max(1, (1 << cb) >> sh[i].ib());
    }
    if (c > 32 || t * sh[0].ib() > 5 * 128 || t1 * sh[3].ib() > 512) DIE("format2");
    for (int i = 0; i < 4; i++) {
      Shape &h = sh[4 + i] = sh[i];
      h.bin = 1;
      h.tb = 0;
      h.t = i < 3 ? tt : tt1;
      h.d1 = (i < 3 ? ti : ti1) - 7;
      h.off = i < 3;
      h.code = i;
      if (h.t * h.ib() > 512 || (h.t + 1) << h.ib() > 1 << 23 || ti < cb || tt + 14 > 61) DIE("format3");
    }
  }
  u32 cell(int a, int b, int j) const { return (j + 16 * (a & 15) + 256 * b) << lw | a >> 4; }
  u32 plane(int c, int u, int j) const {
    return (j + 16 * (u & 15) + 256 * (NS * (u >> 4) + c % NS)) << lw | (c < NS ? 0 : nh);
  }
  bool wide(int b) const { return b >= G || b >> SB == gc - 1; }
  u32 flip() const { return 256 << lw; }
  u32 flagp(int c, int k) const { return 256 * (Gf + c) << lw | k; }
  // power of theta on claim 0.ck; slot c owns groups NS i+c, i<gc
  static int cfi(int c, int k) {
    return k == 3 ? (SB > 1 ? (c > 2 ? 40 : 8 + 8 * c) : 16 << c) : k + (128 >> SB) * c;
  }
  // round 2: row r sits at node(r); with four slots the last group and the mask take two nodes, so a step (a,a,b,b)
  // with a short list has equal pairs
  int node(int r) const { return r + (SB > 1 && r >= G); }
  bool dbl(int r) const { return SB > 1 && (r == G - 1 || r == R2 - 1); }
  int row0(int tr) const { return tr == 0 ? 1 << l1 : tr == 1 ? 0 : (1 << l1) + 16; }
};
static Par P;
static K GI[32];
enum { IN, DEF, CHK, CALL, BITS, OH, QS, PLACE, FREE, ASKP, ASKF, STMT, PATH, INB };
enum {
  F_BOOL = 1,
  F_REC,
  F_OH,
  F_EXP,
  F_GR,
  F_MUX,
  F_TOP,
  F_FIN,
  F_FLAG,
  F_PAD,
  F_COPY,
  F_MASK,
  F_AF,
  F_AT,
  F_LEN,
  F_DEF,
  F_LIFT,
  F_NAME,
  F_VAL,
  F_SEL,
  F_V,
  F_SUM,
  F_SIG,
  F_ROUTE,
  F_READ,
  F_GAP
};
static const char *FN[] = {"",     "bool", "recomp", "onehot", "digits", "grind", "mux",    "top",  "final",
                           "flag", "pad",  "copy",   "mask",   "askF",   "askT",  "length", "def",  "lift",
                           "name", "val",  "select", "V",      "sum",    "sig",   "route",  "read", "gap"};
struct Ent {
  u32 a, b;
  K k;
};
struct Op {
  int t, fam;
  u32 v, e0, e1, x;
  int sec = 0;
};
// one-hot digits and top bit of a position
struct Dset {
  u32 o[6][5], top;
  int nl;
};
// cls -1 plain, -2 coins, -3 dummy, -4 chain, -5 -6 dummy and cells of the list run, else 128c+u; sec 0 global,
// 1+5c+k: slot c, kind k (0 common, 1 child, 2 V, 3 S, 4 reads)
struct Call {
  u32 x[10], y[8];
  int ds, l0;
  u32 tag;
  int J, cls, cell, sec;
};
typedef vector<std::pair<u32, K>> Fm;
const u32 NO = ~0u;
static Fm fv(u32 v, K k = 1) { return {{v, k}}; }
static Fm fc(K k) { return k ? Fm{{0, k}} : Fm{}; }
static Fm operator+(Fm a, const Fm &b) {
  a.insert(a.end(), b.begin(), b.end());
  return a;
}
// braces fix the order in which two emitting arguments run
struct U2 {
  u32 a, b;
};
struct Qf {
  vector<Ent> e;
  Qf &m2(U2 x, K k = 1) { return m(x.a, x.b, k); }
  Qf &m(u32 a, u32 b, K k = 1) {
    if (k) e.push_back({a, b, k});
    return *this;
  }
  Qf &l(u32 a, K k = 1) { return m(a, 0, k); }
  Qf &m(const Fm &a, const Fm &b) {
    for (auto &x : a)
      for (auto &y : b) m(x.first, y.first, mul(x.second, y.second));
    return *this;
  }
  Qf &l(const Fm &a) {
    for (auto &x : a) l(x.first, x.second);
    return *this;
  }
};
struct Io {
  const K *s[NS + 1] = {};
  size_t n[NS + 1] = {}, i[NS + 1] = {};
  std::function<K()> rnd;
  std::function<void(const K *, const K *, K *)> psi;
  std::function<void(const K *, K *)> F;
  std::function<bool(const K *, u32, int, K *)> H;
  std::function<void(const K *, K *)> stmt;
  u32 fail = 0, swap = 0, kept = 0;
  bool ask = 1;
  std::function<void(int, K *)> hook; // tests: called after op number
  K get(int k) {
    if (i[k] >= n[k]) {
      fail |= 1u << F_LEN;
      return 0;
    }
    return s[k][i[k]++];
  }
};
static void planes2z(const K *pl, K *Z) {
  for (int j = 0; j < 10; j++) {
    K t[128] = {};
    for (int u = 0; u < 128; u++) {
      K w = w2b(pl[10 * u + j]);
      for (u64 x = w; x; x &= x - 1) t[__builtin_ctzll(x)] |= (K)1 << u;
      for (u64 x = w >> 64; x; x &= x - 1) t[64 + __builtin_ctzll(x)] |= (K)1 << u;
    }
    for (int e = 0; e < 128; e++) Z[128 * j + e] = b2w(t[e]);
  }
}
static void z2planes(const K *Z, K *pl) {
  for (int j = 0; j < 10; j++) {
    K t[128] = {};
    for (int e = 0; e < 128; e++) {
      K w = w2b(Z[128 * j + e]);
      for (u64 x = w; x; x &= x - 1) t[__builtin_ctzll(x)] |= (K)1 << e;
      for (u64 x = w >> 64; x; x &= x - 1) t[64 + __builtin_ctzll(x)] |= (K)1 << e;
    }
    for (int u = 0; u < 128; u++) pl[10 * u + j] = b2w(t[u]);
  }
}
static u32 dtag(const Dset &d, int l0, const K *v) {
  u32 t = d.top == NO ? 0 : ((u32)v[d.top] & 1) << 18;
  for (int l = l0; l < d.nl; l++)
    for (int i = 1; i < 5; i++) t ^= ((u32)v[d.o[l][i]] & 1) * i << 3 * l;
  return t;
}
struct Prog {
  u32 nv = 11, unit[1 + 5 * NS] = {}, v0[NS + 1] = {}, mk[NS][4], pp[NS];
  size_t c0[NS + 1] = {}, o0[NS + 1] = {};
  u32 cv[NS] = {};
  int sec = 0;
  vector<u8> own = vector<u8>(11, 0), res = vector<u8>(11, 0);
  vector<Op> ops;
  vector<Ent> en;
  vector<Call> calls;
  vector<u32> aux;
  vector<u8> placed = vector<u8>(11, 1); // vars 0..10: 1, ivk, statement; unit[s] stands for 1 in section s
  void op(Op o) {
    o.sec = sec;
    ops.push_back(o);
  }
  bool on(int s, const K *v) const { return v[unit[s]] != 0; }
  u32 Y[NS][8], Zt[NS + 1][32], T[2 * NS + 1][64], val[2 * NS], ub;
  vector<u32> pl[NS];
  vector<Dset> dset;
  u32 var(int n = 1) {
    u32 v = nv;
    nv += n;
    placed.resize(nv, 0);
    res.resize(nv, 0);
    own.resize(nv, sec);
    return v;
  }
  u32 in(int s) {
    u32 v = var();
    op({IN, 0, v, 0, 0, (u32)s});
    return v;
  }
  u32 fre(int rnd) {
    u32 v = var();
    op({FREE, 0, v, 0, 0, (u32)rnd});
    return v;
  }
  void put(int t, int fam, u32 v, const Qf &q) {
    u32 e = en.size();
    for (Ent t : q.e) {
      if (!t.a) std::swap(t.a, t.b);
      if (!t.a) t.a = unit[sec];
      if (!t.b) t.b = unit[sec];
      en.push_back(t);
    }
    op({t, fam, v, e, (u32)en.size(), 0});
  }
  u32 def(const Qf &q, int fam = F_DEF) {
    u32 v = var();
    put(DEF, fam, v, q);
    return v;
  }
  void defx(u32 v, const Qf &q) { put(DEF, F_DEF, v, q); }
  // reserved words: no other kind uses their places
  u32 cvar(int n = 1) {
    u32 v = var(n);
    for (int i = 0; i < n; i++) res[v + i] = placed[v + i] = 1;
    return v;
  }
  // row that stays on whatever the kind
  void chkc(const Qf &q, int fam) {
    int s = sec;
    sec -= (sec - 1) % 5;
    put(CHK, fam, 0, q);
    sec = s;
  }
  void chk(const Qf &q, int fam) { put(CHK, fam, 0, q); }
  u32 mu(u32 a, u32 b) { return !a ? b : !b ? a : def(Qf().m(a, b)); }
  u32 mu(u32 a, const Fm &b) { return def(Qf().m(fv(a), b)); }
  u32 mu2(U2 x) { return mu(x.a, x.b); }
  u32 lst(const vector<u32> &v) {
    u32 a = aux.size();
    aux.insert(aux.end(), v.begin(), v.end());
    return a;
  }
  u32 call(const u32 *x, u32 tag, int J, int cls, int ds = -1, int l0 = 0) {
    Call c;
    for (int j = 0; j < 10; j++) {
      u32 v = x[j];
      if (v == NO)
        v = def(Qf(), F_PAD);
      else if (placed[v] || own[v] != sec)
        v = def(Qf().l(v), F_COPY);
      placed[v] = 1;
      c.x[j] = v;
    }
    u32 y = var(J);
    if (sec)
      for (int j = 0; j < J; j++) placed[y + j] = 1;
    c.sec = sec;
    for (int j = 0; j < 8; j++) c.y[j] = j < J ? y + j : NO;
    c.ds = ds;
    c.l0 = l0;
    c.tag = tag;
    c.J = J;
    c.cls = cls;
    c.cell = -1;
    calls.push_back(c);
    op({CALL, 0, y, 0, 0, (u32)calls.size() - 1});
    return y;
  }
  u32 tagof(const Call &c, const K *v) const { return c.tag ^ (c.ds < 0 ? 0 : dtag(dset[c.ds], c.l0, v)); }
  void getz(int c, const K *v, K *Z) const {
    K p[1280];
    for (int i = 0; i < 1280; i++) p[i] = v[pl[c][i]];
    planes2z(p, Z);
    for (int i = 0; i < 32; i++) Z[1280 + i] = v[Zt[c][i]];
  }
  K ev(const Op &o, const K *v) const {
    Acc s;
    u32 u = v[unit[o.sec]] == 1 ? unit[o.sec] : 0;
    for (u32 e = o.e0; e < o.e1; e++) {
      const Ent &t = en[e];
      if (t.k == 1) {
        if (t.b == u)
          s.add(v[t.a]);
        else
          s.mac(v[t.a], v[t.b]);
      } else
        s.mac(t.b != u ? mul(v[t.a], v[t.b]) : v[t.a], t.k);
    }
    return s.get();
  }
  // the slots run side by side; a slot whose words were kept at admission (io.kept) only redoes the wide calls and the
  // exports
  u32 run(Io &io, K *v) const {
    v[0] = 1;
    part(io, v, 0, o0[NS], 1);
    if (o0[NS]) {
      vector<Io> c(NS, io);
      pool.run(NS, [&](int k, int) { part(c[k], v, o0[k], o0[k + 1], 2); });
      for (int k = 0; k < NS; k++) io.i[k] = io.kept >> k & 1 ? io.n[k] : c[k].i[k], io.fail |= c[k].fail;
    }
    part(io, v, o0[NS], ops.size(), 3);
    for (int k = 0; k <= NS; k++)
      if (io.i[k] != io.n[k]) io.fail |= 1u << F_LEN;
    return io.fail;
  }
  void part(Io &io, K *v, size_t a, size_t b, int w) const {
    for (size_t no = a; no < b; no++) {
      const Op &o = ops[no];
      if (!(w >> (o.sec > 0) & 1)) continue;
      if (io.kept && o.sec && io.kept >> (o.sec - 1) / 5 & 1 &&
          !(o.t == CALL ? calls[o.x].J > 2 : o.t == DEF && o.v < cv[(o.sec - 1) / 5]))
        continue;
      if (on(o.sec, v)) switch (o.t) {
        case IN:
          v[o.v] = io.get(o.x);
          break;
        case FREE:
          v[o.v] = o.x && io.rnd ? io.rnd() : 0;
          break;
        case DEF:
          v[o.v] = ev(o, v);
          break;
        case CHK:
          if (!(P.del >> o.fam & 1) && ev(o, v)) io.fail |= 1u << o.fam;
          break;
        case CALL: {
          const Call &c = calls[o.x];
          K x[10], y[8];
          for (int j = 0; j < 10; j++) x[j] = v[c.x[j]];
          if (io.H) {
            if (!io.H(x, tagof(c, v), c.J, y)) io.fail |= 1u << 31;
          } else
            hash1(x, tagof(c, v), c.J, y);
          for (int j = 0; j < c.J; j++) v[c.y[j]] = y[j];
        } break;
        case BITS: {
          K w = w2b(v[o.x]);
          for (int i = 0; i < 128; i++) v[o.v + i] = w >> i & 1;
        } break;
        case OH: {
          int n = 0;
          for (u32 i = 0; i < o.e0; i++) n |= ((int)v[aux[o.x + i]] & 1) << i;
          if (n >= P5[o.e1]) n = 0;
          if (o.fam && io.swap && o.sec == 2 && n < 124) n ^= 1;
          for (u32 l = 0; l < o.e1; l++, n /= 5)
            for (int d = 1; d < 5; d++) v[o.v + 4 * l + d - 1] = n % 5 == d;
        } break;
        case QS:
          v[o.v] = mul(GRC[o.e0], asroot(mul(v[o.x], GI[o.e0])));
          break;
        case PLACE: {
          const u32 *a = &aux[o.x];
          int d = 0;
          for (int i = 1; i < 5; i++)
            if (v[a[2 + i]]) d = i;
          for (int i = 0; i < 5; i++)
            for (int h = 0; h < 2; h++) v[o.v + 2 * i + h] = i == d ? v[a[h]] : io.get(o.e0);
        } break;
        case ASKP: {
          K p[64], q[64], r[2];
          bool a = io.ask && !(P.del >> F_AT & 1);
          for (int i = 0; i < P.NT; i++) p[i] = v[T[o.x][i]], q[i] = v[T[o.x - 1][i]];
          io.psi(p, a ? q : 0, r);
          v[o.v] = r[0];
          if (a && r[1] != v[val[o.x - 1]]) io.fail |= 1u << F_AT;
        } break; // both table questions
        case ASKF:
          if (io.ask && !(P.del >> F_AF & 1)) {
            K Z[1312], y[8];
            getz(o.x, v, Z);
            io.F(Z, y);
            for (int j = 0; j < 8; j++)
              if (v[Y[o.x][j]] != y[j]) io.fail |= 1u << F_AF;
          }
          break;
        case PATH: {
          const Shape &h = P.sh[o.e0];
          const u32 *a = &aux[o.x];
          int ib = h.ib();
          u32 i = (o.e1 + h.off) << ib;
          for (int b = 0; b < ib; b++) i |= ((u32)v[a[b]] & 1) << b;
          K x[10], *d = v + o.v;
          for (int k = 0; k < h.nblk(); k++) {
            for (int j = 0; j < 10; j++) {
              int r = h.rowof(k, j);
              x[j] = r >= 0 ? v[a[ib + r]] : r == -1 ? 0 : d[j - 8];
            }
            hash1(x, h.btc(k, i), 2, d);
          }
          memset(x, 0, 160);
          for (int l = 0; l < ib; l++) {
            int e = 2 * (i >> l & 1);
            x[e] = d[0];
            x[e + 1] = d[1];
            x[2 - e] = io.get(0);
            x[3 - e] = io.get(0);
            hash1(x, h.btn(l + 1, i), 2, d);
          }
        } break;
        case INB: {
          K w = w2b(io.get(o.x));
          for (u32 i = 0; i < o.e0; i++) v[o.v + i] = w >> i & 1;
        } break;
        case STMT:
          io.stmt(v + o.x, v + 7);
          break;
        }
      if (io.hook) io.hook(no, v);
    }
  }
};
// ---------- tables
#include "tables.h"
