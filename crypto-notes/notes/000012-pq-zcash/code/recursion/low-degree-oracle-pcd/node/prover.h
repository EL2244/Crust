// prover.h: prover and native verifier
#pragma once
#include "wiring.h"
#include "gate/gate.h"
#include <sys/random.h>
#include <unordered_map>
static gate_ctx *GC;
typedef vector<K> VK;
static void psiq(const K *a, const K *b, K *o) {
#ifdef FASTK
  if (b) return psi2(a, b, o);
#endif
  o[0] = psi1(a);
  if (b) o[1] = psi1(b);
}
static void p2x(int R, K *Z, K *a, K *b, K *pa, K *pb) {
  gate_p2x(GC, R, (gk *)Z, (gk *)a, (gk *)b, (gk *)pa, (gk *)pb);
}
static void feval(const K *Z, K *y) {
  static std::mutex m;
  std::lock_guard<std::mutex> l(m);
  gate_eval(GC, (const gk *)Z, (gk *)y);
}
static void setup(int thr, int path) {
  static int once;
  if (!once++) {
    thr = std::min(thr, 64); // the trees keep 64 buffers, one for each thread
    pool.init(thr);
    gk e[7];
    gate_par g = {P.nl, P.MB, (int)DOM, 4, P.n1, thr, path};
    GC = gate_new(&g);
    gate_epsc(e);
    NL = P.nl;
    kinit((K *)e);
  }
  compile();
}
static u32 verify(const VK &pf, K *x = 0, int term = 0) {
  static thread_local VK v;
  const Prog &PT = term ? PX : ::PT;
  v.resize(PT.nv);
  Io io;
  io.s[0] = pf.data();
  io.n[0] = pf.size();
  io.psi = psiq;
  io.F = feval;
  v[1] = IVK[0];
  v[2] = IVK[1];
  u32 f = PT.run(io, v.data());
  if (x)
    for (int i = 0; i < 8; i++) x[i] = v[TOPX[i]];
  return f;
}
struct Tm {
  const char *n[32];
  double c[32], c0;
  int k = 0;
  void start() {
    k = 0;
    c0 = cpu_ms();
  }
  void lap(const char *s) {
    double b = cpu_ms();
    int i = 0;
    while (i < k && strcmp(n[i], s)) i++;
    if (i == k) n[k] = s, c[k] = 0, k++;
    c[i] += b - c0;
    c0 = b;
  }
  void show() {
    double b = 0;
    for (int i = 0; i < k; i++) printf(" %s %.0f", n[i], c[i]), b += c[i];
    printf(" | %.0f core-ms\n", b);
  }
};
static Tm TM;
// arr(stage, data): 0..3 tree arrays before commit, 4 Z, 5 T, 6 D2, 7 alpha, 8 nodes of the second curve
struct Cheat {
  bool force = 0, patch = 0;
  int prep = 0, /* prepare the groups of these slots and stop */ nogrind = -1, badpos = 0, swap = 0;
  std::function<void(K *)> wit;
  std::function<void(int, K *)> hook;
  std::function<void(int, K *)> arr;
  bool det = 0, term = 0;
  const VK *vlist = 0;
};
struct Tr {
  K st[2];
  VK pend, &out;
  u32 num;
  int rd = 0;
  const Cheat &ch;
  K y[8];
  Tr(VK &o, const Cheat &c) : out(o), ch(c) {
    st[0] = IVK[0];
    st[1] = IVK[1];
    num = c.term ? TTM : 0;
  }
  void send(K w) {
    pend.push_back(w);
    out.push_back(w);
  }
  void send(const K *w, int n) {
    while (n--) send(*w++);
  }
  void fill(K *x, size_t i, size_t n) {
    for (size_t j = 0; j < 8; j++) x[j] = j < n ? pend[i + j] : 0;
    x[8] = st[0];
    x[9] = st[1];
  }
  void room(size_t n) {
    size_t i = 0;
    K x[10];
    for (; pend.size() - i >= 8; i += 8) fill(x, i, 8), hash1(x, TCH | num++, 2, st);
    if (pend.size() - i + n > 7 && pend.size() > i)
      fill(x, i, pend.size() - i), hash1(x, TCH | num++, 2, st), i = pend.size();
    pend.erase(pend.begin(), pend.begin() + i);
  }
  const K *draw(int g, const std::function<bool(const K *)> &ok) {
    TM.lap("misc");
    room(0);
    K x[10];
    fill(x, 0, pend.size());
    pend.clear();
    u32 tg = TCH | num++;
    if (rd++ == ch.nogrind) g = 0;
    if (g > 11)
      for (u64 n = 0;; n++) {
        x[7] = 0;
        n = grind(x, tg, g, n);
        x[7] = b2w(n);
        hash1(x, tg, 8, y);
        if (ok(y + 2)) break;
      }
    else {
      auto lg = logf_;
      logf_ = 0;
      std::atomic<u64> nx(0), best(~0ULL);
      int many = g >= 6 && g <= 11 && pool.n > 1;
      pool.run(many ? pool.n : 1, [&](int, int) {
        K z[10], w[8];
        memcpy(z, x, 160);
        for (;;) {
          u64 s = nx.fetch_add(2048), e = s + 2048;
          if (s > best) return;
          while (s < e) {
            z[7] = 0;
            s = grindr(z, tg, g, s, e);
            if (s >= e) break;
            z[7] = b2w(s);
            hash1(z, tg, 8, w);
            if (ok(w + 2)) {
              u64 b = best;
              while (s < b && !best.compare_exchange_weak(b, s)) {}
              return;
            }
            s++;
          }
        }
      });
      logf_ = lg;
      x[7] = b2w(best);
      hash1(x, tg, 8, y);
    }
    out.push_back(x[7]);
    st[0] = y[0];
    st[1] = y[1];
    TM.lap("grind");
    return y + 2;
  }
};
static bool getpos(const K *y, const Shape &h, u32 *ix) {
  int ib = h.ib();
  bool ok = 1;
  for (int q = 0; q < h.t; q++) {
    u32 v = 0;
    for (int i = 0; i < ib; i++) {
      int b = q * ib + i;
      v |= (u32)(w2b(y[b >> 7]) >> (b & 127) & 1) << i;
    }
    ix[q] = v;
    if (h.bin) continue;
    if ((v & 127) >= 125 || (int)(v >> 7 & ((1 << VB[h.d1]) - 1)) >= P5[h.d1]) ok = 0;
  }
  return ok;
}
// a not in V_b
static bool outside(K a, int b) {
  for (int i = 0; i < b; i++) a ^= sqr(a);
  return a != 0;
}
struct Lev {
  int nb, cb, len;
  vector<K *> M, A;
  struct Pin {
    K e, s[20], U[64];
  };
  vector<Pin> pn;
  VK seen;
  bool hide;
  bool fresh(const K *y, int n) {
    for (int i = 0; i < n; i++) {
      if (!outside(y[i], 32)) return 0;
      for (K s : seen)
        if (s == y[i]) return 0;
      for (int j = 0; j < i; j++)
        if (y[j] == y[i]) return 0;
    }
    return 1;
  }
  K rows(const Pin &p, int from, int h) {
    K w[64];
    tensor(w, h, 0, p.s + cb, 1);
    return dot(w, p.U + from, 1 << h);
  }
  K mk(Pin &p, K e, int h, int lim = 64) {
    p.e = e;
    seen.push_back(e);
    svals(e, 20, p.s);
    VK X(len);
    tensor(X.data(), cb, 0, p.s, 1, len);
    pool.run(1 << h, [&](int r, int) { p.U[r] = M[r] && r < lim ? dot(M[r], X.data(), len) : 0; });
    return rows(p, 0, h);
  }
  K add(K e, int h) {
    pn.emplace_back();
    return mk(pn.back(), e, h);
  }
  void folds(Tr &T, K *z) {
    K al = 0;
    for (int b = nb - 1; b >= 0; b--) {
      int n = 1 << b;
      K h[2][32];
      pool.run(2 * n, [&](int i, int) {
        int r = i >> 1;
        h[i & 1][r] = i & 1 ? (M[r + n] ? dot(A[r], M[r + n], len) : 0) : (M[r] ? dot(A[r + n], M[r], len) : 0);
      });
      for (int k = 0; k < 2; k++) {
        K s = 0;
        for (int r = 0; r < n; r++) s ^= h[k][r];
        T.send(s);
      }
      if (b < nb - 1) T.send(al);
      for (auto &p : pn) T.send(rows(p, n, b));
      const K *y = T.draw(P.gf, [&](const K *y) {
        if (!hide) return true;
        if (!outside(y[0], 2) || (b && !fresh(y + 1, 1))) return false;
        if (b) return true;
        K s = 0, k[3] = {1, om(2), om(3)};
        for (int e = 0; e < 3; e++)
          s ^= mul(mul(sqr(k[(e + 1) % 3] ^ k[(e + 2) % 3]), sqr(z[1] ^ k[e])),
                   mul(y[0] ^ k[(e + 1) % 3], y[0] ^ k[(e + 2) % 3]));
        return s != 0;
      });
      K c = z[b] = y[0], e = y[1];
      pool.run(2 * n, [&](int i, int) {
        int r = i >> 1;
        if (i & 1)
          lin2(A[r], A[r + n], c, A[r], nb == 6 ? len : 1 << cb);
        else if (M[r + n])
          axpy(M[r], c, M[r + n], len);
      });
      for (auto &p : pn)
        for (int r = 0; r < n; r++) p.U[r] ^= mul(c, p.U[r + n]);
      if (b) al = add(e, b);
    }
  }
  void queries(const Shape &h, const u32 *ix, K be) {
    int n = h.t + pn.size(), T = pool.n, len = 1 << cb;
    vector<VK> a(T, VK(len, 0));
    VK c(n);
    c[0] = be;
    for (int i = 1; i < n; i++) c[i] = mul(c[i - 1], be);
    pool.run(n, [&](int i, int th) {
      VK X(len);
      xvec(i < h.t ? om((i + h.off) << h.ib() | ix[i]) : pn[i - h.t].e, cb, X.data(), c[i], len);
      for (int k = 0; k < len; k++) a[th][k] ^= X[k];
    });
    for (auto &v : a)
      for (int k = 0; k < len; k++) A[0][k] ^= v[k];
  }
};
// admission: round 1 of a child's groups (the wide one too if it holds no call of the node) without weights (a cache;
// the same in any slot)
struct Prep {
  vector<u8> x;
  u8 *b;
};
static std::multimap<u64, Prep> PREP;
static u64 fp(const u8 *x) {
  u64 h = 0, w;
  for (int i = 0; i + 8 <= P.n1 * P.MB; i += 8) memcpy(&w, x + i, 8), h = (h ^ w) * 0x9e3779b97f4a7c15ULL, h ^= h >> 29;
  return h;
}
static const u8 *cached(const u8 *x) {
  if (PREP.empty()) return 0;
  auto r = PREP.equal_range(fp(x));
  for (auto i = r.first; i != r.second; ++i)
    if (!memcmp(i->second.x.data(), x, i->second.x.size())) return i->second.b;
  return 0;
}
// every call holds the key
static void sdig(const K *key, const VK &s, K *o, u32 tg = TA_SEED + 2) {
  K x[10] = {key[0], key[1]};
  x[8] = s.size();
  for (size_t i = 0; i < s.size(); i += 6) {
    for (size_t j = 0; j < 6; j++) x[2 + j] = i + j < s.size() ? s[i + j] : 0;
    hash1(x, tg, 2, x + 8);
  }
  o[0] = x[8];
  o[1] = x[9];
  explicit_bzero(x, 160);
}
struct Kept {
  VK pf, v;
};
static vector<Kept> KEPT;
static const Kept *kept(const VK &s) {
  for (auto &k : KEPT)
    if (k.pf == s) return &k;
  return 0;
}
static u32 admit(const VK &pf, u8 *&buf) {
  VK v(PT.nv);
  Io io;
  io.s[0] = pf.data();
  io.n[0] = pf.size();
  io.psi = psiq;
  io.F = feval;
  v[1] = IVK[0];
  v[2] = IVK[1];
  if (u32 f = PT.run(io, v.data())) return f;
  int g = P.gc - 1, wd = 1;
  for (auto &c : PN.calls)
    if (!c.sec && c.cls != -3 && P.wide(c.cell / P.n1)) wd = 0;
  size_t gs = P.n1 * P.MB, bs = gate_prep_size(GC, 1);
  vector<u8> X((g + 1) * gs + 64, 0);
  for (size_t i = 0; i < PT.calls.size(); i++) {
    const Call &c = PT.calls[i];
    int e = PN.calls[PN.c0[0] + i].cell, b = e / P.n1 / NS;
    u64 in[21];
    K x[10];
    for (int j = 0; j < 10; j++) x[j] = v[c.x[j]];
    rawin(x, PT.tagof(c, v.data()), in);
    memcpy(&X[b * gs + e % P.n1 * P.MB], in, P.MB);
  }
  if (!buf) buf = balloc<u8>(g * bs + wd * gate_prep_size(GC, 4));
  gate_prep(GC, g, X.data(), 1, buf);
  if (wd) gate_prep(GC, 1, &X[g * gs], 4, buf + g * bs);
  for (int b = 0; b < g + wd; b++)
    PREP.insert({fp(&X[b * gs]), {vector<u8>(&X[b * gs], &X[(b + 1) * gs]), buf + b * bs}});
  KEPT.push_back({pf, v});
  return 0;
}
static VK LASTW, LASTV;
// list of items (2 words each), padded with zero items to blocks of 4
static void lname(VK l, K *o) {
  l.resize((l.size() + 7) & ~7);
  K x[10] = {};
  for (size_t i = 0; i < l.size(); i += 8) memcpy(x, &l[i], 128), hash1(x, TA_LIST, 2, x + 8);
  o[0] = x[8];
  o[1] = x[9];
}
static void lval(VK l, const K *g, K *o) {
  l.resize((l.size() + 7) & ~7);
  K a = 1, b = 0;
  for (size_t i = 0; i < l.size(); i += 2) {
    K c = g[0] ^ l[i], d = g[1] ^ l[i + 1], e = mul(b, d);
    b = mul(a, d) ^ mul(b, c) ^ e;
    a = mul(a, c) ^ mul(e, (K)1 << 121);
  }
  o[0] = a;
  o[1] = b;
}
// strictly increasing, nonzero, capped
static bool canonical(const VK &l) {
  if (l.size() % 2 || (int)l.size() > 8 * (P.NC + 1 - NS)) return 0;
  for (size_t i = 0; i < l.size(); i += 2) {
    K a = i ? l[i - 2] : 0, b = i ? l[i - 1] : 0;
    if (l[i] < a || (l[i] == a && l[i + 1] <= b)) return 0;
  }
  return 1;
}
static u32 accept(const VK &pf, const VK &list, const K *an, int term = 0) {
  if (!canonical(list)) return 1u << F_LEN;
  K x[8], n[2];
  u32 f = verify(pf, x, term);
  lname(list, n);
  if (x[0] != n[0] || x[1] != n[1]) f |= 1u << F_NAME;
  if (x[2] != an[0] || x[3] != an[1]) f |= 1u << F_LIFT;
  lval(list, x + 4, n);
  if (!(P.del >> F_VAL & 1) && (x[6] != n[0] || x[7] != n[1])) f |= 1u << F_VAL;
  return f;
}
#ifndef SRCID
#define SRCID 0 // build.sh passes a digest of the sources
#endif
template <class F> struct AtEnd {
  F f;
  ~AtEnd() { f(); }
};
template <class F> AtEnd(F) -> AtEnd<F>;
static u32 LASTF, LASTB, LASTG;
static int NOPAIR, SPY;
static std::unordered_map<u64, const char *> SPYM;
static void spy(const K *w, size_t n, const char *t) {
  if (SPY)
    for (size_t i = 0; i < n; i++)
      if (w[i] >> 64 && w2b(w[i]) >> 64) SPYM[~(u64)w[i]] = t, SPYM[~(u64)w2b(w[i])] = t;
} // tests only: NOPAIR turns the pair path off, SPY records secret words for a memory scan
// key: the caller's key for the coins, needed if a slot holds V, S or reads
static VK prove(const K *key, const VK &list, const K *an, const VK *const *ss, const Cheat &ch = Cheat()) {
  TM.start();
  const Prog &pg = PN;
  const Tab &t = TB;
  const Shape *sh = P.sh + (ch.term ? 4 : 0);
  u32 tm = ch.term ? TTM : 0;
  K x[2];
  lname(list, x);
  const int G = P.G, n1 = P.n1, k0 = P.k0, kd = P.kd, lw = P.lw, R2 = P.R2, NT = P.NT, KS = 1 << P.cb, r1n = 1 << P.l1,
            r20 = P.row0(2), H2 = 1 << P.S2, fn = 1 << P.fb, tn = (k0 + 64 * 51 + 1791) / 128;
  static K *a0, *a1, *a2, *a3, *M, *A, *q1, *Zr, *Zl, *p2;
  static u8 *X;
  if (!a0)
    a0 = balloc<K>(KS * 12), a1 = balloc<K>(8192 * 32), a2 = balloc<K>(KS * 8), a3 = balloc<K>(KS * 12),
    M = balloc<K>(64 * KS), A = balloc<K>(64 * KS), q1 = balloc<K>(2048 * 128), p2 = balloc<K>(2048 * 64),
    Zr = balloc<K>(64 * P.M), Zl = balloc<K>(64 * P.M), X = balloc<u8>(128 * 64 * P.MB + 64);
  // seed: all inputs, then fresh bytes
  const Kept *kp[NS + 1] = {};
  for (int c = 0; c < NS; c++)
    if ((*ss[NS])[4 * c] == 1) kp[c] = kept(*ss[c]);
  if (!(key[0] | key[1]))
    for (int i = 0; i < 4 * NS; i++)
      if (i % 4 && (*ss[NS])[i]) return LASTF = 1u << F_MASK, VK();
  K sd[10] = {IVK[0], IVK[1], tm, SRCID};
  static VK rb;
  rb.resize(128 * tn);
  size_t ri = 0;
  {
    VK d = {IVK[0], IVK[1], tm, x[0], x[1], an[0], an[1]};
    d.resize(9 + 2 * NS);
    pool.run(NS + 1, [&](int i, int) { sdig(key, *ss[i], &d[7 + 2 * i]); });
    K fr[6] = {};
    if (!ch.det && getrandom(fr, 96, 0) != 96) DIE("coins");
    d.push_back(fr[0]);
    d.push_back(fr[1]);
    hash1(sd, TA_SEED + 3, 2, sd);
    sdig(key, d, sd + 8, TA_SEED);
    sd[0] = 0;
    sd[2] = key[0];
    sd[3] = key[1];
    memcpy(sd + 4, fr + 2, 64);
    explicit_bzero(fr, 96);
    explicit_bzero(d.data(), 16 * d.size());
  }
  // coin call: (counter, H(ivk, form, sources), key 2, fresh 4, digest 2)
  pool.run(16, [&](int id, int) {
    K x[10];
    memcpy(x, sd, 160);
    for (int i = tn * id; i < tn * id + tn; i++) x[0] = i, hash1(x, TA_SEED + 1, 8, &rb[8 * i]);
  });
  spy(sd + 4, 4, "fresh seed word");
  spy(sd + 8, 2, "seed digest");
  spy(rb.data(), rb.size(), "tape word");
  auto rnd = [&] {
    if (ri >= rb.size()) DIE("tape");
    return rb[ri++];
  };
  VK v(pg.nv, 0), W((size_t)kd << lw, 0), pf;
  v[1] = IVK[0];
  v[2] = IVK[1];
  v[3] = x[0];
  v[4] = x[1];
  v[5] = an[0];
  v[6] = an[1];
  Io io;
  io.stmt = [&](const K *y, K *o) {
    o[0] = y[0];
    o[1] = y[1];
    lval(ch.vlist ? *ch.vlist : list, y, o + 2);
  };
  for (int c = 0; c < NS; c++)
    if (kp[c]) io.kept |= 1 << c, memcpy(&v[pg.cv[c]], &kp[c]->v[11], 16 * (PT.nv - 11));
  for (int i = 0; i <= NS; i++) io.s[i] = ss[i]->data(), io.n[i] = ss[i]->size();
  io.rnd = rnd;
  io.psi = psiq;
  io.F = feval;
  io.hook = ch.hook;
  io.swap = ch.swap;
  static Tree tr[4];
  static u8 *X2 = balloc<u8>(128 * 64 * P.MB + 64);
  VK av, ab;
  AtEnd wipe{[&] {
    std::pair<void *, size_t> z[] = {{sd, 10},
                                     {rb.data(), rb.size()},
                                     {v.data(), v.size()},
                                     {W.data(), W.size()},
                                     {av.data(), av.size()},
                                     {ab.data(), ab.size()},
                                     {a0, k0 * 12},
                                     {a1, 8192 * 32},
                                     {a2, k0 * 8},
                                     {a3, k0 * 12},
                                     {q1, 2048 * 128},
                                     {p2, 2048 * 64},
                                     {Zr, 64 * P.M},
                                     {Zl, 64 * P.M},
                                     {X, 8 * 64 * P.MB},
                                     {X2, 8 * 64 * P.MB},
                                     {tr[0].ck, k0 * 12},
                                     {tr[1].ck, 8192 * 32},
                                     {tr[2].ck, k0 * 12}};
    pool.run(19 + 64 + pool.n, [&](int i, int) {
      if (i >= 19 + 64) {
        if (TBUF[i - 19 - 64]) explicit_bzero(TBUF[i - 19 - 64], 16 * 4096 * 12);
      } else if (i >= 19) {
        int r = i - 19;
        if (r < P.row0(0) + P.wW || (r >= P.row0(2) && r < P.row0(2) + 9)) explicit_bzero(M + r * KS, 16 * k0);
      } else if (z[i].first)
        explicit_bzero(z[i].first, 16 * z[i].second);
    });
    TM.lap("wipe");
  }};
  static Cur cu;
  K pT0[2 * H2];
  AtEnd wipe2{[&] {
    explicit_bzero(cu.T, sizeof cu.T);
    explicit_bzero(pT0, 16 * 2 * H2);
  }};
  if ((LASTF = pg.run(io, v.data())) && !ch.force && !ch.prep) return {};
  for (u32 i = 0; i < pg.nv; i++) W[t.pos[i]] ^= v[i];
  auto &Tn = cu.T;
  cu.nd.clear();
  for (int n = 0; n < P.NN; n++)
    if (n == 2 * NS || t.fl(n / 2, 1, W.data())) {
      cu.nd.push_back(n);
      for (int i = 0; i < NT; i++) Tn[n][i] = W[t.T[n][i]];
    }
  cu.init();
  TM.lap("wit");
  if (!ch.prep) pTpoly(cu, pT0);
  TM.lap("pT");
  for (int n = 0; n < 2 * NS; n++)
    if (!t.fl(n / 2, 1, W.data())) {
      cu.at(n, Tn[n], 1);
      for (int i = 0; i < NT; i++) W[t.T[n][i]] = Tn[n][i];
      W[t.val[n]] = peval(pT0, 8, om(n));
    }
  for (int i = 0; i < n1 * G; i++) {
    auto &e = t.ce[i];
    if (e.c < 0) continue;
    bool u = 0;
    for (int k = 1; k < 5; k++) u |= e.call[k] >= 0 && t.fl(e.c, k, W.data());
    if (u) continue;
    K x[10], y[8], o = 0;
    for (int j = 0; j < 10; j++) o |= x[j] = W[P.cell(i % n1, i / n1, j)];
    if (o) hash1(x, 0, 8, y);
    for (int j = 0; j < 8; j++)
      if (e.y[j] != NO) W[e.y[j]] = o ? y[j] : H0[j];
  }
  auto getz = [&](int c, K *z) {
    K p[1280];
    for (int i = 0; i < 1280; i++) p[i] = W[P.plane(c, i / 10, i % 10)];
    planes2z(p, z);
    for (int i = 0; i < 32; i++) z[1280 + i] = W[t.Zt[c][i]];
  };
  for (int c = 0; c < NS; c++)
    if (!t.fl(c, 1, W.data())) {
      K z[1312], y[8];
      getz(c, z);
      feval(z, y);
      for (int j = 0; j < 8; j++) W[t.Y[c][j]] = y[j];
    }
  if (ch.wit) ch.wit(W.data());
  if (ch.force) LASTB = t.badrows(W.data());
  for (int n = 0; n < 2 * NS; n++) spy(Tn[n] + 1, 17, "point of the table curve");
  for (int u = 0; u < 128; u++)
    for (int j = 0; j < 10; j++) W[P.plane(NS, u, j)] = rnd();
  for (int c = 0; c < k0; c++)
    for (int r = 0; r < 12; r++) a0[12 * c + r] = r >= P.wW ? 0 : c >= kd ? rnd() : W[c << lw | r];
  if (ch.force || ch.det) LASTW = W, LASTV = v;
  TM.lap("wit");
  Tr T(pf, ch);
  auto any = [](const K *) { return true; };
  auto commit = [&](int i, K *a) {
    TM.lap("misc");
    int r0 = P.row0(i);
    if (i < 3)
      pool.run(k0 / 64, [&](int b, int) {
        for (int r = 0; r < sh[i].nrow; r++) {
          K *m = M + (r0 + r) * KS;
          for (int c = 64 * b; c < 64 * b + 64; c++) m[c] = a[c * sh[i].rs + r];
        }
      });
    if (ch.arr) ch.arr(i, a);
    VK tp(2 * sh[i].ntop());
    tr[i].commit(sh[i], a, tp.data());
    if (tm) {
      K x[10] = {};
      tp.resize((tp.size() + 7) & ~7);
      for (size_t k = 0; k < tp.size(); k += 8) memcpy(x, &tp[k], 128), hash1(x, TRT | tm | i << 8 | k / 8, 2, x + 8);
      T.send(x + 8, 2);
    } else
      T.send(tp.data(), tp.size());
    TM.lap("trees");
  };
  T.send(&v[3], 8);
  if (!ch.prep) commit(0, a0);
  T.room(2);
  T.send(rnd());
  T.send(rnd());
  K pt[64], *nu = pt + 1, *s1v = nu + P.NR, *s2v = s1v + P.S1, *thv = s2v + P.S2;
  for (int r = 0; r < 3; r++) {
    const K *y = T.draw(P.gnu, [](const K *y) { return y[0] && y[1] && y[2] && y[3] && y[4]; });
    for (int i = 0; i < 5; i++) nu[5 * r + i] = sqr(y[i]);
  }
  for (int i = 0; i < SB; i++) nu[15 + i] = sqr(nu[i]);
  static Ctx<K> cx;
  cx.nus(nu);
  K w[64][8], wl[64][8];
  int nl = 0, lv[64];
  u64 dup = 0;
  for (int b = 0; b < R2; b++)
    for (int j = 0; j < 8; j++) w[b][j] = b == G + NS || (!P.wide(b) && j > 1) ? 0 : cx.w[8 * b + j];
  // groups of equal rows add nothing to q1; a repeated group is run once
  {
    bool z[64];
    size_t gs = n1 * P.MB;
    pool.run(G, [&](int b, int) {
      for (int a = 0; a < n1; a++) {
        u8 *p = X + b * gs + a * P.MB;
        u32 tg = t.tagw(t.ce[a + n1 * b], W.data());
        for (int j = 0; j < 10; j++) {
          K u = w2b(W[P.cell(a, b, j)]);
          memcpy(p + 16 * j, &u, 16);
        }
        memcpy(p + 160, &tg, 4);
      }
      z[b] = memcmp(X + b * gs, X + b * gs + P.MB, gs - P.MB);
      if (!z[b])
        for (int i = 0; i < P.M; i++) Zr[b * P.M + i] = X[b * gs + i / 8] >> i % 8 & 1;
    });
    for (int b = 0; b < G; b++)
      if (z[b]) {
        if (nl && lv[nl - 1] == b - 1 && !memcmp(X + (nl - 1) * gs, X + b * gs, gs)) {
          dup |= 1ULL << b;
          for (int j = 0; j < 8; j++) wl[nl - 1][j] ^= w[b][j];
        } else
          memmove(X + nl * gs, X + b * gs, gs), memcpy(wl[nl], w[b], 128), lv[nl++] = b;
      }
  }
  if (ch.prep) {
    size_t gs = n1 * P.MB;
    for (int i = 0; i < nl; i++) {
      int b = lv[i], q = P.wide(b) ? 4 : 1;
      if ((b < NS * P.gc ? ch.prep >> b % NS & 1 : b < G - 1) && (q == 1 || SB > 1) && !cached(X + i * gs)) {
        u8 *m = balloc<u8>(gate_prep_size(GC, q));
        gate_prep(GC, 1, X + i * gs, q, m);
        PREP.insert({fp(X + i * gs), {vector<u8>(X + i * gs, X + (i + 1) * gs), m}});
      }
    }
    TM.lap("prep");
    return {};
  }
  TM.lap("misc");
  {
    const void *bl[64], *b4[NS];
    K wp[64][8], wr[64][8], w4[NS][8];
    int np = 0, nr = 0, n4 = 0;
    size_t gs = n1 * P.MB;
    for (int i = 0; i < nl; i++) {
      const u8 *c = cached(X + i * gs);
      if (c && P.wide(lv[i]))
        b4[n4] = c, memcpy(w4[n4++], wl[i], 128);
      else if (c)
        bl[np] = c, memcpy(wp[np++], wl[i], 128);
      else
        memcpy(X2 + nr * gs, X + i * gs, gs), memcpy(wr[nr++], wl[i], 128);
    }
    LASTG = nr;
    if (np)
      gate_q1_prep(GC, np, 1, bl, (gk *)wp, nr, X2, (gk *)wr, (gk *)q1);
    else
      gate_q1(GC, nr, X2, (gk *)wr, (gk *)q1);
    if (n4) {
      gate_q1_prep(GC, n4, 4, b4, (gk *)w4, 0, X2, (gk *)wr, (gk *)a1);
      for (int i = 0; i < P.D * n1; i++) q1[i] ^= a1[i];
    }
  }
  TM.lap("q1");
  av.assign(256 * H2, 0);
  ab.assign(512 * H2, 0);
  avec(t, cx, W.data(), av.data());
  for (int s = 0; s < 256 * H2; s++)
    if (t.spos[s] != NO)
      ab[(s & 255) * 2 * H2 + (s >> 8)] = av[s], ab[(s & 255) * 2 * H2 + H2 + (s >> 8)] = W[t.spos[s]];
  memset(a1, 0, 16 * r1n * kd);
  memcpy(a1, q1, 16 * std::min(r1n * P.kq1, P.D * n1));
  K *P1 = a1 + r1n * P.cP1;
  {
    vector<VK> pp(H2 / 8, VK(512));
    pool.run(H2 / 8, [&](int id, int) {
      K u[256 * 16];
      for (int i = 0; i < 256; i++)
        memcpy(u + 16 * i, &ab[2 * H2 * i + 8 * id], 128), memcpy(u + 16 * i + 8, &ab[2 * H2 * i + H2 + 8 * id], 128);
      for (int h = 0; h < 2; h++) {
        if (h) ifft(u, 16, 8, 0), fft(u, 16, 8, 256);
        for (int i = 0; i < 256; i++) pp[id][256 * h + i] = dot(u + 16 * i, u + 16 * i + 8, 8);
      }
    });
    xsum(pp, P1);
  }
  ifft(P1, 1, 9, 0);
  if (ch.patch) P1[255] = 0;
  TM.lap("P1");
  for (int i = r1n * kd; i < r1n * k0; i++) a1[i] = rnd();
  commit(1, a1);
  Lev L;
  L.nb = 6;
  L.cb = P.cb;
  L.len = k0;
  L.hide = 1;
  L.M.assign(64, 0);
  L.A.resize(64);
  for (int r = 0; r < 64; r++) {
    L.A[r] = A + r * KS;
    if (r < r1n + P.wW || (r >= r20 && r < r20 + 9)) L.M[r] = M + r * KS;
  }
  Lev::Pin xi[2];
  {
    const K *y = T.draw(0, [&](const K *y) { return L.fresh(y, 2); });
    K e[2] = {y[0], y[1]};
    for (int i = 0; i < 2; i++) T.send(L.mk(xi[i], e[i], 6, r20));
  }
  T.room(8);
  auto off = [](const K *y) { return outside(y[0], 8); };
  K r1 = sqr(*T.draw(P.gr1, off)), s1a[20], s2a[20];
  svals(r1, 20, s1a);
  memcpy(s1v, s1a, 16 * P.S1);
  cx.ax1(s1a);
  TM.lap("misc");
  gate_fold1(GC, nl, X, *(gk *)&r1, (gk *)Zl);
  TM.lap("fold1");
  for (int i = 0; i < nl; i++) memcpy(Zr + lv[i] * P.M, Zl + i * P.M, 16 * P.M);
  for (int b = 0; b < G; b++)
    if (dup >> b & 1) memcpy(Zr + b * P.M, Zr + (b - 1) * P.M, 16 * P.M);
  for (int c = 0; c <= NS; c++) getz(c, Zr + (G + c) * P.M);
  const int RN = P.RN;
  K wn[64][8] = {};
  for (int r = 0; r < R2; r++) {
    memcpy(wn[P.node(r)], w[r], 128);
    for (int d = 0; d <= P.dbl(r); d++) memcpy(Zl + (P.node(r) + d) * P.M, Zr + r * P.M, 16 * P.M);
  }
  if (ch.arr) ch.arr(8, Zl);
  bool pair = SB > 1 && !NOPAIR;
  for (int i = 0; pair && i < RN; i += 2) pair = !memcmp(Zl + i * P.M, Zl + (i + 1) * P.M, 16 * P.M);
  TM.lap("misc");
  if (pair) {
    K wa[32][8], wb[32][8], *pa = q1, *pb = q1 + 32 * P.D;
    for (int i = 0; i < RN / 2; i++) {
      memcpy(Zr + i * P.M, Zl + 2 * i * P.M, 16 * P.M);
      for (int j = 0; j < 8; j++)
        wb[i][j] = wn[2 * i][j] ^ wn[2 * i + 1][j], wa[i][j] = wn[2 * i][j] ^ mul(om(2 * i), wb[i][j]);
    }
    p2x(RN / 2, Zr, wa[0], wb[0], pa, pb);
    for (int i = 0; i < RN / 2 * P.D; i++) p2[2 * i] = pa[i], p2[2 * i + 1] = pb[i];
  } else
    gate_p2(GC, 1, RN, (gk *)Zl, (gk *)wn, (gk *)p2);
  LASTG += 100 * pair;
  TM.lap("p2");
  memset(a2, 0, 16 * 8 * kd);
  memcpy(a2, p2, 16 * 8 * P.kq2);
  K *P2 = a2 + 8 * P.cP2, *pT = a2 + 8 * P.cT, fa[2 * H2], fb[2 * H2];
  memset(fa, 0, sizeof fa);
  gk zg = gate_nod(n1, *(gk *)&r1);
  K ZA = *(K *)&zg;
  for (int i = 0; i < 256; i++) axpy(fa, cx.L1[i], &ab[2 * H2 * i], 2 * H2);
  memcpy(fb, fa, sizeof fa);
  for (int h = 0; h < 2; h++) ifft(fb + H2 * h, 1, P.S2, 0), fft(fb + H2 * h, 1, P.S2, H2);
  for (int i = 0; i < H2; i++) P2[i] = mul(fa[i], fa[H2 + i]), P2[H2 + i] = mul(fb[i], fb[H2 + i]);
  ifft(P2, 1, P.S2 + 1, 0);
  memcpy(pT, pT0, sizeof pT0);
  if (ch.patch) {
    P2[H2 - 1] = peval(P1, 512, r1);
    K s = mul(ZA, peval(a1, r1n * P.kq1, r1));
    for (int b = 0; b < G + NS; b++)
      for (int j = 0; j < 8; j++)
        if (w[b][j]) {
          K u = 0;
          if (b >= G)
            u = W[t.Y[b - G][j]];
          else
            for (int a = 0; a < n1; a++) u ^= mul(cx.La[a], W[t.ce[a + n1 * b].y[j]]);
          s ^= mul(u, w[b][j]);
        }
    a2[16 * NS - 1] = s;
    for (int n = 0; n < 2 * NS; n++) {
      K d = peval(pT, 8, om(n)) ^ W[t.val[n]];
      for (int i = 0; i < P.NN; i++) pT[i] ^= mul(d, C.n5[n][i]);
    }
  }
  for (int i = 8 * kd; i < 8 * k0; i++) a2[i] = rnd();
  for (int c = 0; c < k0; c++) memcpy(a3 + 12 * c, a2 + 8 * c, 128), a3[12 * c + 8] = rnd();
  K kw[4][7];
  for (int e = 1; e < 4; e++) {
    kw[e][0] = 1;
    for (int i = 1; i < 7; i++) kw[e][i] = mul(kw[e][i - 1], om(e));
    int c = k0 - e;
    K s = 0;
    for (int r = 0; r < 64; r++)
      if (L.M[r] && r != r20) s ^= mul(kw[e][__builtin_popcount(r)], r < r20 ? M[r * KS + c] : a3[12 * c + r - r20]);
    a3[12 * c] = mul(s, inv(kw[e][__builtin_popcount(r20)]));
  }
  commit(2, a3);
  {
    const K *y = T.draw(P.gp, [&](const K *y) { return L.fresh(y, 5); });
    K e[5];
    memcpy(e, y, 80);
    for (int i = 0; i < 5; i++) T.send(L.add(e[i], 6));
  }
  K r2 = sqr(*T.draw(P.gr2, off));
  svals(r2, 20, s2a);
  memcpy(s2v, s2a, 16 * P.S2);
  cx.ax2(s2a);
  K al[4 * NS];
  pool.run(H2, [&](int h, int) { scale(&av[256 * h], cx.L2[h], cx.L1, 256); });
  ahat(t, cx, av.data(), W.data(), al);
  TM.lap("ahat");
  {
    K Z[1312], Y[8], pl[1280], dp[260] = {}, To[64];
    gate_fold2(GC, 1, RN, (gk *)Zl, *(gk *)&r2, (gk *)Z);
    if (ch.arr) ch.arr(4, Z);
    feval(Z, Y);
    z2planes(Z, pl);
    pf.insert(pf.end(), pl, pl + 1280);
    for (int u = 0; u < 128; u++) hash1(pl + 10 * u, TPL | tm | u, 2, dp + 2 * u);
    for (int i = 0; i < 26; i++) {
      K d[2];
      hash1(dp + 10 * i, TPN | tm | i, 2, d);
      T.pend.push_back(d[0]);
      T.pend.push_back(d[1]);
    }
    K a = dot(cx.L2, fa, H2), b = dot(cx.L2, fa + H2, H2), vT = peval(pT, 2 * H2, r2);
    for (int i = 0; i < NT; i++) {
      Acc s;
      for (int n = 0; n < P.NN; n++) s.mac(cx.Lc[n], Tn[n][i]);
      To[i] = s.get();
    }
    if (ch.arr) {
      K o = To[3];
      ch.arr(5, To);
      if (o != To[3]) vT = psi1(To);
    }
    if (ch.patch) {
      a = mul(peval(P2, 2 * H2, r2), inv(b));
      K l[64], cj[8] = {}, s = peval(a2, 8 * P.kq2, r2);
      lagV(l, s2a, P.lb, 0);
      for (int j = 0; j < 8; j++) {
        for (int g = 0; g < RN; g++) cj[j] ^= mul(l[g], wn[g][j]);
        if (j) s ^= mul(cj[j], Y[j]);
      }
      Y[0] = mul(s, inv(cj[0]));
    }
    T.send(Z + 1280, 32);
    T.send(Y, 8);
    T.send(To, NT);
    T.send(vT);
    T.send(a);
    T.send(b);
    if (ch.arr) ch.arr(7, al);
    T.send(al, 4 * NS);
  }
  K mu[15], th[128], rho[128];
  {
    const K *y = T.draw(P.gb, [](const K *y) { return y[0] != 0; });
    K sg[128];
    mu[0] = th[0] = sg[0] = 1;
    for (int i = 1; i < 128; i++) th[i] = mul(th[i - 1], y[1]), sg[i] = mul(sg[i - 1], y[2]);
    for (int i = 1; i < 15; i++) mu[i] = mul(mu[i - 1], y[0]);
    for (int u = 0; u < 128; u++) rho[u] = mul(mu[4], dot(sg, C.bf[u], 128));
    for (int i = 0; i < 7; i++) thv[i] = th[1 << i];
  }
  cx.batch(mu[1], thv);
  {
    VK aw(W.size(), 0), x1(k0, 0), x2(k0, 0), xo[2] = {VK(k0), VK(k0)};
    K w1[32], w2[8], wo[2][64];
    wvec(t, cx, av.data(), aw.data());
    for (int i = 0; i < 4 * NS; i++) aw[P.flagp(i / 4, i % 4)] ^= mul(al[i], cx.cf[i / 4][0]);
    pool.run(G, [&](int b, int) {
      for (int a = 0; a < n1; a++) {
        K f = linmap(rho, w2b(mul(cx.La[a], cx.Lb[b])));
        for (int j = 0; j < 10; j++) aw[P.cell(a, b, j)] ^= mul(f, th[j]);
      }
    });
    for (int c = 0; c <= NS; c++)
      for (int u = 0; u < 128; u++) {
        K f = linmap(rho, w2b(mul(BAS[u], cx.Lb[G + c])));
        for (int j = 0; j < 10; j++) aw[P.plane(c, u, j)] ^= mul(f, th[j]);
      }
    tensor(x1.data(), P.cb, 0, s1a + P.l1, mul(mu[2], ZA), P.kq1);
    tensor(&x1[P.cP1], 9 - P.l1, 0, s1a + P.l1, mu[7]);
    tensor(w1, P.l1, 0, s1a, 1);
    tensor(x2.data(), P.cb, 0, s2a + 3, mu[5], P.kq2);
    tensor(&x2[P.cP2], P.lb, 0, s2a + 3, mu[8]);
    tensor(&x2[P.cT], P.lb, 0, s2a + 3, mu[9]);
    tensor(w2, 3, 0, s2a, 1);
    for (int i = 0; i < 2; i++)
      tensor(xo[i].data(), P.cb, 0, xi[i].s, mu[10 + i], k0), tensor(wo[i], 6, 0, xi[i].s + P.cb, 1);
    pool.run(64, [&](int r, int) {
      K *a = L.A[r];
      if (r < r1n)
        scale(a, w1[r], x1.data(), k0);
      else if (r >= r20 && r < r20 + 8)
        scale(a, w2[r - r20], x2.data(), k0);
      else {
        memset(a, 0, 16 * k0);
        if (r < r1n + P.wW)
          for (int c = 0; c < kd; c++) a[c] = aw[c << lw | (r - r1n)];
      }
      if (r < r20)
        for (int i = 0; i < 2; i++) axpy(a, wo[i][r], xo[i].data(), k0);
      for (int e = 1; e < 4; e++) a[k0 - e] ^= mul(mu[11 + e], kw[e][__builtin_popcount(r)]);
    });
    L.A[r1n - 1][P.cP1 + 256 / r1n - 1] ^= mu[6];
    L.A[r20 + 7][2 * NS - 1] ^= mu[2];
    L.A[r20 + 7][P.cP2 + 8 * NS - 1] ^= mu[7];
    for (int n = 0; n < 2 * NS; n++)
      for (int r = 0; r < 2 * NS; r++) L.A[r20 + r][P.cT] ^= mul(mul(mu[3], th[P.IV + n]), xnode(r, n));
  }
  TM.lap("wvec");
  K zr[6], zc[16];
  L.folds(T, zr);
  K *D1 = L.M[0];
  commit(3, D1);
  Lev N;
  N.nb = P.fb;
  N.cb = P.cb1;
  N.len = P.k1;
  N.hide = 0;
  VK m1(KS, 0), b1(KS, 0);
  for (int r = 0; r < fn; r++) {
    N.M.push_back(&m1[512 * r]);
    N.A.push_back(&b1[512 * r]);
    for (int c = 0; c < P.k1; c++) m1[512 * r + c] = D1[fn * c + r];
  }
  {
    const K *y = T.draw(P.gp, any);
    K e[5];
    memcpy(e, y, 80);
    for (int i = 0; i < 5; i++) T.send(N.add(e[i], P.fb));
  }
  u32 ix[64];
  vector<VK> o[3];
  auto drawpos = [&](int g, const Shape &h, int bad) {
    const K *y = T.draw(g, [&](const K *y) {
      u32 j[64];
      return getpos(y, h, j) != (bool)bad;
    });
    getpos(y, h, ix);
    return h.t * h.ib() > 512 ? *T.draw(P.gbe, any) : y[4];
  };
  auto canon = [&](const Shape &h, u32 *j) {
    for (int q = 0; q < h.t; q++) {
      j[q] = ix[q];
      if (tm) continue;
      if ((j[q] & 127) >= 125) j[q] &= ~127;
      u32 m = ((1 << VB[h.d1]) - 1) << 7;
      if ((int)((j[q] & m) >> 7) >= P5[h.d1]) j[q] &= ~m;
    }
  };
  u32 jx[64];
  K be = drawpos(tm ? P.tz : P.z0, sh[0], ch.badpos);
  canon(sh[0], jx);
  for (int k = 0; k < 3; k++) tr[k].open(jx, o[k]);
  for (int q = 0; q < sh[0].t; q++)
    for (int k = 0; k < 3; k++) pf.insert(pf.end(), o[k][q].begin(), o[k][q].end());
  TM.lap("open");
  memset(L.A[0] + k0, 0, 16 * (KS - k0));
  for (int i = 0; i < 2; i++) {
    const K *s = xi[i].s + P.cb;
    K f = mul(mu[10 + i], mul(zr[5], zr[4] ^ s[4]) ^ (SB == 1 ? mul(zr[4], s[5]) : 0));
    for (int b = 0; b < 4; b++) f = mul(f, zr[b] ^ s[b]);
    VK xo(KS);
    tensor(xo.data(), P.cb, 0, xi[i].s, f);
    for (int c = k0; c < KS; c++) L.A[0][c] ^= xo[c];
  }
  L.queries(sh[0], ix, be);
  for (int r = 0; r < fn; r++)
    for (int c = 0; c < 512; c++) b1[512 * r + c] = L.A[0][fn * c + r];
  N.folds(T, zc);
  K *m = N.M[0], *a = N.A[0];
  if (ch.arr) ch.arr(6, m);
  T.send(m, P.k1);
  be = drawpos(tm ? P.tz1 : P.z1, sh[3], 0);
  tr[3].open(ix, o[0]);
  for (auto &e : o[0]) pf.insert(pf.end(), e.begin(), e.end());
  N.queries(sh[3], ix, be);
  for (int n = 512; n > 1;) {
    int r = n > 2 ? 4 : 2, q = n / r;
    K h[7] = {};
    for (int i = 0; i < r; i++)
      for (int j = 0; j < r; j++)
        if (i != j) h[r - 1 - i + j] ^= dot(a + i * q, m + j * q, q);
    for (int i = 0; i < 2 * r - 1; i++)
      if (i != r - 1) T.send(h[i]);
    K z = *T.draw(P.gt, any), u = z;
    for (int i = 1; i < r; i++, u = mul(u, z)) axpy(m, u, m + i * q, q), lin2(a, a + i * q, z, a, q);
    n = q;
  }
  TM.lap("misc");
  if (!ch.force && ch.nogrind < 0 && !ch.badpos && !SWAPT && !SPOIL && verify(pf, 0, ch.term)) return {};
  TM.lap("check");
  return pf;
} // a proof is released only after it passes the verifier
// terminal wire form: nonces in 4 bytes
static vector<u8> nonces() {
  vector<u8> m;
  for (auto &o : PX.ops) {
    if (o.t == IN) m.push_back(o.fam);
    if (o.t == PATH) m.insert(m.end(), 2 * P.sh[o.e0].ib(), 0);
  }
  return m;
}
static vector<u8> packT(const VK &pf) {
  auto m = nonces();
  vector<u8> o;
  for (size_t i = 0; i < pf.size(); i++) {
    K w = m[i] ? w2b(pf[i]) : pf[i];
    o.insert(o.end(), (u8 *)&w, (u8 *)&w + (m[i] ? 4 : 16));
  }
  return o;
}
static VK unpackT(const vector<u8> &b) {
  VK pf;
  size_t i = 0;
  for (u8 f : nonces()) {
    K w = 0;
    int n = f ? 4 : 16;
    if (i + n > b.size()) return {};
    memcpy(&w, &b[i], n);
    i += n;
    pf.push_back(f ? b2w(w) : w);
  }
  if (i != b.size()) return {};
  return pf;
}
