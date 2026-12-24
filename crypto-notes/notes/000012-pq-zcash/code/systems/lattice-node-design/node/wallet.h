// wallet: chain, scan, build, prove, retries, joint sessions. Native only.
#pragma once
#include "device.h"
#ifndef HG
#define HG 2  // 8, 10, 128, 1,152 at full size
#define DEP 2
#define FIN 6
#define DLD 8
#endif
static u64 NONCE;
struct Blk {
  std::vector<Bu> tx;
  std::vector<Led::Mint> mt;
  std::vector<Xo> cb;
  Id hash;
};
struct Chn {
  std::vector<Led> S{Led()};
  std::vector<Blk> b;
  Led& L() { return S.back(); }
  u64 tip() const { return b.size() - 1; }
  const Led& at(u64 h) const { return S[h + 1]; }  // S[k] = state before block k
  const char* mine(std::vector<Bu> v = {}, std::vector<Led::Mint> m = {}, std::vector<Xo> c = {}) {
    Led n = L();
    n.mints = m;
    n.cbo = c;
    n.bh = HP_("work", n.bh, ++NONCE);
    if (auto e = blk(n, v)) return e;
    for (auto& u : v) u.strip();
    b.push_back({v, m, c, n.bh});
    S.push_back(std::move(n));
    return 0;
  }
  void pop(int k) {
    while (k--) b.pop_back(), S.pop_back();
  }
  bool has(u64 h, const Id& x) const { return h < b.size() && b[h].hash == x; }
  u64 dh(int back = 0) const { return (tip() - DEP) / HG * HG - back * HG; }
  static u64 dx(u64 h) { return (h + GAP + 1) / XG_ * XG_ - 1; }
};
// ---- scan
struct No {
  int ac;
  F rcm, bl, psi, cm, mk, a;
  u64 v, e0, ht, pos;
  Id tx;
  int k;
  u64 sh = ~0ULL;
  Id st = {};
  Str t;
  bool live(u64 h = ~1ULL) const { return sh > h; }
};  // k 0 In, 1 Own, 2 fee, 3 mint
struct Se {
  int ac;
  By adr;
  u64 v, ht;
  Id tx;
};
struct Tx {
  u64 ht, own = 0, unread = 0;
  bool ox = 0;
  std::vector<F> a;
  std::vector<Id> xo;
};
struct Wk {
  std::vector<Ac> a;
  std::vector<Zd> z;
  std::map<Id, u64> xk;
  Id hk;
};  // host keys: fvk, sak, transparent key hashes -> path, key of the derived session randomness
struct Ws {
  i64 h = -1;
  Id bh = {};
  std::vector<No> n;
  std::vector<Se> s;
  std::map<Id, Tx> tx;
  std::map<Id, std::pair<Xo, u64>> xu;
  std::map<Id, Id> xs;
  u64 bal(int ac = -1) const {
    u64 v = 0;
    for (auto& x : n)
      if (x.live() && (ac < 0 || x.ac == ac)) v += x.v;
    return v;
  }
};
enum {
  V_OWNHP,
  V_E0,
  V_FEECM,
  V_SENTPAD,
  V_ZBITS,
  V_HEDGEV,
  V_HEDGEZ,
  V_SKIP,
  V_PAID,
  V_TIE,
  V_TIEHEIR,
  V_TIEWAIT,
  V_NODEL,
  V_ASK,
  V_OWNONLY,
  V_ID,
  V_SEEN,
  V_DL,
  V_REWIND,
  V_H0,
  V_HELLOH,
  V_HELLODL,
  V_LABOWN,
  V_STOP,
  V_FIRST,
  V_ZOWN,
  V_UNREAD,
  V_N
};
static const char* VN_[V_N] = {"Own at hp",
                               "credit by (cm,e0)",
                               "cm_F recomputed",
                               "Sent pad",
                               "cm recomputed",
                               "V in r",
                               "z in r",
                               "skip pending",
                               "paid already",
                               "tie: inputs",
                               "tie: heirs",
                               "tie: wait",
                               "no delegate",
                               "prompt",
                               "Own alone is not own",
                               "id = mk",
                               "seen entries",
                               "no renewal past dl",
                               "cache named by block",
                               "block h0 in chain",
                               "Hello h0",
                               "Hello dl",
                               "label seats owned",
                               "Prove stops on a spent input",
                               "seen inputs first",
                               "idle seats own",
                               "prompt: unread"};
static u64 WDL;
static bool von(int c) { return !(WDL >> c & 1); }
static void credit(Ws& s, const Ac& a, No n) {
  if (!n.v) return;
  n.mk = H4_(G_MK, n.rcm + n.bl, a.nk, n.cm, fu(n.e0));
  for (auto& x : s.n)
    if (x.cm == n.cm && (x.e0 == n.e0 || !von(V_E0))) return;
  s.n.push_back(n);
}
static u64 B_(u64 i) { return i < 64 ? 1ULL << i : 0; }  // c>16: no own bits, never false ones
static void scantx(Wk& k, Ws& s, const Bu& u, u64 ht) {
  Id id = u.txid();
  u64 e = u.x >> LGE;
  int n = u.a.size(), c = n / 4;
  Tx t = {ht};
  t.a = u.a;
  for (auto& x : s.n)
    if (x.live() && e >= x.e0) {
      F f = nfof(x.mk, e);
      for (int i = 0; i < n - 1; i++)
        if (u.tg[2 * i] == f) x.sh = ht, x.st = id, t.own |= B_(i);
    }
  for (auto& x : u.X.i)
    if (s.xu.erase(x.prev)) t.ox = 1, s.xs[x.prev] = id;
  for (size_t i = 0; i < u.X.o.size(); i++) {
    t.xo.push_back(u.X.o[i].h);
    if (u.X.o[i].kind == 1 && k.xk.count(u.X.o[i].h)) s.xu[opt(id, i)] = {u.X.o[i], ht};
  }
  bool hit = 0;
  for (int j = 0; j < c; j++) {
    const u8* w = &u.memo[j * MEMO];
    u64 ho, hp, rd = 0;
    memcpy(&ho, w, 8);
    memcpy(&hp, w + 8, 8);
    for (size_t r = 0; r < k.a.size(); r++) {
      Ac& a = k.a[r];
      int p = 4 * j + 2;
      F cm = u.tg[2 * p], psi = u.tg[2 * p + 1];
      Id ad = lab(psi), mu = {};
      Dv d;
      auto open = [&](const Id& kk, u64 h, const F& pk, const F& cm, const F& psi, u64& v, F& rc) {
        v = hdr(kk, h, cm);
        rc = rcmk(kk, pk, v, psi);
        bool z = H4_(G_CM, rc, pk, fu(v), psi) == cm;
        return v <= MAXM && (z || !von(V_ZBITS));
      };
      bool ok = 1;
      if (DKID) {
        if (!a.i.key) a.i.key = dk_key(DKID, a.i.sd.data());
        ok = dk_dec(DKID, a.i.key, sgf, &a.i, w + 16, ad.data(), d.data(), mu.data());
      } else memcpy(&d, w + 16, 16);
      F bl = blof(a.i, d.data()), pk = H2_(G_PK, a.i.ow, bl), rc;
      u64 v;
      Id kk = notek(mu, ad, d, pk);
      bool in = open(kk, hp, pk, cm, psi, v, rc) && ok;
      if (in) {
        No x = {(int)r, rc, bl, psi, cm, F0, u.a[p], v, e, ht, (u64)p, id, 0};
        unmemo(x.t, w + 16 + CTL + OUTL, kk, ad, cm);
        credit(s, a, x);
        rd |= 1;
      }
      if (open(HP_("pq/own", a.chg, ad), hp, a.pk0, cm, psi, v, rc) && (von(V_OWNHP) || !ok)) {
        credit(s, a, {(int)r, rc, a.bl0, psi, cm, F0, u.a[p], v, e, ht, (u64)p, id, 1});
        rd |= 1;
        if (!von(V_OWNONLY)) t.own |= B_(p);
      }
      {
        By o = stream(HP_("pq/out", a.ovk, ad, cm, Id{}), OUTL);
        xr(o.data(), w + 16 + CTL, OUTL);
        F q;
        memcpy(&q, o.data(), 32);
        if (canon(&q, 1)) {
          q *= R2;
          mu = paymu(a.ovk, ad, o, {});
          if (DKID) dk_lab(DKID, mu.data(), w + 16, ad.data(), d.data());
          kk = notek(mu, ad, d, q);
          if (hdr(kk, hp, cm) <= MAXM && open(kk, hp, q, cm, psi, v, rc) && v) {
            bool z = !von(V_SENTPAD);
            for (int l = 0; l < n; l++)
              if (l % 4 < 2) z |= H2_(G_PAD, payth(a, u.a[l], p, {}), a.ak) == psi;
            if (z) s.s.push_back({(int)r, o, v, ht, id}), t.own |= B_(p), rd |= 1;
          }
        }
      }  // Sent (gated)
      p++;
      if (j < c - 1) {
        cm = u.tg[2 * p], psi = u.tg[2 * p + 1];
        if (open(HP_("pq/own", a.chg, lab(psi)), ho, a.pk0, cm, psi, v, rc)) {
          credit(s, a, {(int)r, rc, a.bl0, psi, cm, F0, u.a[p], v, e, ht, (u64)p, id, 1});
          rd |= 2;
          if (!von(V_OWNONLY)) t.own |= B_(p);
        }
      } else {
        kk = feek(a, u.a[p - 3]);
        v = hdr(kk, ho, u.a[p]);
        rc = feercm(kk, a, v);
        bool z = H4_(G_CM, rc, a.pk0, fu(v - u.fee), u.a[p]) == u.cmF;
        if (v <= MAXM && v >= u.fee && (z || !von(V_FEECM))) {
          credit(s, a, {(int)r, rc, a.bl0, u.a[p], u.cmF, F0, u.a[p], v - u.fee, e, ht, (u64)p, id, 2});
          rd |= 2;
          if (!von(V_OWNONLY)) t.own |= B_(p);
        }
      }
    }
    hit |= rd;
    t.unread |= (~rd & 1) * B_(4 * j + 2) | (~rd >> 1 & 1) * B_(4 * j + 3);
  }
  t.unread &= ~t.own;
  if (t.own || t.ox || hit) s.tx[id] = t;
}
static void scan(Wk& k, Ws& s, const Chn& C) {
  if (s.h >= 0 && !C.has(s.h, s.bh) && (von(V_REWIND) || s.h > (i64)C.tip())) s = Ws();
  for (u64 t = s.h + 1; t < C.b.size(); t++) {
    for (auto& u : C.b[t].tx) scantx(k, s, u, t);
    for (size_t i = 0; i < C.b[t].cb.size(); i++) {
      auto& x = C.b[t].cb[i];
      if (x.kind == 1 && k.xk.count(x.h)) s.xu[C.S[t].cbpt(i)] = {x, t};
    }
    for (size_t i = 0; i < C.b[t].mt.size(); i++) {
      auto& m = C.b[t].mt[i];
      for (size_t r = 0; r < k.a.size(); r++) {
        F bl = blof(k.a[r].i, m.d);
        if (H2_(G_PK, k.a[r].i.ow, bl) == m.pk) {
          Nt x = C.S[t].minted(m, i);
          credit(s, k.a[r], {(int)r, x.rcm, bl, x.psi, cmof(x), F0, F0, m.v, t >> LGE, t, i, {}, 3});
        }
      }
    }
  }
  s.h = C.tip();
  s.bh = C.b.back().hash;
}  // a stale cache is dropped whole
// ---- sessions
struct Seat {
  int ty = Y_DU, who = 0, ref = 0, lab = 0;
  const Ac* a = 0;
  No n;
  Ad ad;
  u64 v = 0, cap = 0;
  Str t;
  Id fs = {}, mu = {};
  bool com = 0;
  WOu raw;
};  // ty 9: raw output
struct Host;
struct Ses;
static bool stale(const Ses&);
struct Ses {
  const Host* H = 0;
  Plan P;
  std::vector<Seat> s;
  std::vector<Pd_> d;
  std::vector<u64> xp;
  u64 dl = 0, h = 0, com = 0, flo = 0;
  Id bh = {}, rq = {};
  bool nodel = 0;
  std::vector<Ap> ap;
  std::vector<std::vector<Zd>> z;
  std::vector<const au::Pol*> pol;
  u64 mask(int w) const {
    u64 m = 0;
    for (size_t i = 0; i < s.size(); i++) m |= (u64)(s[i].who == w) << i;
    return m;
  }
  void init() {
    int n = s.size();
    P.u.a.assign(n, F0);
    P.q.assign(n, WOp());
    P.src.assign(n, 0);
    P.who.assign(n, 0);
    P.sp.clear();
    P.e0.clear();
    P.ou.clear();
    P.got.assign(1, Held());
    P.u.memo.assign(n / 4 * MEMO, 0);
    d.assign(n, Pd_());
  }
  void seat(int i, const Id& r) {
    auto& x = s[i];
    auto& o = d[i];
    u8* w = &P.u.memo[i / 4 * MEMO];
    F th = PF_("pq/r.th", r, i), ak = x.a ? x.a->ak : F0;
    o.ty = x.ty;
    o.ref = x.ref;
    o.v = x.v;
    o.th = th;
    o.au = ak;
    P.who[i] = x.who;
    auto ou = [&](WOu y) {
      P.ou.push_back(y);
      P.src[i] = 99 + P.ou.size();
      P.q[i] = opO(y);
      o.id = P.q[i].x[1];
    };
    if (i % 4 > 1 && x.ty != Y_PAY) {
      By f = stream(HP_("pq/r.fill", r, i), MEMO);
      if (i % 4 == 3) memcpy(w, f.data(), 8);
      else {
        memcpy(w + 8, &f[8], MEMO - 8);
        if (DKID) dk_fill(DKID, HP_("pq/r.ct", r, i).data(), w + 16);
      }
    }
    if (x.ty == Y_SP) {
      P.sp.push_back({x.n.rcm, x.a->nk, ak, x.n.bl, fu(x.n.v), x.n.psi, th, fu(dl)});
      P.e0.push_back(x.n.e0);
      P.src[i] = P.sp.size() - 1;
      P.q[i] = opS(P.sp.back(), x.n.e0);
      o.id = P.q[i].x[1];
      o.v = x.n.v;
    } else if (x.ty == Y_DU) ou({ak, PF_("pq/r.rcm", r, i), PF_("pq/r.pk", r, i), F0, th});
    else if (x.ty == 9) ou(x.raw), o.th = x.raw.th;
    else if (x.ty == Y_PAY) {
      if (!x.com) th = payth(*x.a, P.u.a[x.lab], i, x.fs);
      o.psi = H2_(G_PAD, th, ak);
      o.th = th;
      o.mu = x.com ? paymu(r, lab(o.psi), x.ad.adr(), {}) : paymu(x.a->ovk, lab(o.psi), x.ad.adr(), x.fs);
      F rc;
      u8* y = &P.u.memo[i / 4 * MEMO];
      mkpay(y, x.ad, o.mu, x.v, x.t, o.psi, rc, x.com ? &r : &x.a->ovk, x.fs);
      ou({ak, rc, x.ad.pk, fu(x.v), th});
      o.ad = x.ad;
      o.t = x.t;
      o.fs = x.fs;
      o.lab = x.lab;
    } else if (x.ty == Y_OWN) {
      o.psi = H2_(G_PAD, th, ak);
      F rc;
      u8 h[8];
      mkown(h, *x.a, x.v, o.psi, rc);
      if (i % 4 > 1) memcpy(w + 8 * (i % 4 == 2), h, 8);
      ou({ak, rc, x.a->pk0, fu(x.v), th});
    } else {
      Id k = feek(*x.a, P.u.a[i - 3]);
      P.fe = {th, ak, feercm(k, *x.a, x.v), x.a->pk0, fu(x.cap), fu(x.v), F0, fu(dl)};
      P.src[i] = -1;
      P.q[i] = opF(P.fe);
      o.cap = x.cap;
      u64 h = hdr(k, x.v, aof(P.q[i]));
      memcpy(w, &h, 8);
    }
    P.u.a[i] = aof(P.q[i]);
  }
  void draft(const Id& r, int who = -1) {
    for (int g = 0; g < 2; g++)
      for (size_t i = 0; i < s.size(); i++)
        if ((who < 0 || s[i].who == who) && g == (s[i].ty == Y_PAY || s[i].ty == Y_FEE)) seat(i, r);
    P.com = fu(com);
    P.flo = fu(flo);
  }
  Req req(int w) const {
    Req q;
    q.z = z[w];
    q.mask = mask(w);
    q.com = com;
    q.flo = flo;
    q.dl = dl;
    q.vbal = P.u.vbal;
    q.a = P.u.a;
    q.X = P.u.X;
    q.xp = xp;
    q.sl.assign(P.u.memo.size(), 0);
    q.d.assign(s.size(), Pd_());
    for (size_t j = 0; j < s.size() / 4; j++) {
      const u8* y = &P.u.memo[j * MEMO];
      q.hv.push_back({half0(y), half1(y)});
      u64 m = (q.mask | com) >> 4 * j;
      int b = (m >> 3 & 1 && s[4 * j + 3].ty >= Y_PAY) | (m >> 2 & 1 && s[4 * j + 2].ty >= Y_PAY) << 1;
      q.wh.push_back(b);
      if (b & 1) memcpy(&q.sl[j * MEMO], y, 8);
      if (b & 2) memcpy(&q.sl[j * MEMO + 8], y + 8, MEMO - 8);
    }
    for (size_t i = 0; i < s.size(); i++)
      if ((q.mask | com) >> i & 1) q.d[i] = d[i];
    return q;
  }
  void take(const Ap& a) {
    ap.push_back(a);
    for (auto& x : a.x) P.u.X.i[x.first].pk = x.second.pk, P.u.X.i[x.first].sig = x.second.sig;
  }
};
// ---- provers. ideal(): the facts on the witnesses. prove(): the steps (mock or node)
static std::vector<const Sg*> quorum(const Ses& S, const F& ak, const F& msg, const au::Pol*& p) {
  std::vector<const Sg*> v;
  p = 0;
  for (auto x : S.pol)
    if (x->ak == ak) p = x;
  if (p)
    for (int i = 0; i < 16 && (int)v.size() < p->t; i++)
      for (auto& a : S.ap) {
        bool f = 0;
        for (auto& g : a.s)
          if (!f && g.kd == p->leaf[i] && g.kd != F0 && g.ak == ak && g.msg == msg) v.push_back(&g), f = 1;
        if (f) break;
      }
  return v;
}
static bool sigok(const Sg& g, const au::Pol& p) {
  static WSig w;
  if ((unsigned)g.idx >= 16 || g.kd != p.leaf[g.idx]) return 0;
  return p.ak == Hn(G_POL, {fu(ALG_P), fu(p.t), p.kr, p.uw})
             ? g.kd == au::kdof(g.pk->t1) && !au::sigwit(w, PA_, PB_, g.pk->t1, g.s, g.msg, p, g.idx)
             : g.kd == kdstock(*g.pk, g.tr) && verS(g.s, *g.pk, g.tr, g.msg, g.ak);
}
static bool inr(const F& x, u64 hi) {
  F c = can(x);
  return !(c.l[1] | c.l[2] | c.l[3]) && c.l[0] <= hi;
}
static const char* ideal(const Led& L, Ses& S) {
  Plan& P = S.P;
  int n = P.q.size();
  u64 e = P.u.x >> LGE;
  auto in = [&](const F& y, u64 j) {
    for (int t = L.find(y); t >= 0; t = L.find(y, t + 1))
      if (L.tk[t].e == j) return 1;
    return 0;
  };
  auto due = [&](const F& dl) { return BRANCH != LISTED || inr(dl - fu(P.u.x), 2 * EL - 1); };  // others keep no deadline
  F sum = F0;
  std::map<int, F> val;
  for (int i = 0; i < n; i++) {
    int s = P.src[i];
    WOp q = s < 0 ? opF(P.fe) : s < 100 ? opS(P.sp[s], P.e0[s]) : opO(P.ou[s - 100]);
    if (aof(q) != P.u.a[i] || (s < 0) != (i == n - 1) || !inr(q.x[3], MAXM)) return "fact: shape";
    if (s < 0) {
      auto& f = P.fe;
      if (!due(f.dl) || !inr(f.cap - f.fee, MAXM) || !inr(f.w - f.cap, MAXM)) return "fact: fee";
    } else if (s < 100) {
      auto& w = P.sp[s];
      if (!due(w.dl) || e < P.e0[s]) return "fact: dl";
      if (!in(cmof({w.rcm, pkof_(w.ak, w.nk, w.bl), w.v, w.psi}), P.e0[s])) return "fact: inc";
      for (u64 j = P.e0[s]; j + 2 <= e; j++)
        if (j >= L.Tj.size() || in(nfof(q.x[1], j), j)) return "fact: exc";
    }
    const au::Pol* p;
    auto v = quorum(S, q.x[2], P.msg(P.who[i]), p);
    if (!p || (int)v.size() < p->t) return "fact: authority";
    for (auto g : v) {
      if (IDSIG) {
        if (!ISG.count(HP_("sig", g->kd, g->msg, g->ak))) return "fact: sig";
      } else if (!sigok(*g, *p)) return "fact: sig";
    }
    F y = s >= 0 && s < 100 ? q.x[3] : -q.x[3];
    sum += y;
    val[P.who[i]] += y;
  }
  if (sum != fi(P.u.vbal)) return "fact: balance";
  if (val.size() > 1 && S.flo)
    for (auto& x : val)
      if (P.mask(x.first) != P.com && !inr(x.second + (P.who[n - 1] == x.first ? P.flo - F1 : F0), ~0ULL))
        return "fact: floor";
  return 0;
}
static O* oks(const char* l, Ses& S, int w, Sw** last = 0) {
  Plan& P = S.P;
  F msg = P.msg(w);
  std::vector<F> aks;
  for (size_t i = 0; i < P.q.size(); i++)
    if (P.who[i] == w && std::find(aks.begin(), aks.end(), P.q[i].x[2]) == aks.end()) aks.push_back(P.q[i].x[2]);
  O* c = 0;
  for (auto& ak : aks) {
    const au::Pol* p;
    auto v = quorum(S, ak, msg, p);
    if (!p || (int)v.size() < p->t) throw Err{"no quorum"};
    for (int j = 0; j < p->t; j++) {
      Sw& q = S_(S_SIG);
      double t = now();
      if (auto e = au::sigwit(wv<WSig>(q), PA_, PB_, v[j]->pk->t1, v[j]->s, msg, *p, v[j]->idx, j ? p->t - j : 0,
                              j ? v[j - 1]->idx + 1 : 0))
        throw Err{e};
      F r = rnd();
      au::blind(PA_, (u8*)&r);
      TSUM += now() - t;
      q.pa = PA_;
      q.pb = PB_;
      if (last && ak == aks.back() && j == p->t - 1) {
        *last = &q;
        return c;
      }
      P.head(wv<WSJ>(q).p, w);
      c = go(l, q, 0, c);
    }
  }
  return c;
}
static O* (*syncf)(const char*, const Led&, F, F, u64, u64) = synced;
static O* prove(const char* l, const Led& L, Ses& S, const std::vector<Es>* ed = 0) {
  Plan& P = S.P;
  u64 e = P.u.x >> LGE;
  O* n[64] = {};
  for (size_t i = 0; i < P.sp.size(); i++)
    if (P.e0[i] + 2 <= e) {
      auto& s = P.sp[i];
      double t = TSUM;
      n[i] = syncf(0, L, cmof({s.rcm, pkof_(s.ak, s.nk, s.bl), s.v, s.psi}), mkof(s, P.e0[i]), P.e0[i], e - 1);
      TSUM = t;
    }
  int k = *std::max_element(P.who.begin(), P.who.end());
  OANC = L.anc;
  O* o;
  if (k) {
    O *s = 0, *a = 0;
    for (int w = 0; w <= k; w++)
      if (S.mask(w)) {
        O* y = part(l, P, w, oks(l, S, w), 0, 8, ed ? (*ed)[2 * w] : Es(), ed ? (*ed)[2 * w + 1] : Es());
        a = a ? pmerge(l, a, y, ed && w < k) : y;
        O* z = 0;
        y = acts(l, L, P, n, w, P.who.back() == w, &z, 1);
        y = flush(l, y, z, 0, L.anc);
        s = s ? merge(l, s, y) : y;
      }
    o = pclose(l, P, a, s, 1);
  } else if (P.q.size() > SJN) {
    FGN = 0;
    O *z = 0, *y = acts(l, L, P, n, -1, 1, &z, 1);
    y = flush(l, y, z, 0, L.anc);
    o = join(l, P, y, oks(l, S, 0), 1);
    FGN = 1;
  } else {
    O* a = acts(l, L, P, n);
    Sw* pp;
    O* prev = oks(l, S, 0, &pp);
    Sw& p = *pp;
    auto& w = wv<WSJ>(p);
    w.jn = F1;
    joinw(w.p, P, a);
    static F s[8192];
    std::vector<F> r;
    P.u.roots(r);
    w.f.dl = w.x = fu(P.u.x);
    if (OL >= 0) w.o = P.ou[OL], w.fo = w.p.fl[3] = F1, OL = -1;
    w.f = P.fe, w.ff = w.p.fl[4] = F1;
    expect(r, s);
    p.s3 = s;
    o = go(l ? "wallet: Sig+Join + release" : 0, p, a, prev, 1);
  }
  OANC = F0;
  return o;
}
static int PMODE;     // 0 ideal facts, 1 steps, 2 both (must agree)
static u64 NXC, NXD;  // step runs, and those whose verdict differs from the ideal facts
static const char* version(const Chn& C, Ses& S, u64 h, u64 x, u64 fee, Bu& o, const std::vector<Es>* ed = 0) {
  S.P.fill(x, fee);
  const Led& L = C.at(h);
  const char *e = PMODE != 1 ? ideal(L, S) : 0, *g = 0;
  if (PMODE) {
    Fr _;
    try {
      O* s = prove(0, L, S, ed);
      o = stamped(S.P.u, s, {}, 1);
    } catch (Err& r) {
      g = r.e;
      OANC = F0;
      FGN = 1;
      LEFT = 0;
      OL = -1;
    }
    NXC++;
    if (PMODE == 2 && !e != !g) NXD++, printf("DIFF ideal %s steps %s\n", e ? e : "ok", g ? g : "ok");
    return g ? g : e;
  }
  o = S.P.u;
  o.state = 1;
  o.anc = L.anc;
  o.proof.assign(2, 0);
  return e;
}
static const char* Prove(const Chn& C, Ses& S, Bu& o, int bump = 0, const std::vector<Es>* ed = 0) {
  u64 h = C.dh(), x = C.dx(h), c = S.s.size();
  if (von(V_H0) && !C.has(S.h, S.bh)) return "build again: block h left";
  if (stale(S)) return "superseded";
  if (von(V_H0) && h < S.h) return "wait: h";
  if (von(V_STOP))
    for (auto& y : S.P.u.X.i)
      if (!C.S.back().ut.count(y.prev)) return "input spent";
  if (von(V_STOP))
    for (size_t i = 0; i < S.P.sp.size(); i++)
      for (u64 j = S.P.e0[i]; j <= (C.tip() + GAP) >> LGE; j++)
        if (C.S.back().find(nfof(mkof(S.P.sp[i], S.P.e0[i]), j)) >= 0) return "input spent";
  if (x > S.dl) {
    if (von(V_DL)) return "build again: dl";
    x = (S.dl + 1) / XG_ * XG_ - 1;
  }
  return version(C, S, h, x, std::min(c * BMIN * ((1 << bump) - 1), lo64(S.P.fe.cap)), o, ed);
}
// ---- Build and the retry rules
struct En {
  Id rq;
  F aF;
  Id tx;
  std::vector<F> a;
  std::vector<std::pair<F, u64>> in;
  std::vector<Id> xi;
  std::vector<By> to;
  u64 dl, h, xg = 0;
  bool seen = 0;
  std::vector<F> pa;
};
struct Pay {
  Ad ad;
  u64 v;
  Str t;
  bool keep = 1;
};
struct Rq {
  std::vector<int> ac = {0};
  std::vector<Pay> p;
  std::vector<Xo> xo;
  bool xin = 0, named = 0, waive = 0, lng = 0;
  Id rq = {};
};
struct Host {
  Wk* k;
  Ws s;
  std::vector<En> log;
};
static By xb(const Id& h) { return By(h.begin(), h.end()); }
static No* held(Host& H, const std::pair<F, u64>& c) {
  for (auto& x : H.s.n)
    if (x.cm == c.first && x.e0 == c.second) return &x;
  return 0;
}
static bool logged(Host& H, const F& a, const Id* t = 0) {
  for (auto& e : H.log)
    if (!e.seen && (!t || *t == e.tx))
      for (auto& x : e.a)
        if (x == a) return 1;
  return 0;
}
static bool exec(Host& H, const En& e) { return H.s.tx.count(e.tx); }
static bool dead(Host& H, const En& e, i64 h) {
  if (h < 0) return 0;
  if (e.dl <= (u64)h) return 1;
  for (auto& c : e.in)
    if (auto n = held(H, c))
      if (n->sh <= (u64)h) return 1;
  return 0;
}
static void heirs(Host& H, const En& e, std::vector<No*>& o) {
  std::vector<Id> q;
  for (auto& c : e.in)
    if (auto n = held(H, c))
      if (!n->live()) q.push_back(n->st);
  for (auto& x : e.xi)
    if (H.s.xs.count(x)) q.push_back(H.s.xs[x]);
  std::set<Id> v;
  while (q.size()) {
    Id t = q.back();
    q.pop_back();
    if (!v.insert(t).second) continue;
    auto& T_ = H.s.tx[t];
    for (auto& n : H.s.n)
      if (n.tx == t && n.k < 3 &&
          (logged(H, n.a, &t) || (n.k == 2 && (T_.own & B_(n.pos - 3) || logged(H, T_.a[n.pos - 3], &t))) ||
           (!von(V_OWNONLY) && n.k))) {
        if (n.live()) o.push_back(&n);
        else q.push_back(n.st);
      }
  }
}
static void seen(Host& H, const Bu& u) {
  if (!von(V_SEEN)) return;
  Ws s = H.s;
  Id id = u.txid();
  s.tx.erase(id);
  size_t z = s.s.size();
  scantx(*H.k, s, u, ~2ULL);
  auto t = s.tx.find(id);
  if (t == s.tx.end() || !(t->second.own || t->second.ox)) return;
  for (auto& e : H.log)
    if (!e.seen && e.tx == id) return;
  Id r = HP_("pq/sid", H.k->a[0].vr, id);
  for (auto& e : H.log)
    if (e.rq == r) {
      e.xg = std::max(e.xg, u.x);
      return;
    }
  En e = {r, u.a.back(), id};
  for (int i = 0; i < u.n(); i++)
    if (t->second.own & B_(i)) e.a.push_back(u.a[i]);
  for (auto& n : s.n)
    if (n.st == id) e.in.push_back({n.cm, n.e0});
  for (auto& x : u.X.i)
    if (H.s.xu.count(x.prev)) e.xi.push_back(x.prev);
  for (; z < s.s.size(); z++) e.to.push_back(s.s[z].adr);
  for (auto& x : u.X.o) e.to.push_back(xb(x.h));
  e.dl = u.x + 2 * EL - 1;
  e.h = u.x > 2 * EL + GAP ? u.x - 2 * EL - GAP : 0;
  e.xg = u.x;
  e.seen = 1;
  H.log.push_back(e);
}
static void seenblk(Host& H, const Chn& C) {
  if (von(V_SEEN))
    for (auto& t : H.s.tx)
      if ((t.second.own || t.second.ox) && t.second.ht + FIN >= C.tip()) {
        bool f = 0;
        for (auto& e : H.log) f |= e.tx == t.first;
        if (!f)
          for (auto& u : C.b[t.second.ht].tx)
            if (u.txid() == t.first) {
              En e = {HP_("pq/sid", H.k->a[0].vr, t.first), u.a.back(), t.first};
              for (int i = 0; i < u.n(); i++)
                if (t.second.own & B_(i)) e.a.push_back(u.a[i]);
              for (auto& n : H.s.n)
                if (n.st == e.tx) e.in.push_back({n.cm, n.e0});
              for (auto& x : H.s.xs)
                if (x.second == e.tx) e.xi.push_back(x.first);
              for (auto& s : H.s.s)
                if (s.tx == e.tx) e.to.push_back(s.adr);
              for (auto& x : u.X.o) e.to.push_back(xb(x.h));
              e.dl = u.x + 2 * EL - 1;
              e.h = u.x > 2 * EL + GAP ? u.x - 2 * EL - GAP : 0;
              e.xg = u.x;
              e.seen = 1;
              H.log.push_back(e);
            }
      }
}
static bool stale(const Ses& S) {
  const En* l = 0;
  if (S.H)
    for (auto& e : S.H->log)
      if (!e.seen && e.rq == S.rq) l = &e;
  return l && l->tx != S.P.u.txid();
}
static const char* logit(Host& H, const Chn& C, const Ses& S, int w, const std::vector<std::pair<F, u64>>* claim = 0) {
  En e = {S.rq, S.P.u.a.back(), S.P.u.txid()};
  size_t j = 0;
  for (size_t i = 0; i < S.s.size(); i++)
    if (S.s[i].who == w) {
      e.a.push_back(S.P.u.a[i]);
      if (S.d[i].ty == Y_SP) {
        e.in.push_back(claim ? (*claim)[j++] : std::make_pair(S.s[i].n.cm, S.s[i].n.e0));
        auto n = held(H, e.in.back());
        if (!n || !n->live()) return "log: input";
        if (von(V_ID) && n->mk != S.d[i].id) return VN_[V_ID];
      }
      if (S.d[i].ty == Y_PAY) e.to.push_back(S.d[i].ad.adr()), e.pa.push_back(S.P.u.a[i]);
    } else if (S.com >> i & 1) e.to.push_back(S.d[i].ad.adr()), e.pa.push_back(S.P.u.a[i]);
  if (S.s.back().who == w) {
    for (auto& x : S.P.u.X.i) e.xi.push_back(x.prev);
    for (auto& x : S.P.u.X.o) e.to.push_back(xb(x.h));
  }
  if (S.h > C.tip() || S.dl < C.dx(S.h) || S.dl >= C.dx(S.h) + 2 * EL) return "log: dl";
  e.dl = S.dl;
  e.h = S.h;
  H.log.push_back(e);
  return 0;
}
// retry rules and input choice: fills in, xi; need(n inputs) = value wanted
template <class G>
static const char* select(Host& H, const Chn& C, const Rq& q, u64 h, G need, std::vector<No*>& in, std::vector<Xi>& xi,
                          bool& nodel) {
  auto inac = [&](No* n) { return std::count(q.ac.begin(), q.ac.end(), n->ac); };
  auto add = [&](No* n) {
    if (!std::count(in.begin(), in.end(), n)) in.push_back(n);
  };
  std::vector<En*> nm;
  u64 lh = h;
  if (q.named)
    for (auto& e : H.log)
      if (e.rq == q.rq) nm.push_back(&e), lh = std::min(lh, e.h);
  for (auto e : nm)
    if (von(V_PAID)) {
      if (exec(H, *e)) return "paid already";
      for (auto& t : H.s.tx)
        for (auto& a : e->pa)
          if (std::count(t.second.a.begin(), t.second.a.end(), a)) return "paid already";
    }
  for (auto e : nm) {
    bool any = 0;
    if (von(V_TIE)) {
      for (auto& c : e->in)
        if (auto n = held(H, c))
          if (n->live() && inac(n) && n->ht <= h) add(n), any = 1;
      for (auto& x : e->xi)
        if (H.s.xu.count(x)) {
          any = 1;
          bool f = 0;
          for (auto& y : xi) f |= y.prev == x;
          if (!f) xi.push_back({x, H.s.xu[x].first});
        }
    }
    if (!any && von(V_TIEHEIR)) {
      std::vector<No*> v;
      heirs(H, *e, v);
      for (auto n : v)
        if (inac(n)) {
          if (n->ht > h) return "tie: wait for heir";
          add(n);
          break;
        }
    }
  }
  auto pend = [&](En& e) { return !exec(H, e) && !dead(H, e, h); };
  auto skip = [&](No& n) {
    if (von(V_SKIP))
      for (auto& e : H.log)
        if (pend(e) && (!e.seen || (C.tip() < e.xg && !q.waive)))
          for (auto& c : e.in)
            if (c.first == n.cm && c.second == n.e0) return 1;
    return 0;
  };
  if (q.xin)
    for (auto& x : H.s.xu) {
      bool f = 0;
      for (auto& y : xi) f |= y.prev == x.first;
      if (von(V_SKIP))
        for (auto& e : H.log)
          if (pend(e))
            for (auto& y : e.xi) f |= y == x.first;
      if (!f && xi.size() < 2) xi.push_back({x.first, x.second.first});
    }
  if (von(V_FIRST))
    for (auto& e : H.log)
      if (e.seen && pend(e))
        for (auto& c : e.in)
          if (auto n = held(H, c))
            if (n->live() && n->ht <= h && inac(n) && !skip(*n) && in.size() < 8) {
              add(n);
              break;
            }
  for (;;) {
    u64 s = 0;
    for (auto n : in) s += n->v;
    for (auto& x : xi) s += x.o.v;
    if (s && s >= need(in.size())) break;
    No* b = 0;
    for (auto& n : H.s.n)
      if (n.live() && n.ht <= h && inac(&n) && n.v > BMIN && !std::count(in.begin(), in.end(), &n) && !skip(n) &&
          (!b || n.v > b->v))
        b = &n;
    if (!b || in.size() > 11) return "funds";
    in.push_back(b);
  }
  auto tied = [&](En& e) {
    for (auto n : in)
      for (auto& c : e.in)
        if (c.first == n->cm && c.second == n->e0) return 1;
    for (auto& x : xi)
      for (auto& y : e.xi)
        if (x.prev == y) return 1;
    std::vector<No*> v;
    heirs(H, e, v);
    for (auto n : v)
      if (std::count(in.begin(), in.end(), n)) return 1;
    return 0;
  };
  nodel = 0;
  for (auto e : nm)
    if (!tied(*e)) {
      if (von(V_TIEWAIT) && pend(*e)) return "tie: wait";
      if (von(V_NODEL) && !dead(H, *e, (i64)h - FIN)) nodel = 1;
    }
  if (von(V_ASK) && !q.waive) {
    std::vector<By> to;
    for (auto& p : q.p) to.push_back(p.ad.adr());
    for (auto& x : q.xo) to.push_back(xb(x.h));
    for (auto e : nm) to.insert(to.end(), e->to.begin(), e->to.end());
    i64 lo = std::min<i64>((i64)h - GAP - DLD, lh);
    for (auto& e : H.log)
      if (pend(e) && !tied(e)) {
        if (e.seen) return "prompt: seen";
        for (auto& a : e.to)
          if (std::count(to.begin(), to.end(), a)) return "prompt: pending";
      }
    for (auto& e : H.log)
      if (!e.seen && exec(H, e) && e.dl > h)
        for (auto& a : e.to)
          if (std::count(to.begin(), to.end(), a)) return "prompt: paid";
    for (auto& x : H.s.s)
      if ((i64)x.ht > lo && std::count(to.begin(), to.end(), x.adr)) return "prompt: paid";
    for (auto& t : H.s.tx)
      if ((i64)t.second.ht > lo && (t.second.own || t.second.ox))
        for (auto& x : t.second.xo)
          if (std::count(to.begin(), to.end(), xb(x))) return "prompt: paid";
    if (nm.size() && von(V_UNREAD))
      for (auto& t : H.s.tx)
        if (t.second.ht > lh && (t.second.own || t.second.ox) && t.second.unread) return "prompt: unread";
  }
  return 0;
}
static u64 rung(u64 w, u64 c) {
  u64 f = 4 * c * BMIN;
  return w >= 3 * f ? 3 * f : w >= f ? f : 0;
}
static Id hedge(const Id& z, const Id& hk, const By& V) {
  return HP_("pq/hedge", von(V_HEDGEZ) ? z : Id{}, hk, von(V_HEDGEV) ? HP_("pq/V", V) : Id{});
}
template <class T>
static void shuf(std::vector<T>& v, const Id& r, int t) {
  for (size_t i = v.size(); i > 1; i--) std::swap(v[i - 1], v[lo8(HP_("pq/r.ord", r, t, i)) % i]);
}
static const char* Build(Host& H, const Chn& C, const Rq& q, const Id& z, Ses& S) {
  scan(*H.k, H.s, C);
  seenblk(H, C);
  S = Ses();
  S.H = &H;
  S.h = C.dh();
  S.bh = C.b[S.h].hash;
  S.dl = C.dx(S.h) + (q.lng || H.k->z[q.ac[0]].kind ? DLD : XG_);
  u64 out = 0, p = q.p.size(), o = q.ac.size() - 1;
  for (auto& x : q.p) {
    if (!x.ad.payable() || x.t.size() > 510) return "payable";
    out += x.v;
  }
  for (auto& x : q.xo) out += x.v;
  auto cn = [&](u64 s) { return std::max({p, (p + o + 2) / 2, (s + p + o + 4) / 4}); };
  std::vector<No*> in;
  auto& X = S.P.u.X;
  if (auto e = select(H, C, q, S.h, [&](u64 s) { return out + 4 * cn(s) * BMIN; }, in, X.i, S.nodel)) return e;
  if (X.i.size() && H.k->z[q.ac[0]].kind) return "X under shared";
  u64 c = cn(in.size()), cap = 0, ia[8] = {}, tot = 0;
  X.o = q.xo;
  for (auto& x : X.i) S.xp.push_back(H.k->xk[x.o.h]), ia[0] += x.o.v, tot += x.o.v;
  S.P.u.vbal = 4 * c * BMIN - X.net();
  By V;
  pp(V, BRANCH), pp(V, DKID), pp(V, S.bh), pp(V, S.dl), pp(V, c), pp(V, EL), pp(V, GAP), pp(V, X.eff()),
      pp(V, q.named ? q.rq : Id{}), pp(V, S.nodel);
  for (int a : q.ac) pp(V, H.k->a[a].acc);
  for (auto n : in) pp(V, n->cm), pp(V, n->e0);
  for (auto& x : q.p) pp(V, x.ad.fp()), pp(V, x.v), pp(V, x.t), pp(V, x.keep);
  Id r = hedge(z, H.k->hk, V);
  S.rq = q.named ? q.rq : HP_("pq/r.rq", r);
  auto rf = [&](int a) { return int(std::find(q.ac.begin(), q.ac.end(), a) - q.ac.begin()); };
  for (auto n : in) ia[rf(n->ac)] += n->v, tot += n->v;
  u64 chg = tot - out - 4 * c * BMIN, w = o ? std::min(chg, ia[0]) : chg;
  chg -= w;
  cap = rung(w, c);
  S.s.resize(4 * c);
  for (auto& x : S.s) x.a = &H.k->a[q.ac[0]];
  std::vector<int> lb, hp, fr;
  for (u64 j = 0; j < c; j++) lb.push_back(4 * j), lb.push_back(4 * j + 1), hp.push_back(4 * j + 2);
  shuf(lb, r, 0);
  shuf(hp, r, 1);
  for (auto& y : q.p) {
    auto& x = S.s[hp.back()];
    x.ty = Y_PAY;
    x.ad = y.ad;
    x.v = y.v;
    x.t = y.t;
    x.lab = lb[lo8(HP_("pq/r.lab", r, hp.back())) % lb.size()];
    if (!y.keep) x.fs = HP_("pq/r.fs", r, hp.back());
    hp.pop_back();
  }
  fr = hp;
  for (u64 j = 0; j + 1 < c; j++) fr.push_back(4 * j + 3);
  shuf(fr, r, 2);
  for (u64 a = 1; a <= o; a++) {
    auto& x = S.s[fr.back()];
    fr.pop_back();
    x.a = &H.k->a[q.ac[a]];
    x.ref = a;
    x.v = std::min(chg, ia[a]);
    chg -= x.v;
    x.ty = x.v ? Y_OWN : Y_DU;
  }
  if (chg) return "layout";
  fr.insert(fr.end(), lb.begin(), lb.end());
  for (auto n : in) {
    auto& x = S.s[fr.back()];
    fr.pop_back();
    x.ty = Y_SP;
    x.n = *n;
    x.a = &H.k->a[n->ac];
    x.ref = rf(n->ac);
  }
  if (von(V_ZOWN))
    for (u64 i = 0; i < 4 * c; i++)
      if (i % 4 > 1 && S.s[i].ty == Y_DU)
        S.s[i].ty = Y_OWN; /* idle seats: own outputs of value 0, so Scan reads them */
  auto& f = S.s.back();
  f.ty = Y_FEE;
  f.v = w;
  f.cap = cap;
  S.z.resize(1);
  for (int a : q.ac) S.z[0].push_back(H.k->z[a]), S.pol.push_back(&H.k->a[a].p);
  S.init();
  S.draft(r);
  return logit(H, C, S, 0);
}
// ---- joint session: party p owns cell p; com (one payment of total T, throw-away key, made by party 0) sits at 2; the
// last party holds the fee slot
struct Lay {
  int k;
  std::vector<int> own;
  std::vector<u64> sh;
  Pay com;
  u64 h0, dl, flo, cap;
  i64 vbal;
  Id bh;
};
static const char* Hello(Host& H, const Chn& C, const Lay& y, int p, const Rq& q, Ses& S) {
  int n = y.own.size();
  if (!n || n % 4 || n != (int)S.s.size() || p < 0 || p >= (int)y.sh.size() || p >= (int)S.z.size()) return "layout";
  if (von(V_HELLOH) && ((y.h0 != C.dh() && y.h0 != C.dh(1)) || !C.has(y.h0, y.bh))) return VN_[V_HELLOH];
  if (von(V_HELLODL) && y.dl != C.dx(y.h0) + DLD) return VN_[V_HELLODL];
  if (von(V_LABOWN) && y.own[n - 1] != y.own[n - 4]) return VN_[V_LABOWN];
  scan(*H.k, H.s, C);
  seenblk(H, C);
  bool U = y.own[n - 1] == p;
  std::vector<No*> in;
  std::vector<Xi> xi;
  bool nodel;
  if (auto e = select(H, C, q, von(V_HELLOH) ? C.dh(1) : y.h0, [&](u64) { return y.sh[p]; }, in, xi, nodel)) return e;
  u64 t = 0;
  for (auto x : in) t += x->v;
  t -= y.sh[p];
  S.nodel |= nodel;
  const Ac* a = &H.k->a[q.ac[0]];
  for (int i = 0; i < n; i++)
    if (y.own[i] == p) {
      auto& x = S.s[i];
      x.who = p;
      x.a = a;
      if (i == n - 1) x.ty = Y_FEE, x.v = t, x.cap = rung(t, n / 4), t = 0;
      else if (i % 4 == 3 && t && !U) x.ty = Y_OWN, x.v = t, t = 0;
      else if (in.size()) x.ty = Y_SP, x.n = *in.back(), in.pop_back();
      else if (i % 4 > 1 && von(V_ZOWN)) x.ty = Y_OWN;
    }
  if (t || in.size()) return "layout";
  S.z[p] = {H.k->z[q.ac[0]]};
  S.pol.push_back(&a->p);
  return 0;
}
// pair keys: session KEM = the branch's DK under a one-session key
struct Pty {
  Id r0, n, dr;
  By ek;
  std::vector<By> ct;
  std::vector<Id> mu;
};
static int skid() { return DKID ? DKID : 2; }
static void sg0(void*, const u8*, u8* o) { memset(o, 0, 32); }
static const u8 Z32[32] = {};
static void hello2(Pty& y, Host& H, const Ses& S, By V, int p, const Id& z) {
  pp(V, p), pp(V, S.rq), pp(V, S.nodel);
  for (auto& s : S.s)
    if (s.who == p && s.a) pp(V, s.a->acc), pp(V, s.ty), pp(V, s.v), pp(V, s.cap), pp(V, s.ty == Y_SP ? s.n.mk : F0);
  y.r0 = hedge(z, H.k->hk, V);
  y.n = HP_("pq/j.n", y.r0);
  y.ek.resize(dk_ek(skid()));
  dk_addr(skid(), HP_("pq/j.kg", y.r0).data(), Z32, Z32, y.ek.data());
}
static Id drof(const Pty& y, const Ses& S, int p, int k) {
  By b;
  for (size_t i = 0; i < S.s.size(); i++)
    if (S.s[i].who % k == p) {
      pp(b, S.P.u.a[i]);
      if (i % 4 > 1) pp(b, (i % 4 == 2 ? half1 : half0)(&S.P.u.memo[i / 4 * MEMO]));
    }
  for (auto& c : y.ct) pp(b, c);
  return HP_("pq/j.dr", b);
}
static void draft2(std::vector<Pty>& v, const Ses& S, const Id& sid, int p) {
  int k = v.size();
  auto& y = v[p];
  for (int q = 0; q < k; q++) {
    Id m = HP_("pq/j.enc", y.r0, sid, q);
    dk_canon(skid(), m.data());
    By c(dk_ct(skid()));
    dk_enc(skid(), Z32, Z32, v[q].ek.data(), m.data(), HP_("pq/j.ad", sid, p, q).data(), c.data());
    y.ct.push_back(c);
    y.mu.push_back(m);
  }
  y.dr = drof(y, S, p, k);
}
static const char* gate(std::vector<Pty>& v, const Ses& S, const Id& sid, int p, const Chn& C, std::vector<Es>& ed) {
  int k = v.size();
  if (!C.has(S.h, S.bh)) return "h0";
  for (auto& y : v)
    if ((int)y.ct.size() != k || y.ct[p].size() != dk_ct(skid())) return "gate: ciphertexts";
  if (drof(v[p], S, p, k) != v[p].dr) return "gate: draft";
  for (size_t i = 0; i < S.s.size(); i++)
    if (S.s[i].who == p) {
      const au::Pol* o;
      if ((int)quorum(S, S.s[i].a->ak, S.P.msg(p), o).size() < o->t) return "gate: signatures";
    }
  By b;
  pp(b, sid);
  for (int q = 0; q < k; q++) pp(b, drof(v[q], S, q, k));
  pp(b, S.P.u.X.eff());
  Id ctx = HP_("pq/j.ctx", b), sd = HP_("pq/j.kg", v[p].r0);
  void* key = dk_key(skid(), sd.data());
  for (int q = 0; q < k; q++)
    if (q != p) {
      Id m;
      u8 d[16];
      if (!dk_dec(skid(), key, sg0, 0, v[q].ct[p].data(), HP_("pq/j.ad", sid, q, p).data(), d, m.data()))
        m = HP_("pq/j.rej", sd, v[q].ct[p]);
      Id x[2];
      for (int l = 0; l < 2; l++) {
        x[l] = HP_("pq/j.k", v[p].mu[q], ctx, p, q, l);
        xr(x[l].data(), HP_("pq/j.k", m, ctx, q, p, l).data(), 32);
      }
      int t = 2 * ((q - p + k) % k);
      ed[2 * p + !(t < k || (t == k && p < q))].push_back({id2f(x[0]), id2f(x[1])});
    }
  dk_free(skid(), key);
  return 0;
}
// the four sends on the steps: parts (com merged into its maker's), {b}, then facts
static O* jprove(const Chn& C, Ses& S, const std::vector<Es>& ed) {
  Plan& P = S.P;
  int k = S.z.size() - 1;
  O *a = 0, *s;
  for (int p = 0; p < k; p++) {
    TSUM = 0;
    O* y = p ? part("co-payer: Part + release", P, p, oks("wallet: Sig", S, p), 1, 8, ed[2 * p], ed[2 * p + 1])
             : pmerge("maker: PMerge + release", part("w", P, 0, oks("wallet: Sig", S, 0)),
                      part("w", P, k, oks("wallet: Sig", S, k)), 1, ed[0], ed[1], 1);
    rec(p ? "JOINT part, 2-of-3 party" : "JOINT part, maker of com", TSUM);
    y = recv(0, *y);
    a = a ? pmerge(0, a, y, p < k - 1) : y;
  }
  s = recv(0, *pclose(0, P, a, 0, 1));
  static F e[8192];
  expect({P.u.broot()}, e);
  if (HD(*s)[1] != F0 || memcmp(e, ST(*s), sizeof e)) throw Err{"{b} does not verify"};
  u64 h = C.dh();
  if (h < S.h || C.dx(h) > S.dl || !C.has(S.h, S.bh)) throw Err{"release"};
  P.fill(C.dx(h), 0);
  const Led& L = C.at(h);
  Plan Q = P;
  for (auto& w : Q.who) w %= k;
  OANC = L.anc;
  for (int p = 0; p < k; p++) {
    TSUM = 0;
    O *z = 0, *y = acts("w", L, Q, 0, p, p == k - 1, &z, 1);
    FGN = 0;
    y = flush("co-payer: Flush + release", y, z, 1, L.anc);
    FGN = 1;
    rec("JOINT facts, a party", TSUM);
    s = merge(0, s, recv(0, *y), p == k - 1);
  }
  OANC = F0;
  return s;
}
