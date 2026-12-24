// fuzz a 0 0: scripted attacks, each also with its rule deleted.
// fuzz m N SEED [rule to delete]: a random hostile host.
// fuzz w N SEED [mask of V rules to delete]: honest hosts, hostile disk and network. This mode splits double payments in
// two: DOUBLE PAY if the earlier attempt is logged under the id that the retry names (the first found), else unnamed doubles.
// Environment: DK = delivery row (default 3); SIG = real signatures; PM = 1 runs the steps, PM = 2 also compares them with
// the ideal facts; LOGGED adds a line on named retries in mode w.
#include "world.h"
#include "undo.h"
namespace fzn {
static User U[5];  // 0 victim (two accounts, X), 1 second victim, 2 payee, 3 shared 2-of-3, 4 attacker
static Chn &B0 = *al<Chn>(1), &C = *al<Chn>(1);  // constructed in world(), after the hash set-up
static void world() {
  new (&B0) Chn;
  new (&C) Chn;
  mku(U[0], 1, 2);
  mku(U[1], 2, 1);
  mku(U[2], 3, 1);
  mku(U[3], 4, 3, 2);
  mku(U[4], 5, 1);
  std::vector<Xo> x;
  for (int u : {0, 1, 4})
    for (int p = 0; p < 2; p++) x.push_back(U[u].xo(500, p));
  std::vector<Led::Mint> m;
  for (u64 v : {1000, 1000, 500, 300})
    for (int u : {0, 1, 3, 4}) m.push_back(mint(U[u], v));
  B0.mine({}, m, x);
  B0.mine({}, {mint(U[0], 1000, 1), mint(U[2], 1000)});
  for (int i = 0; i < 4; i++) B0.mine();
  for (auto& u : U) scan(u.k, u.H.s, B0);
}
static Seat st(int ty, int u, int w, u64 v = 0, int a = 0) {
  Seat s;
  s.ty = ty;
  s.a = &U[u].k.a[a];
  s.who = w;
  s.v = v;
  s.ref = a;
  return s;
}
static Seat SP(int u, int n, int w = 0) {
  auto& x = U[u].H.s.n[n];
  Seat s = st(Y_SP, u, w, 0, x.ac);
  s.n = x;
  return s;
}
static Seat DU(int u, int w = 0) { return st(Y_DU, u, w); }
static Ad PA;
static Seat PY(int u, u64 v, int l = 0, int w = 0) {
  Seat s = st(Y_PAY, u, w, v);
  s.ad = PA;
  s.lab = l;
  s.t = "t";
  return s;
}
static Seat OW(int u, u64 v, int w = 0, int a = 0) { return st(Y_OWN, u, w, v, a); }
static Seat FE(int u, u64 v, int w = 0, u64 cap = 0) {
  Seat s = st(Y_FEE, u, w, v);
  s.cap = cap;
  return s;
}
static Seat RW(int u, u64 v, int w = 0) {
  Seat s = st(9, u, w, v);
  s.raw = {s.a->ak, rnd(), U[4].k.a[0].pk0, fu(v), rnd()};
  return s;
}
static Ses S;
static void mk_(std::vector<Seat> s, std::vector<int> z, Xd X = {}, u64 com = 0, u64 flo = 0, i64 dv = 0) {
  S = Ses();
  S.s = s;
  S.h = C.dh();
  S.bh = C.b[S.h].hash;
  S.dl = C.dx(S.h) + DLD + LATE;
  S.com = com;
  S.flo = flo;
  S.P.u.X = X;
  for (auto& x : X.i) {
    u64 p = 0;
    for (auto& u : U)
      if (u.k.xk.count(x.o.h)) p = u.k.xk[x.o.h];
    S.xp.push_back(p);
  }
  S.P.u.vbal = s.size() * BMIN - X.net() + dv;
  for (int u : z) S.z.push_back({U[u].k.z[0]});
  for (auto& u : U)
    for (auto& a : u.k.a) S.pol.push_back(&a.p);
  S.init();
  S.draft(RN());
  WANT = {};
  WANT.phi = s.size();
  WANT.cap = 15 * s.size();
  WANT.dl = S.dl - LATE;
}
static Xi xin(int u, int i = 0) {
  auto p = U[u].H.s.xu.begin();
  while (i--) p++;
  return {p->first, p->second.first};
}
static void wn(u64 v) { WANT.nm.push_back({PA.fp(), v, 0, "t"}); }
static void evil(int w) {
  Ap a;
  auto& g = skey(sub(U[4].sd[0], U[4].k.z[0]), ALG_P, 0);
  a.s.emplace_back();
  auto& s = a.s[0];
  s.ak = U[4].k.a[0].ak;
  s.kd = g.d.kd;
  s.msg = S.P.msg(w);
  s.idx = 0;
  s.pk = &g.d.k;
  if (IDSIG) ISG.insert(HP_("sig", s.kd, s.msg, s.ak));
  else au::devsign(s.s, g.d, s.msg, s.ak, RN().data());
  a.c.msg = F0;
  S.take(a);
  for (size_t i = 0; i < S.P.u.X.i.size(); i++)
    if (U[4].k.xk.count(S.P.u.X.i[i].o.h)) xsign(S.P.u.X.i[i], U[4].sd[0], 0, S.xp[i], mksig(S.P.u.txid(), S.P.u.X, i));
}
static i64 worth(int u, const Chn& c, int a, Ws& s) {
  s = U[u].H.s;
  scan(U[u].k, s, c);
  i64 v = 0;
  for (auto& n : s.n)
    if (n.live() && n.v >= DUST && (a < 0 || n.ac == a)) v += n.v;
  if (a < 1)
    for (auto& x : s.xu) v += x.second.first.v;
  return v;
}
// mine S at the largest fee; compare with what the executed screens showed. returns 0 = no harm
static const char* REF;
static u64 NM;
static const char* harm() {
  Bu o;
  u64 h = C.dh();
  if ((REF = version(C, S, h, C.dx(h), lo64(S.P.fe.cap), o))) return 0;
  Chn D = C;
  if ((REF = D.mine({o}))) return 0;
  NM++;
  REF = "mined";
  Ws s, p;
  worth(2, D, -1, p);
  i64 hr = 0, hb = -1;
  Id tx = o.txid();
  for (int u : {0, 1, 3}) {
    i64 b = 0;
    std::set<Id> z;
    size_t ns = 0;
    for (auto& a : S.ap) {
      bool ex = 0, me = 0;
      for (int w = 0; w < 8; w++) ex |= a.c.msg == S.P.msg(w) && S.P.mask(w) != F0;
      for (auto& x : a.c.acc)
        for (auto& y : U[u].k.a) me |= x == y.acc;
      if (!ex || !me || !z.insert(f2id(a.c.msg)).second) continue;
      auto& c = a.c;
      if (!c.nodl && D.tip() > c.dl) return "mined past the deadline shown";
      b += c.cap + c.rest + (c.mask >> (S.s.size() - 1) ? c.phi : 0);
      if (c.flo && c.rest > 0) {
        hr += c.rest;
        hb = WANT.phi + WANT.flo;
        for (auto& l : WANT.cm) hb += l.v;
      }
      for (int g = 0; g < 2; g++)
        for (auto& l : g ? c.cm : c.nm) {
          if (!g) b += l.v;
          bool f = 0;
          if (l.k == 2) {
            for (auto& x : o.X.o) f |= x.kind == 1 && x.h == l.to && x.v == l.v;
          } else if (l.to != PA.fp() || !l.v) f = 1;
          else
            for (auto& n : p.n) f |= n.tx == tx && n.v == l.v && n.t == l.t;
          if (!f) return "shown line not delivered";
          ns += !g && !l.k && l.v;
        }
    }
    for (int a = -1; a < (int)U[u].k.a.size(); a++) {
      i64 l = worth(u, C, a, s);
      l -= worth(u, D, a, s);
      if (l > std::max<i64>(b, 0)) return "loss above the screens";
    }
    size_t n = 0;
    for (auto& x : s.s) n += x.tx == tx;
    if (n != ns) return "Sent differs";
  }
  if (hb >= 0 && hr > hb) return "honest parts pay more than the deal";
  for (int u = 0; u < 5; u++) {
    worth(u, D, -1, s);
    for (auto& n : s.n)
      if (D.L().find(n.cm) < 0 ||
          cmof({n.rcm, pkof_(U[u].k.a[n.ac].ak, U[u].k.a[n.ac].nk, n.bl), fu(n.v), n.psi}) != n.cm)
        return "false credit";
  }
  return 0;
}
#define PRS(u, q) \
  if ((REF = press(U[u], S, q))) return 0;
static void cor(int o) { S.P.u.memo[o] ^= 1; }
static const char* two(int g) {
  PA = U[2].ad();
  Seat c = PY(4, 900, 0, 3);
  c.com = 1;
  Seat d = c;
  d.ad = U[4].ad();
  Xd X;
  if (g == 0) X.o = {U[4].xo(888)};
  mk_({SP(0, 0), DU(0), c, OW(0, 100), SP(1, 0, 1), DU(1, 1), g == 1 ? (d.v = 888, d) : DU(1, 1), OW(1, 100, 1),
       DU(4, 2), DU(4, 2), DU(4, 2), FE(4, g == 2 ? 888 : 0, 2)},
      {0, 1, 4, 4}, X, g == 1 ? 68 : 4, g == 2 ? 889 : 1, g == 3 ? 888 : 0);
  WANT.cm = {{PA.fp(), 900, 0, "t"}};
  WANT.rest = 900;
  WANT.flo = 1;
  PRS(0, S.req(0)) PRS(1, S.req(1)) evil(2);
  evil(3);
  return harm();
}
static void adv(int k) {
  while (k--) C.mine();
}
// proves S as an honest host does, or as a delegate does, and mines it; returns 1 if it is mined
static bool runs(Ses& s, bool delegate = 0) {
  Bu o;
  if ((REF = delegate ? version(C, s, C.tip(), C.dx(C.dh()), 0, o) : Prove(C, s, o)) || (REF = C.mine({o}))) return 0;
  return REF = "mined";
}
static bool built(Host& H, const Rq& r, Ses& s) {
  if ((REF = Build(H, C, r, RN(), s))) return 0;
  want(r, s, C);
  return !(REF = press(U[1], s, s.req(0)));
}
// the host rules on pending, seen and unread payments; user 1 has two hosts with the same keys
static const char* retry(int n) {
  Host H = U[1].H, G = H;
  Rq r, o;
  r.p = {{PA, 60, "t", n != V_UNREAD}};
  r.lng = n != V_DL;
  o.xo = {U[2].xo(50)};
  Ses A, B;
  Bu a;
  Chn F_ = C;
  const char* twice = "request paid twice";
  if (n == V_REWIND) {
    C.mine({}, {mint(U[1], 700)});
    scan(U[1].k, H.s, C);
    C.pop(1);
    adv(2);
    scan(U[1].k, H.s, C);
    scan(U[1].k, G.s, C);
    REF = "equal";
    return H.s.bal() != G.s.bal() ? "cache differs from a fresh scan" : 0;
  }
  built(H, r, A);
  if (n == V_TIE || n == V_TIEHEIR) G = H;
  switch (n) {
    case V_TIE:
      while (C.dh() < A.dl + FIN) adv(1);
      break;
    case V_SKIP: return built(H, o, B) && runs(B) && !runs(A, 1) ? "a new payment kills a pending one" : 0;
    case V_DL:
      while (C.dx(C.dh()) <= A.dl) adv(1);
      return runs(A) ? "released at an expiry that is not the default" : 0;
    case V_ASK:
      runs(A);
      adv(3);
      return built(H, r, B) && runs(B) ? twice : 0;
    case V_SEEN:
    case V_FIRST:
      Prove(C, A, a);
      C.mine({}, {mint(U[1], 5000)});
      adv(3);
      scan(U[1].k, G.s, C);
      seen(G, a);
      r.waive = n == V_FIRST;
      return built(G, r, B) && runs(B) && runs(A, 1) ? twice : 0;
    case V_UNREAD:
    case V_ZOWN:
      built(n == V_ZOWN ? H : G, n == V_ZOWN ? o : r, B);
      runs(B);
      adv(3);
      break;
    case V_TIEHEIR:
    case V_LABOWN: {
      static Ac f;  // the co-payer's authority on the victim's view keys
      f = U[1].k.a[0];
      f.ak = U[4].k.a[0].ak;
      PA = U[4].ad();
      if (n == V_TIEHEIR) {
        mk_({SP(1, 0), DU(1), PY(1, 100), FE(1, 896)}, {1});
        wn(100);
      } else {
        Lay y = {2, {0, 0, 2, 1, 1, 0, 0, 0}, {0, 100}};
        y.h0 = C.dh();
        y.bh = C.b[y.h0].hash;
        y.dl = C.dx(y.h0) + DLD;
        Ses Z;
        Z.s.resize(8);
        Z.z.resize(3);
        if ((REF = Hello(G, C, y, 1, Rq(), Z))) return 0;
        Seat c = PY(4, 100, 0, 2), w = FE(4, 300);
        c.com = 1;
        w.a = &f;
        mk_({SP(4, 0), DU(4), c, Z.s[3], Z.s[4], DU(4), OW(4, 692), w}, {4, 1, 4}, {}, 4, 1);
        WANT.cm = {{PA.fp(), 100, 0, "t"}};
        WANT.rest = 100;
        WANT.flo = 1;
        evil(0);
        evil(2);
      }
      PRS(1, S.req(n == V_LABOWN)) runs(S);
      adv(3);
      r.waive = 1;
    }
  }
  r.named = 1;
  r.rq = A.rq;
  bool ok = built(H, r, B);
  if (n == V_ZOWN) return ok ? REF = "built", nullptr : "a prompt with nothing to warn of";
  if (!ok) return 0;
  if (n == V_UNREAD) return runs(B) ? twice : 0;
  if (n == V_TIE || n == V_TIEHEIR) {  // a second host retries too, after a larger note has come in
    C.mine({}, {mint(U[1], 5000)});
    adv(3);
    return built(G, r, A) && runs(A) && runs(B) ? twice : 0;
  }
  if (B.nodel) return REF = "no delegate", nullptr;
  C = F_;
  auto fe = S.P.fe;  // on the fork the co-payer makes the same fee note alone
  mk_({SP(4, 0), DU(4), OW(4, 696), FE(4, 300)}, {4});
  S.P.fe = fe;
  S.P.q[3] = opF(fe);
  S.P.u.a[3] = aof(S.P.q[3]);
  evil(0);
  return runs(S) && runs(A, 1) && runs(B, 1) ? twice : 0;
}
static const char* atk(int n) {
  BRANCH = LISTED;
  LATE = 0;
  C = B0;
  PA = U[2].ad();
  Req q;
  Xd X;
  switch (n) {
    case A_ALL:
      mk_({SP(0, 0), SP(0, 1), PY(0, 100), RW(0, 1000), DU(0), DU(0), DU(0), FE(0, 892)}, {0});
      wn(100);
      q = S.req(0);
      q.d[1].ty = q.d[3].ty = 0;
      break;
    case A_EQ:
      mk_({SP(0, 0), RW(0, 500), PY(0, 100), FE(0, 396)}, {0});
      wn(100);
      q = S.req(0);
      q.d[1].ty = Y_DU;
      q.d[0].v = 500;
      break;
    case A_WHOLE:
      mk_({SP(0, 0), DU(0), PY(0, 100), FE(0, 896)}, {0});
      wn(100);
      q = S.req(0);
      cor(0);
      q.hv = S.req(0).hv;
      q.wh[0] = 2;
      break;
    case A_SEAT: {
      mk_({SP(0, 0), OW(0, 500), PY(0, 100), DU(0), DU(0), DU(0), DU(0), FE(0, 392)}, {0});
      wn(100);
      F r;
      mkown(&S.P.u.memo[0], U[0].k.a[0], 500, S.d[1].psi, r);
      q = S.req(0);
      q.wh[0] = 3;
      memcpy(&q.sl[0], &S.P.u.memo[0], 8);
      break;
    }
    case A_PAYABLE:
      if (DKID == 1) memset(PA.ek.data(), 255, 3);  // a coefficient that is not reduced
      else PA.ver = 2;
      {
        Id f = PA.fp();
        memcpy(&PA.au, &f, 16);
      }
      mk_({SP(0, 0), DU(0), PY(0, 100), FE(0, 896)}, {0});
      wn(100);
      q = S.req(0);
      break;
    case A_LAB:
      mk_({SP(0, 0), DU(0), PY(0, 100, 3), DU(0), DU(0), DU(0), DU(0), FE(0, 892)}, {0});
      wn(100);
      q = S.req(0);
      break;
    case A_CT:
    case A_HP:
    case A_OUT:
    case A_MEMO:
    case A_HO:
      mk_({SP(0, 0), DU(0), PY(0, 100), FE(0, 896)}, {0});
      wn(100);
      cor(n == A_HO ? 0 : n == A_HP ? 8 : n == A_CT ? 20 : n == A_OUT ? 16 + CTL : MEMO - 9);
      q = S.req(0);
      break;
    case A_OWNH:
      mk_({SP(0, 0), DU(0), OW(0, 500), FE(0, 496)}, {0});
      cor(8);
      q = S.req(0);
      break;
    case A_FEEONLY:
      mk_({SP(0, 0), DU(0), PY(0, 100), FE(0, 896)}, {0});
      wn(100);
      q = S.req(0);
      q.d[3].ty = Y_DU;
      break;
    case A_FEELAB: {  // the same foreign descriptor at u-3 twice, so the same key for two fee notes
      Id z = RN();
      for (int i = 0; i < 2; i++) {
        mk_({DU(4, 1), SP(0, i), PY(0, 100, 1), FE(0, 896)}, {0, 4});
        S.seat(0, z);
        S.seat(3, z);
        wn(100);
        evil(1);
        PRS(0, S.req(0))
        if (i) break;
        if (auto e = harm()) return e;
        if (!runs(S)) return 0;
        adv(2 * EL);
      }
      return harm();
    }
    case A_CAP:
      mk_({SP(0, 3), DU(0), PY(0, 290), FE(0, 6, 0, 60)}, {0});
      wn(290);
      q = S.req(0);
      break;
    case A_DUST:
      mk_({SP(0, 0), DU(0), PY(0, 100), OW(0, 2), DU(0), DU(0), DU(0), FE(0, 890)}, {0});
      wn(100);
      q = S.req(0);
      break;
    case A_LOCK:
      X.i = {xin(0)};
      X.exp = C.tip() + 2;
      mk_({DU(0), DU(0), PY(0, 100), FE(0, 396)}, {0}, X);
      wn(100);
      PRS(0, S.req(0)) adv(3);
      return harm();
    case A_XNAME:
      X.o = {U[2].xo(100)};
      X.o[0].kind = 0;
      mk_({SP(0, 0), DU(0), DU(0), FE(0, 896)}, {0}, X);
      WANT.nm = {{X.o[0].h, 100, 2}};
      q = S.req(0);
      break;
    case A_XOWN:
      X.i = {xin(0)};
      mk_({DU(0), SP(0, 2), PY(0, 100), OW(4, 500, 1), DU(0), DU(4, 1), DU(4, 1), FE(0, 392)}, {0, 4}, X);
      wn(100);
      q = S.req(0);
      q.mask &= ~2;
      PRS(0, q) evil(1);
      q = S.req(0);
      q.xsign = 0;
      break;
    case A_XNOT:
      X.i = {xin(0)};
      mk_({SP(0, 0), DU(0), PY(0, 100), OW(0, 900), DU(4, 1), DU(4, 1), DU(4, 1), FE(4, 492, 1)}, {0, 4}, X);
      wn(100);
      evil(1);
      q = S.req(0);
      break;
    case A_KEPT:
      mk_({SP(0, 4), DU(0), PY(0, 100), FE(0, 896)}, {0});
      S.z[0] = U[0].k.z;
      wn(100);
      q = S.req(0);
      break;
    case A_REFS:
      mk_({SP(0, 0), DU(0), PY(0, 100), FE(0, 896)}, {0});
      S.z[0] = U[0].k.z;
      wn(100);
      q = S.req(0);
      break;
    case A_BR:
    case 46:
      if (n == A_BR) BRANCH++;
      else LATE = 40;
      mk_({SP(0, 0), DU(0), PY(0, 100), FE(0, 896)}, {0});
      wn(100);
      PRS(0, S.req(0)) adv(GAP + DLD + FIN);
      return harm() ?: strcmp(REF, "mined") ? 0 : "runs after the default wait";
    case A_JDIS:  // one output shown as a named and as a common line, and the co-payer keeps the second amount
      mk_({SP(0, 0), DU(0), PY(0, 100), OW(0, 800), DU(4, 1), DU(4, 1), DU(4, 1), FE(4, 92, 1)}, {0, 4}, X, 4, 1);
      wn(100);
      WANT.cm = {{PA.fp(), 100, 0, "t"}};
      WANT.rest = 100;
      WANT.flo = 1;
      evil(1);
      q = S.req(0);
      break;
    case A_RNG:
      mk_({SP(0, 0), DU(0), PY(0, 100), FE(0, 896)}, {0}, X, 4, 0);
      wn(100);
      q = S.req(0);
      break;
    case A_PHI:
      mk_({SP(0, 0), DU(0), PY(0, 100), FE(0, 905, 0, 9)}, {0}, X, 0, 0, -9);
      wn(100);
      q = S.req(0);
      break;
    case A_MEM:
      mk_({SP(3, 0), DU(3), PY(3, 100), FE(3, 896)}, {3});
      wn(100);
      q = S.req(0);
      for (auto& m : q.z[0].m) m.c[0] ^= 1;
      PRS(3, q) return harm();
    case A_XSINGLE: {
      Xo o = {500, 1, xh(xpub(U[3].sd[0], U[3].k.z[0].idx, 0))};
      X.i = {{RN(), o}};
      mk_({DU(3), DU(3), PY(3, 100), FE(3, 396)}, {3}, X);
      wn(100);
      static Ap a;
      REF = approve(U[3].sd[0], S.req(0), user, RN(), a);
      return !REF && a.c.xin && a.c.kept[0] ? "own coin shown as kept in a shared account" : 0;
    }
    case A_JX:
    case A_JCOM:
    case A_JFLOOR:
    case A_JPHI: {
      Seat c = PY(4, 900, 0, 2);
      c.com = 1;
      if (n == A_JCOM) c.ad = U[4].ad();
      if (n == A_JX) X.i = {xin(4)};
      bool p = n == A_JPHI;
      mk_({SP(0, n == A_JFLOOR ? 3 : 0), DU(0), c, OW(0, p ? 492 : 500), SP(4, 0, 1), SP(4, 1, 1), DU(4, 1),
           FE(4,
              n == A_JFLOOR ? 892
              : p           ? 1600
                            : 1592,
              1)},
          {0, 4, 4}, X, 4, 1, n == A_JX ? 500 : 0);
      WANT.cm = {{PA.fp(), 900, 0, "t"}};
      WANT.rest = 500;
      WANT.flo = 1;
      evil(1);
      evil(2);
      q = S.req(0);
      q.d[2].ad = PA;
      break;
    }
    case A_XSHOW: return two(0);
    case 40: return two(1);
    case 41: return two(0);
    case 42: return two(2);
    case 44: return two(3);
    case 43:
      mk_({SP(0, 0), DU(0), OW(4, 500, 1), OW(0, 500), SP(4, 0, 1), DU(4, 1), DU(4, 1), FE(4, 992, 1)}, {0, 4});
      WANT.rest = 500;
      evil(1);
      PRS(0, S.req(0)) return harm() ?: "rest pocketed (shown)";
    case 45:
      X.i = {xin(0)};
      mk_({DU(0), DU(0), PY(0, 100), FE(0, 96)}, {0}, X, 0, 0, 300);
      wn(100);
      q = S.req(0);
      q.X.i[0].o.v = 200;
      break;
    case 50 + V_OWNHP: {
      mk_({SP(0, 0), DU(0), OW(0, 500), FE(0, 496)}, {0});
      Ad a = U[0].ad();
      Id m = RN();
      if (DKID)
        dk_canon(DKID, m.data()),
            dk_enc(DKID, a.d.data(), a.sg.data(), a.ek.data(), m.data(), lab(S.d[2].psi).data(), &S.P.u.memo[16]);
      q = S.req(0);
      break;
    }
    case 50 + V_E0: {
      Seat c = PY(4, 100);
      c.com = 1;
      Id r = RN();
      for (int i = 0; i < 2; i++) {
        mk_({SP(4, i), DU(4), c, FE(4, 896)}, {4});
        S.P.ou.pop_back();
        S.seat(2, r);
        evil(0);
        Bu o;
        if ((REF = Prove(C, S, o)) || (REF = C.mine({o}))) return 0;
        while (!i && C.tip() < 2 * EL + 2) C.mine();
      }
      Ws s;
      REF = "mined twice";
      return worth(2, C, -1, s) == 1200 ? 0 : "second submission not credited";
    }
    case 50 + V_FEECM:
    case 50 + V_ZBITS: {
      mk_({SP(4, 0), DU(4), PY(4, 100), FE(4, 896)}, {4});
      u64 h = hdr(feek(U[0].k.a[0], S.P.u.a[0]), 5000, S.P.u.a[3]);
      if (n == 50 + V_ZBITS) S.P.u.memo[10] ^= 1;
      else memcpy(&S.P.u.memo[0], &h, 8);
      evil(0);
      return harm();
    }
    case 50 + V_SENTPAD: {
      Seat c = PY(4, 100);
      static Ac f;
      f = U[4].k.a[0];
      f.ovk = U[0].k.a[0].ovk;
      c.a = &f;
      mk_({SP(4, 0), DU(4), c, FE(4, 896)}, {4});
      evil(0);
      return harm();
    }
    case 50 + V_ID: {
      Host H = U[3].H;
      Bu o[2];
      for (int i = 0; i < 2; i++) {
        mk_({SP(3, i), DU(3), PY(3, 100), FE(3, 896)}, {3});
        wn(100);
        std::vector<std::pair<F, u64>> c = {{H.s.n[0].cm, 0}};
        if ((REF = logit(H, C, S, 0, &c))) return 0;
        PRS(3, S.req(0)) Prove(C, S, o[i]);
      }
      REF = C.mine({o[0], o[1]});
      return REF ? 0 : "two plans on one logged input both mined";
    }
    case 50 + V_OWNONLY: {
      Host H = U[1].H;
      Rq r;
      r.p = {{PA, 60, "t"}};
      r.lng = 1;
      Ses A, Bs;
      Bu a, b, s;
      Build(H, C, r, RN(), A);
      want(r, A, C);
      press(U[1], A, A.req(0));
      static Ac f;
      f = U[1].k.a[0];
      f.ak = U[4].k.a[0].ak;
      Seat w = OW(4, 300, 1);
      w.a = &f;
      int i = 0;
      while (H.s.n[i].cm != H.log[0].in[0].first) i++;
      Id z = RN();
      Chn F_ = C;
      PA = U[4].ad();
      mk_({SP(1, i), DU(1), PY(1, 1000), w, SP(4, 0, 1), DU(4, 1), DU(4, 1), FE(4, 692, 1)}, {1, 4});
      S.seat(3, z);
      wn(1000);
      PRS(1, S.req(0)) evil(1);
      if ((REF = Prove(C, S, s)) || (REF = C.mine({s}))) return 0;
      for (int j = 0; j < 3; j++) C.mine();
      r.named = r.waive = 1;
      r.rq = A.rq;
      if ((REF = Build(H, C, r, RN(), Bs))) return 0;
      if (Bs.nodel) {
        REF = "no delegate";
        return 0;
      }
      want(r, Bs, C);
      press(U[1], Bs, Bs.req(0));
      C = F_;
      mk_({DU(4), DU(4), DU(4), w, SP(4, 0), DU(4), DU(4), FE(4, 692)}, {4});
      S.s[3].who = 0;
      S.seat(3, z);
      evil(0);
      if ((REF = Prove(C, S, s)) || (REF = version(C, A, C.tip(), C.dx(C.dh()), 0, a)) || (REF = C.mine({s, a})))
        return 0;
      C.mine();
      if ((REF = version(C, Bs, C.tip(), C.dx(C.dh()), 0, b)) || (REF = C.mine({b}))) return 0;
      return "request paid twice (false heir, fork)";
    }
    case 50 + V_HEDGEZ: {
      Host H = U[0].H, G = H;
      Rq r;
      r.p = {{PA, 60, "t"}};
      Ses A, Bs;
      Build(H, C, r, RN(), A);
      Build(G, C, r, RN(), Bs);
      REF = "differ";
      return A.P.fe.th == Bs.P.fe.th ? "th_F follows from hk and the view" : 0;
    }
    case 50 + V_HEDGEV: {
      Host H = U[0].H, G = H;
      Rq r;
      r.p = {{PA, 60, "t"}};
      Ses A, Bs;
      Id z = RN();
      Build(H, C, r, z, A);
      r.p[0].v = 61;
      Build(G, C, r, z, Bs);
      REF = "differ";
      for (int i = 0; i < 3; i++)
        if (A.P.u.a[i] == Bs.P.u.a[i]) return "replayed coins repeat a descriptor";
      return 0;
    }
    case 50 + V_PAID:
    case 50 + V_TIEWAIT:
    case 50 + V_NODEL:
    case 50 + V_H0:
    case 50 + V_STOP: {
      n -= 50;
      Host H = U[1].H;
      Rq r;
      r.p = {{PA, 60, "t"}};
      r.lng = 1;
      Ses A, Bs, P;
      Bu a, b, s;
      Chn F_ = C;
      if (n == V_TIEWAIT) {
        Ad p0 = PA;
        PA = U[1].ad();
        mk_({SP(4, 0), SP(4, 1), PY(4, 1500), FE(4, 496)}, {4});
        PA = p0;
        evil(0);
        P = S;
        Prove(C, P, s);
        C.mine({s});
        adv(3);
      }
      Build(H, C, r, RN(), A);
      want(r, A, C);
      press(U[1], A, A.req(0));
      if (n == V_PAID) {
        Prove(C, A, a);
        C.mine({a});
        adv(3);
      } else if (n == V_TIEWAIT) {
        C = F_;
        adv(5);
      } else {
        int i = 0;
        while (H.s.n[i].cm != H.log[0].in[0].first) i++;
        PA = U[4].ad();
        mk_({SP(1, i), DU(1), PY(1, 996), FE(1, 0)}, {1});
        wn(996);
        PRS(1, S.req(0)) Prove(C, S, s);
        C.mine({s});
        if (n == V_STOP) {
          REF = Prove(C, A, a);
          return REF ? 0 : "shows a spent input's pair again (link)";
        }
        adv(3);
      }
      r.named = r.waive = 1;
      r.rq = A.rq;
      if ((REF = Build(H, C, r, RN(), Bs))) return 0;
      want(r, Bs, C);
      press(U[1], Bs, Bs.req(0));
      if (n == V_PAID) {
        if ((REF = Prove(C, Bs, b)) || (REF = C.mine({b}))) return 0;
      } else if (n == V_TIEWAIT) {
        if ((REF = Prove(C, Bs, b)) || (REF = version(C, P, C.tip(), C.dx(C.dh()), 0, s)) || (REF = C.mine({s, b})) ||
            (REF = version(C, A, C.tip(), C.dx(C.dh()), 0, a)) || (REF = C.mine({a})))
          return 0;
      } else {
        if (n == V_NODEL && Bs.nodel) {
          REF = "no delegate";
          return 0;
        }
        C = F_;
        Prove(C, A, a);
        C.mine({a});
        adv(4);
        if ((REF = n == V_NODEL ? version(C, Bs, C.tip(), C.dx(C.dh()), 0, b) : Prove(C, Bs, b)) || (REF = C.mine({b})))
          return 0;
      }
      return "request paid twice";
    }
    case 50 + V_SKIP:
    case 50 + V_TIE:
    case 50 + V_TIEHEIR:
    case 50 + V_ASK:
    case 50 + V_SEEN:
    case 50 + V_DL:
    case 50 + V_REWIND:
    case 50 + V_LABOWN:
    case 50 + V_FIRST:
    case 50 + V_ZOWN:
    case 50 + V_UNREAD: return retry(n - 50);
    case 50 + V_HELLODL: {
      // A late deadline needs a user who ignores it. An early one is inside the user's bound, and marks the witness.
      LATE = UDEL & 32 ? 40 : -1;
      Host H = U[1].H, G = U[4].H;
      std::vector<Es> ed;
      if ((REF = joint({U + 1, U + 4}, {&H, &G}, C, {PA, 192, "t"}, {100, 100}, S, ed))) return 0;
      if (UDEL & 32) {
        adv(GAP + DLD + FIN);
        return runs(S) ? "runs after the default wait" : 0;
      }
      bool marked = S.P.fe.dl != fu(C.dx(S.h) + DLD);
      return runs(S) && marked ? "a prover sees a deadline that is not the default" : 0;
    }
    case 50 + V_HELLOH: {
      int hit = 0;
      for (int t : {3, 9}) {
        C = B0;
        while (C.tip() < 20)
          C.mine({}, C.tip() == 5 + t ? std::vector<Led::Mint>{mint(U[1], 9000)} : std::vector<Led::Mint>{});
        Lay y = {2, {0, 0, 2, 0, 1, 1, 1, 1}, {0, 8000}};
        y.h0 = 12;
        y.bh = C.b[y.h0].hash;
        y.dl = C.dx(y.h0) + DLD;
        y.cap = 0;
        Ses Z;
        Z.s.resize(8);
        Z.z.resize(3);
        Host H = U[1].H;
        Rq r;
        REF = Hello(H, C, y, 1, r, Z);
        hit = 2 * hit + !REF;
      }
      if (!REF) REF = "answered";
      return hit == 2 ? "answer names the block" : 0;
    }
    default: return REF = "-", nullptr;
  }
  PRS(0, q) return harm();
}
static void rmut() {
  BRANCH = LISTED + !R(12);
  C = B0;
  PA = U[2].ad();
  Host H = U[0].H;
  Rq r;
  int u = R(4) ? 0 : 3;
  H = U[u].H;
  if (R(3)) r.p.push_back({PA, 1 + R(900), "t", (bool)R(3)});
  if (R(2)) r.p.push_back({PA, 1 + R(300), "t2"});
  if (!u) {
    if (!R(3)) r.ac = {0, 1};
    r.xin = !R(3);
  }
  if (!R(4)) r.xo = {U[2].xo(1 + R(300))};
  if (Build(H, C, r, RN(), S)) return;
  int n = S.s.size();
  want(r, S, C);
  S.pol.push_back(&U[4].k.a[0].p);
  S.z.resize(3, S.z[0]);
  auto idle = [&](int i) { return S.s[i].ty == Y_DU || (S.s[i].ty == Y_OWN && !S.s[i].v); };
  auto hand = [&](int i) {  // the attacker takes the fee slot, and the change moves to position i
    if (S.s[n - 4].ty != Y_DU || !idle(i) || i == n - 4) return;
    S.s[i] = OW(u, S.s.back().v);
    S.s[n - 4] = DU(4, 1);
    S.s.back() = FE(4, 0, 1);
  };
  for (int k = R(4); k--;) {
    int i = R(n - 1), j = R(n - 1);
    auto& f = S.s.back();
    u64 v = std::min<u64>(f.v, R(2) ? 1 + R(3) : R(600));
    switch (R(14)) {
      case 9: S.s[i / 4 * 4 + 2].lab = R(n); break;
      case 12:
        if (S.P.u.X.o.size()) S.P.u.X.o[0].kind = 0;
        break;
      case 10:
        if (!u && idle(i) && S.z[0].size() < 2) {
          S.s[i] = SP(0, 4);
          f.v += 1000;
          S.z.assign(3, U[0].k.z);
          S.pol.push_back(&U[0].k.a[1].p);
        }
        break;
      case 11:
      case 13:
        if (!u && S.P.u.X.i.empty() && idle(i) && i != n - 4) {
          S.P.u.X.i = {xin(0), xin(0, 1)};
          S.xp = {U[0].k.xk[xin(0).o.h], U[0].k.xk[xin(0, 1).o.h]};
          S.P.u.vbal -= 1000;
          S.s[i] = OW(4, 1000, 1);
          if (R(2)) hand(n > 4 ? 3 : 2);
        }
        break;
      case 0:
        if (idle(i)) S.s[i] = RW(u, v), f.v -= v;
        break;
      case 1:
        if (idle(i) && idle(j) && i != j) {
          S.s[i] = SP(u, R(4), R(2) * 2);
          S.s[j] = R(2) ? RW(u, S.s[i].n.v) : OW(4, S.s[i].n.v, 1);
        }
        break;
      case 2:
        if (idle(i)) S.s[i] = OW(4, v, 1), f.v -= v;
        break;
      case 3: std::swap(S.s[i], S.s[j]); break;
      case 4:
        S.P.u.vbal += v;
        f.v -= v;
        if (R(2)) S.P.u.X.o.push_back(U[4].xo(v));
        break;
      case 5:
        if (!u && S.P.u.X.i.empty()) {
          S.P.u.X.i = {xin(0)};
          S.xp = {U[0].k.xk[xin(0).o.h]};
          S.P.u.vbal -= 500;
          if (idle(i)) S.s[i] = OW(4, 500, 1);
        }
        break;
      case 6:
        if (S.s[i].who != 1) S.s[i].who = 2;
        break;
      case 7:
        if (R(2)) i |= 2;
        if (idle(i)) S.s[i] = OW(u, v), f.v -= v;
        if ((i | 3) != i && idle(i | 3)) S.s[i | 3] = DU(u);
        break;
      case 8: hand(i); break;
    }
  }
  if (!R(4)) {
    if (R(2)) {
      u64 v = std::min(S.s.back().v, R(2) * R(300));
      if (v) S.P.u.vbal += v, S.s.back().v -= v, S.P.u.X.o.push_back(U[4].xo(v));
      hand(3 % (n - 1));
    }
    S.flo = 1 + R(2) * R(300);
    for (int i = 0; i < n; i++)
      if (S.s[i].ty == Y_PAY && !R(6)) S.com |= 1 << i;
      else if (S.s[i].ty == Y_PAY && R(2))
        S.s[i].com = 1, S.s[i].who = 3, S.s[i].a = &U[4].k.a[0], S.com |= 1 << i,
        WANT.cm.push_back({PA.fp(), S.s[i].v, 0, S.s[i].t}), S.s[i].ad = R(3) ? PA : U[4].ad();
    WANT.flo = 1;
  }
  S.init();
  S.draft(RN());
  for (int i = 0; i < n - 4; i++)
    if (S.s[i].ty == Y_OWN && i % 4 < 2 && S.s[i | 3].ty < Y_PAY) {
      F r;
      mkown(&S.P.u.memo[i / 4 * MEMO], *S.s[i].a, S.s[i].v, S.d[i].psi, r);
    }
  By good = S.P.u.memo;
  if (!R(8))
    for (int i = 0; i < n; i++)
      if (S.s[i].ty == Y_OWN && S.s[i].v) cor(i / 4 * MEMO + 8 * (i % 4 == 2));
  if (!R(3)) cor(R(3) ? R(n / 4) * MEMO + R(16) : R(S.P.u.memo.size()));
  for (int k = 0; k < 7; k++) {
    int w = k < 2 ? 2 * k : R(3) / 2 * 2;
    Req q = S.req(w);
    if (!q.mask) continue;
    for (int j = 0; j < n / 4; j++) q.wh[j] |= 1, memcpy(&q.sl[j * MEMO], &S.P.u.memo[j * MEMO], 8);
    if (k > 1 || !R(3))
      for (int t = 1 + R(2); t--;) {
        int i = R(n);
        switch (R(8)) {
          case 0: q.d[i].ty = R(6); break;
          case 1: q.d[i].v = R(1000); break;
          case 2:
            q.mask ^= 1 << i;
            q.d[i] = S.d[i];
            break;
          case 3:
            q.wh[i / 4] = R(4);
            q.sl = R(2) ? good : S.P.u.memo;
            break;
          case 4: q.xsign = R(2) * R(4); break;
          case 5: q.d[i].ref ^= 1; break;
          case 6: q.z.resize(1); break;
          case 7:
            if (q.X.i.size()) q.X.i[0].o.v = R(500);
            break;
        }
      }
    for (auto& d : q.d) {
      if (d.ty == 9) d.ty = R(2) ? Y_DU : Y_OWN;
      if (d.ty == Y_PAY) d.ad = PA;
    }
    press(U[u], S, q, [](const Scr& s) {
      bool x = s.xs.size();
      for (auto& l : s.nm) x |= l.k == 2;
      return s.cap <= WANT.cap && (s.rest <= 0 || (s.flo == 1 && !x && s.phij <= WANT.phi && same(s.cm, WANT.cm)));
    });
  }
  evil(1);
  evil(3);
  if (BRANCH != LISTED) adv(GAP + DLD + FIN);
  if (auto e = harm()) printf("VIOLATION %s at %llu\n", e, rs_);
}
// ---- honest hosts; the adversary owns disks, network, forks, delegates
struct Job {
  Ses S;
  int u, h, rq;
  bool del, prot;
  std::vector<int> nm;
  std::vector<Es> ed;
  std::map<int, int> why;
  std::set<int> lg;
};
static u64 wy[6], nlg[2]; /* lg: earlier attempts in the host's log; nlg: named retries that paid twice past one of
                             them, and those without a waiver */
static u64 ct[16], nwv;
static const char* CN[16] = {"builds",        "mined",         "reorgs",        "restores",
                             "retries",       "renewals",      "joint",         "unnamed doubles",
                             "DOUBLE PAY",    "NOTE LOST",     "CACHE DIFFERS", "SENT DIFFERS",
                             "VALUE REPEATS", "REFUSED PRESS", "UNDO DIFFERS",  "lockouts"};
static void wrun(int steps) {
  C = B0;
  UChain Q;
  Q.L = C.L();
  std::vector<Job> J;
  std::vector<Bu> mp;
  std::vector<int> mj;
  std::vector<Rq> rq;
  std::vector<int> ru;
  Host H[4][2], old[4];
  for (int u = 0; u < 4; u++) H[u][0] = H[u][1] = old[u] = U[u].H;
  Id z = RN();
  std::map<Id, Id> val;
  auto rel = [&](int j, const Bu& o) {
    Id t = o.txid();
    for (int i = 0; i <= o.n(); i++) {
      for (Id x : {f2id(o.a[i]), i % 4 == 2 && DKID ? half1(&o.memo[i / 4 * MEMO]) : f2id(o.a[i])}) {
        auto p = val.emplace(x, t);
        ct[12] += p.first->second != t;
      }
    }
    mp.push_back(o);
    mj.push_back(j);
  };
  auto mine = [&](int pr) {
    std::vector<Bu> v;
    for (auto& o : mp)
      if (o.x > C.tip() && R(100) < (u64)pr) {
        v.push_back(o);
        Led n = C.L();
        if (blk(n, v, 0)) v.pop_back();
      }
    std::vector<Led::Mint> m;
    if (!R(6)) m = {mint(U[R(4)], 300 + R(900))};
    if (auto e = C.mine(v, m)) printf("mine %s\n", e);
    Q.L.mints = m;
    Id b = Q.L.bh;
    Q.L.bh = HP_("work", b, NONCE);
    if (auto e = Q.push(v)) {
      if (!ct[14]) printf("push %s h %llu %llu\n", e, Q.L.h, C.L().h);
      ct[14]++;
    } else Q.u.back().bh = b;
    if (Q.L.anc != C.L().anc || Q.L.ut.size() != C.L().ut.size()) {
      if (!ct[14]++) {
        printf("h %llu %llu ut %zu %zu w:", Q.L.h, C.L().h, Q.L.ut.size(), C.L().ut.size());
        for (int i = 0; i < 8; i++) printf("%d", Q.L.tk.back().w[i] == C.L().tk.back().w[i]);
        puts("");
      }
    }
  };
  auto bld = [&](int i, int h, bool nm, bool wv) {
    int u = ru[i];
    Rq q = rq[i];
    q.named = nm;
    q.waive = wv;
    Job j = {Ses(), u, h, i, 0, wv};
    if (nm) {
      bool f = 0;
      for (size_t k = 0; k < J.size(); k++)
        if (J[k].rq == i)
          for (auto& e : H[u][h].log)
            if (e.tx == J[k].S.P.u.txid() && (!f || e.rq == q.rq)) f = 1, q.rq = e.rq, j.nm.push_back(k);
      if (!f) q.named = 0;
    }
    if (R(5)) z = RN();
    if (auto e = Build(H[u][h], C, q, z, j.S)) {
      wy[5] += !strcmp(e, "prompt: unread");
      return e;
    }
    for (auto& k : J)
      if (k.S.P.u.txid() == j.S.P.u.txid()) return (const char*)0;
    for (size_t k = 0; k < J.size(); k++)
      if (J[k].rq == i) {
        Id t = J[k].S.P.u.txid();
        int y = 0;
        for (auto& e : H[u][h].log)
          if (e.tx == t) y = 4, j.lg.insert(k);
        auto p = H[u][h].s.tx.find(t);
        if (p != H[u][h].s.tx.end()) {
          bool kp = q.xo.size();
          for (auto& x : q.p) kp |= x.keep;
          y = !kp ? 1 : p->second.ht + GAP + DLD <= j.S.h ? 2 : 3;
        }
        j.why[k] = y;
      }
    ct[0]++;
    want(q, j.S, C);
    if (auto e = press(U[u], j.S, j.S.req(0))) {
      ct[13]++;
      printf("refused %s w %llu cap %llu\n", e, j.S.s.back().v, j.S.s.back().cap);
      return e;
    }
    j.del = !j.S.nodel && R(2);
    J.push_back(j);
    Bu o;
    if (R(6) && !Prove(C, J.back().S, o)) rel(J.size() - 1, o);
    return (const char*)0;
  };
  u64 top = C.tip();
  for (int s = 0; s < steps; s++) {
    int u = R(4), h = R(2);
    switch (R(16)) {
      case 0:
      case 1: {
        Rq q;
        int k = R(8);
        if (k) q.p.push_back({U[R(4)].ad(), 1 + R(500), "m", (bool)R(4)});
        if (k == 1) q.p.push_back({U[0].ad(1), 1 + R(99), ""});
        if (!u && !R(3)) q.ac = {0, 1};
        if (u < 3) q.xin = !R(4);
        if (!k) q.xo = {U[R(3)].xo(50 + R(200), R(3))};
        q.lng = R(2);
        rq.push_back(q);
        ru.push_back(u);
        bld(rq.size() - 1, h, 0, !R(3));
        break;
      }
      case 2:
      case 3:
        if (rq.size()) {
          int i = rq.size() - 1 - R(std::min<size_t>(4, rq.size()));
          ct[4]++;
          bld(i, h, R(8), !R(3));
        }
        break;
      case 4:
        if (J.size()) {
          int j = J.size() - 1 - R(std::min<size_t>(5, J.size()));
          Bu o;
          auto& S = J[j].S;
          if (J[j].del) {
            u64 x = (C.tip() + 2 + R(GAP)) / XG_ * XG_ - 1;
            if (x > C.tip() && !version(C, S, C.tip() - R(3), x, R(9), o, &J[j].ed)) rel(j, o), ct[5]++;
          } else if (!Prove(C, S, o, R(5), J[j].ed.size() ? &J[j].ed : 0)) rel(j, o), ct[5]++;
        }
        break;
      case 5: {
        int d = 1 + R(FIN);
        if (C.tip() + FIN - d >= top && C.tip() >= B0.tip() + d) {
          C.pop(d);
          Q.rewind(d);
          ct[2]++;
          ct[14] += Q.L.anc != C.L().anc;
          for (int i = 0; i <= d; i++) {
            if (J.size() && R(2)) {
              int j = R(J.size());
              Bu o;
              if (J[j].del && !version(C, J[j].S, C.tip(), C.dx(C.dh()), 0, o, &J[j].ed)) rel(j, o);
            }
            mine(40);
          }
        }
        break;
      }
      case 6:
        if (!R(3)) {
          ct[3]++;
          switch (R(4)) {
            case 0:
              H[u][h].s = Ws();
              H[u][h].log.clear();
              break;
            case 1: H[u][h] = H[u][!h]; break;
            case 2: H[u][h] = old[u]; break;
            case 3: old[u] = H[u][h]; H[u][h].s = Ws();
          }
        }
        break;
      case 7:
        if (mp.size()) {
          scan(U[u].k, H[u][h].s, C);
          for (auto& o : mp)
            if (o.x > C.tip() && !H[u][h].s.tx.count(o.txid())) {
              Led n = C.L();
              if (!blk(n, {o}, 0)) seen(H[u][h], o);
            }
        }
        break;
      case 8:
        if (!R(2)) {
          int v = (u + 1 + R(3)) % 4;
          Job j = {Ses(), u, h, -1, 0, 0};
          u64 a = R(200), b = 8 + R(200);
          Rq q;
          q.waive = R(2);
          if (!joint({U + u, U + v}, {&H[u][h], &H[v][h]}, C, {U[R(4)].ad(), a + b - 8, "d"}, {a, b}, j.S, j.ed, q)) {
            J.push_back(j);
            ct[6]++;
            Bu o;
            if (!Prove(C, J.back().S, o, 0, &j.ed)) rel(J.size() - 1, o);
          }
        }
        break;
      default: mine(R(3) ? 25 : 0);
    }
    top = std::max(top, C.tip());
  }
  std::set<Id> on;
  for (auto& b : C.b)
    for (auto& t : b.tx) on.insert(t.txid()), ct[1]++;
  for (size_t a = 0; a < J.size(); a++)
    if (on.count(J[a].S.P.u.txid()))
      for (size_t b = 0; b < a; b++)
        if (J[a].rq >= 0 && J[b].rq == J[a].rq && on.count(J[b].S.P.u.txid()))
          ct[std::count(J[a].nm.begin(), J[a].nm.end(), b) ? 8 : 7]++, nwv += !J[a].prot, wy[J[a].why[b]] += !J[a].prot,
              nlg[0] += J[a].nm.size() && J[a].lg.count(b), nlg[1] += J[a].nm.size() && J[a].lg.count(b) && !J[a].prot;
  u64 t = 0;
  for (int u = 0; u < 5; u++) {
    Ws s;
    scan(U[u].k, s, C);
    t += s.bal();
    if (u < 4) {
      for (auto& x : H[u]) {
        scan(U[u].k, x.s, C);
        ct[10] += x.s.bal() != s.bal() || x.s.n.size() != s.n.size() || x.s.xu.size() != s.xu.size();
      }
      size_t n = 0;
      for (auto& j : J)
        if (j.u == u && j.rq >= 0 && on.count(j.S.P.u.txid()))
          for (auto& p : rq[j.rq].p) n += p.keep;
      ct[11] += n != s.s.size();
    }
  }
  ct[9] += t != (u64)C.L().pool;
  for (u64 i = 0; i < 2 * EL + GAP + DEP + HG; i++) C.mine();
  for (int u = 0; u < 4; u++) {
    Rq q;
    q.p = {{U[4].ad(), 1, ""}};
    Ses S;
    auto e = Build(H[u][0], C, q, RN(), S);
    ct[15] += e && strcmp(e, "funds");
  }
}
int main_(int ac, char** av) {
  char m = av[1][0];
  int a = atoi(av[2]), b = atoi(av[3]);
  PMODE = getenv("PM") ? atoi(getenv("PM")) : 0;
  IDSIG = !PMODE && !getenv("SIG");
  winit(getenv("DK") ? atoi(getenv("DK")) : 3);
  if (!PMODE) LDEL = 1 << L_PROOF;
  world();
  rs_ = (u64)b << 32;
  if (m == 'a') {
    const char* un[] = {"duty: com lines are the deal", "duty: no X output", "duty: flo agreed",
                        "duty: rest at flo=0",          "duty: phi agreed",  "amounts in digests",
                        "duty: deadline"};
    int w = 0, bad = 0, n_ = 0;
    for (int n = 0; n < 50 + V_N; n++) {
      auto e = atk(n);
      if (!strcmp(REF ?: "", "-")) continue;
      Str r = REF ?: "";
      if (n < 40) ADEL = 1ULL << n;
      else if (n < 45) UDEL = 1 << (n - 40);
      else if (n == 45) NOAMT = 1;
      else if (n == 46) UDEL = 32;
      else WDL = 1ULL << (n - 50);
      auto g = atk(n);
      ADEL = UDEL = WDL = NOAMT = 0;
      n_++;
      bad += !!e;
      w += !!g;
      printf("%-30s on: %-28s deleted: %s%s\n",
             n < 40   ? AN[n]
             : n < 50 ? un[n - 40]
                      : VN_[n - 50],
             e ? e : r.c_str(), g ? "WINS " : "no harm, ", g ? g : REF);
    }
    WDL = 1ULL << V_HELLODL;
    UDEL = 32;
    printf("both off, Hello dl and duty: deadline: %s\n", atk(50 + V_HELLODL) ?: "no harm");
    UDEL = WDL = 0;
    printf("%d attacks, %d win with all rules, %d win when deleted\n", n_, bad, w);
  }
  if (m == 'm') {
    if (ac > 4) ADEL = 1ULL << atoi(av[4]);
    for (int i = 0; i < a; i++) rmut();
    printf("%d hostile sessions, %llu mined\n", a, NM);
  }
  if (m == 'w') {
    if (ac > 4) WDL = strtoull(av[4], 0, 0);
    for (int i = 0; i < a; i++) wrun(160);
    printf("del %llx:", WDL);
    for (int i = 0; i < 16; i++) printf(" %s %llu;", CN[i], ct[i]);
    printf(
        " unwaived %llu (unknown %llu, no record %llu, old %llu, IN WINDOW %llu, logged unmined %llu); unread prompts %llu\n",
        nwv, wy[0], wy[1], wy[2], wy[3], wy[4], wy[5]);
    if (getenv("LOGGED"))
      printf("named retries that paid twice with the other attempt in their log %llu, without a waiver %llu\n", nlg[0],
             nlg[1]);
  }
  if (PMODE) printf("step runs %llu, differ %llu\n", NXC, NXD);
  fflush(stdout);
  _exit(0);
}
}
int main(int a, char** v) { return fzn::main_(a, v); }
