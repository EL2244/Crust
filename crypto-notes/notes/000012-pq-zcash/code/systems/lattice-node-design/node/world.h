// test world: users, devices, funding
#include "driver.h"
#include "wallet.h"
#include <unistd.h>
static u64 rs_;
template <class... A>
static Id secret(const char* t, const A&... a) {
  return SEED.fixed ? HP_(t, a...) : HP_(t, a..., SEED.bytes);
}
static Id RN() { return secret("test coins", ++rs_); }
static u64 R(u64 n) { return lo8(RN()) % n; }
struct User {
  std::vector<Id> sd;
  Wk k;
  Host H;
  Ad ad(int a = 0) { return addr(k.a[a].i, RN()); }
  Xo xo(u64 v, int p = 0) { return {v, 1, xh(xpub(sd[0], 0, p))}; }
};
static void mku(User& u, u64 id, int na, int t = 0, u64 alg = ALG_P, const Id* s0 = 0) {
  for (int i = 0; i < (t ? na : 1); i++) u.sd.push_back(s0 ? *s0 : secret("seed", id, i));
  if (t) u.k.z = {shared(u.sd, t, 1000 + id, alg)};
  else {
    for (int a = 0; a < na; a++) u.k.z.push_back(single(u.sd[0], a, alg));
    for (u64 p = 0; p < 3; p++) u.k.xk[xh(xpub(u.sd[0], 0, p))] = p;
  }
  for (auto& z : u.k.z) u.k.a.push_back(keys(z));
  u.k.hk = HP_("pq/hk", u.sd[0], u.k.a[0].acc);
  u.H.k = &u.k;
}
static Led::Mint mint(User& u, u64 v, int a = 0) {
  Ad x = u.ad(a);
  Led::Mint m = {x.pk, v};
  memcpy(m.d, &x.d, 16);
  return m;
}
// the user's duty: lines as intended, fees as agreed, rest as agreed
static struct {
  std::vector<Ln> nm, cm;
  i64 rest, phi;
  u64 flo, cap, dl;
  bool st;
} WANT;
static u64 UDEL;
static bool same(std::vector<Ln> a, const std::vector<Ln>& b, bool sub = 0) {
  for (auto& y : b) {
    bool f = 0;
    for (size_t i = 0; i < a.size() && !f; i++)
      if (a[i].to == y.to && a[i].v == y.v && a[i].t == y.t && a[i].k == y.k) a.erase(a.begin() + i), f = 1;
    if (!f) return 0;
  }
  return sub || a.empty();
}
static bool user(const Scr& s) {
  if (!same(s.nm, WANT.nm) || s.phi > WANT.phi || s.cap > WANT.cap || (s.dl > WANT.dl && !(UDEL & 32)) ||
      s.nk > s.acc.size() + !WANT.st)
    return 0;
  if (s.rest <= 0 || (s.rest <= (i64)s.dust && s.dust < DUST)) return 1;
  if (s.rest > WANT.rest + (s.dust < DUST ? s.dust : 0)) return 0;
  if (!s.flo) return UDEL & 8;
  bool x = s.xs.size();
  for (auto& l : s.nm) x |= l.k == 2;
  return same(s.cm, WANT.cm, UDEL & 1) && (!x || UDEL & 2) && (s.flo <= WANT.flo || UDEL & 4) &&
         (s.phij <= WANT.phi || UDEL & 16);
}
static void want(const Rq& q, const Ses& S, const Chn& C) {
  WANT = {};
  WANT.st = 1;
  for (auto& p : q.p) WANT.nm.push_back({p.ad.fp(), p.v, !p.keep, p.t});
  for (auto& x : q.xo) WANT.nm.push_back({x.h, x.v, 2});
  WANT.phi = S.s.size() * BMIN;
  WANT.cap = 3 * WANT.phi;
  WANT.dl = C.tip() + GAP + DLD;
}
static const char* press(User& u, Ses& S, const Req& q, bool (*f)(const Scr&) = user) {
  int t = u.k.z[0].t, o = R(u.sd.size());
  for (int i = 0; i < t; i++) {
    static Ap a;
    if (auto e = approve(u.sd[(i + o) % u.sd.size()], q, f, RN(), a)) return e;
    S.take(a);
  }
  return 0;
}
static std::vector<Pty> PTY;
static int JT;
static u64 LATE;  // test: blocks added to the default deadline
// honest joint session of k parties; returns the session with all presses
static const char* joint(std::vector<User*> u, std::vector<Host*> H, const Chn& C, Pay com, std::vector<u64> sh, Ses& S,
                         std::vector<Es>& ed, const Rq& q0 = Rq()) {
  int k = u.size();
  Lay y = {k};
  for (int i = 0; i < 4 * k; i++) y.own.push_back(i == 2 ? k : i / 4);
  y.sh = sh;
  y.h0 = C.dh();
  y.bh = C.b[y.h0].hash;
  y.dl = C.dx(y.h0) + DLD + LATE;
  y.flo = 1;
  y.vbal = 4 * k * BMIN;
  y.cap = 15 * y.vbal;
  S = Ses();
  S.s.resize(4 * k);
  S.z.resize(k + 1);
  S.h = y.h0;
  S.bh = y.bh;
  S.dl = y.dl;
  S.com = 4;
  S.flo = 1;
  S.P.u.vbal = y.vbal;
  Rq q = q0;
  q.p = {com};
  By lay, sid;
  pp(lay, BRANCH), pp(lay, DKID), pp(lay, y.bh), pp(lay, y.dl), pp(lay, y.vbal), pp(lay, y.flo), pp(lay, com.ad.fp()),
      pp(lay, com.v), pp(lay, com.t), pp(lay, S.com), pp(lay, S.P.u.X.eff());
  S.rq = q.named ? q.rq : Id{};
  for (int o : y.own) pp(lay, o);
  sid = lay;
  PTY.assign(k, Pty());
  for (int p = 0; p < k; p++) {
    if (auto e = Hello(*H[p], C, y, p, q, S)) return e;
    hello2(PTY[p], *H[p], S, lay, p, RN());
    pp(sid, HP_("pq/j.id", PTY[p].n)), pp(sid, PTY[p].ek);
  }
  for (int p = 0; p < k; p++)
    for (int r = 0; r < p; r++)
      if (PTY[p].n == PTY[r].n || PTY[p].ek == PTY[r].ek) return "roster";
  Id sd = HP_("pq/sid", sid);
  S.rq = q.named ? q.rq : sd;
  User* t = new User;
  {
    Id s0 = HP_("pq/j.com", PTY[0].r0, S.com, sd);
    mku(*t, 0, 1, 0, ALG_P, &s0);
  }
  auto& x = S.s[2];
  x.who = k;
  x.a = &t->k.a[0];
  x.ty = Y_PAY;
  x.com = 1;
  x.ad = com.ad;
  x.v = com.v;
  x.t = com.t;
  S.pol.push_back(&x.a->p);
  S.init();
  for (int p = 0; p <= k; p++) S.draft(HP_("pq/j.draft", PTY[p % k].r0, sd, p), p);
  for (int p = 0; p < k; p++) draft2(PTY, S, sd, p);
  for (int p = 0; p < k; p++) {
    if (auto e = logit(*H[p], C, S, p)) return e;
    want(Rq(), S, C);
    WANT.cm = {{com.ad.fp(), com.v, 0, com.t}};
    WANT.rest = sh[p];
    WANT.flo = 1;
    if (auto e = press(*u[p], S, S.req(p))) return e;
  }
  {
    Ap a;
    auto& g = skey(sub(t->sd[0], t->k.z[0]), ALG_P, 0);
    a.s.emplace_back();
    auto& s = a.s[0];
    s.ak = x.a->ak;
    s.kd = g.d.kd;
    s.msg = S.P.msg(k);
    s.idx = 0;
    s.pk = &g.d.k;
    if (IDSIG) ISG.insert(HP_("sig", s.kd, s.msg, s.ak));
    else au::devsign(s.s, g.d, s.msg, s.ak, RN().data());
    a.c.msg = F0;
    S.take(a);
  }
  ed.assign(2 * k + 2, {});
  for (int p = 0; p < k; p++) {
    auto v = PTY;
    if (JT && p == 0) v[1].ct[JT - 1][3] ^= 1; /* test: the relay edits what party 0 sees */
    if (auto e = gate(v, S, sd, p, C, ed)) return e;
  }
  return 0;
}
static void winit(int dk) {
#ifdef MOCKNAME
  if (PMODE) init();
  else posinit(), chkproof = chk_;  // only the steps need the keys
#else
  init();
#endif
  au::consts();
  dkrow(dk);
  xver = xver_;
}
