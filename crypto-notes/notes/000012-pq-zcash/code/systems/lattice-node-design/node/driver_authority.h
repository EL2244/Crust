// accounts and authority objects
struct Ak {
  au::Dev d[3];
  au::Pol p;
};
static u64 PA_[NR], PB_[NR];
static Acct acct(u64 id, int t = 1, int n = 1) {
  Ak* k = al<Ak>(1);
  F kd[3];
  for (int i = 0; i < n; i++) {
    unsigned char s[32];
    member_seed(s, id, i);
    au::devkey(k->d[i], s, 0);
    kd[i] = k->d[i].kd;
  }
  unsigned char firmware[64];
  au::devid(firmware);  // runs the self-test once, here, so that no timed signature includes it
  au::mkpol(k->p, ALG_P, t, n, kd, seeded_field("uw", id));
  return {k->p.ak, seeded_field("nk", id), t, n, id, k};
}
static int SRT;
static Sw& sigw(const char* l, Acct& c, F msg, int idx, int need, int last) {
  Ak* k = (Ak*)c.k;
  static ml::Sig g;
  F r = rnd();
  double t = now();
  static std::map<Id, ml::Sig> ses;
  Id sid = f2id(Hn(G_MSG, {k->d[idx].kd, msg, k->p.ak, F0}));
  if (SRT && ses.count(sid)) g = ses[sid];
  else if (!au::devsign(g, k->d[idx], msg, k->p.ak, (unsigned char*)&r)) throw Err{"device refuses"};
  else ses[sid] = g;
  if (l) rec("device: sign", now() - t);
  Sw& p = S_(S_SIG);
  t = now();
  if (auto e = au::sigwit(wv<WSig>(p), PA_, PB_, k->d[idx].k.t1, g, msg, k->p, idx, need, last)) throw Err{e};
  r = rnd();
  au::blind(PA_, (unsigned char*)&r);
  t = now() - t;
  if (l) rec("  host: verify signature, columns", t);
  TSUM += t;
  p.pa = PA_;
  p.pb = PB_;
  return p;
}
static O* okobj(const char* l, Acct& c, const Plan& P, int who = 0, O* prev = 0, int upto = 99) {
  for (int j = 0; j < c.t && j < upto; j++) {
    int i = c.n - c.t + j;
    Sw& p = sigw(l, c, P.msg(who), i, j ? c.t - j : 0, j ? i : 0);
    P.head(wv<WSJ>(p).p, who);
    if (twk) twk(p);
    prev = SJN ? go(l, p, 0, prev) : go(l, p, prev, 0);
  }
  return prev;
}
// the last signature closes the bundle onto a (actions, a stamp or nothing)
static O* close1(const char* l, Plan& P, O* a, Acct& c, int rel = 0, O* prev = 0, bool fee = 1) {
  if (P.q.size() > SJN) return join(l, P, a, okobj(l ? "wallet: Sig" : 0, c, P, 0, prev), rel);
  prev = okobj(l ? "wallet: Sig" : 0, c, P, 0, prev, c.t - 1);
  Sw& p = sigw(l, c, P.msg(0), c.n - 1, c.t > 1, c.t > 1 ? c.n - 1 : 0);
  auto& w = wv<WSJ>(p);
  w.jn = F1;
  joinw(w.p, P, a);
  static F s[8192];
  std::vector<F> r = {P.u.broot()};
  w.f.dl = w.x = fu(P.u.x);
  for (int i = 0; i < 5; i++)
    if (w.p.fl[i] == F1) r.push_back(HD(*a)[AC_R + i]);
  if (a && OL >= 0) {
    int i = std::find(P.src.begin(), P.src.end(), 100 + OL) - P.src.begin();
    w.o = P.ou[OL];
    w.fo = w.p.fl[3] = F1;
    r.push_back(dgof(P.u.a[i], P.u.tg[2 * i], P.u.tg[2 * i + 1], P.u.x));
    OL = -1;
  }
  if (fee) w.f = P.fe, w.ff = w.p.fl[4] = F1, r.push_back(P.u.froot());
  expect(r, s);
  if (a && HD(*a)[0] == fu(T_STAMP)) pmul(s, s, r.size(), ST(*a), pdeg(ST(*a)));
  if (twk) twk(p);
  else p.s3 = s;
  return go(l, p, a, prev, rel);
}
// a refused private Sig child is proved again from the session's signatures under fresh blinders: no new press, nothing
// shown
static O* close(const char* l, Plan& P, O* a, Acct& c, int rel = 0, O* prev = 0, bool fee = 1) {
  int ol = OL;
  for (SRT = 0;; SRT++) try {
      OL = ol;
      O* o = close1(l, P, a, c, rel, prev, fee);
      SRT = 0;
      return o;
    } catch (Err& e) {
      if (SRT == 15 || strcmp(e.e, "not admissible")) {
        SRT = 0;
        throw;
      }
    }
}
