// accounts and authority objects, stock signer (-DREAL -DSJN=0 -DNXL=18)
struct Ak {
  ml::Key k[3];
  unsigned char pk[3][sk::PKB];
  au::Pol p;
};
static u64 PA_[NR], PB_[NR];
static Acct acct(u64 id, int t = 1, int n = 1) {
  Ak* k = al<Ak>(1);
  F kd[3];
  for (int i = 0; i < n; i++) {
    unsigned char s[32];
    member_seed(s, id, i);
    sk::devkey(k->k[i], k->pk[i], s, 0);
    kd[i] = sk::kdS(k->pk[i]);
  }
  au::mkpol(k->p, ALG_S, t, n, kd, seeded_field("uw", id));
  return {k->p.ak, seeded_field("nk", id), t, n, id, k};
}
static int SRT;
static O* okobj(const char* l, Acct& c, const Plan& P, int who = 0, O* prev = 0, int upto = 99) {
  Ak* k = (Ak*)c.k;
  static sk::Sc sc;
  static WSig w;
  unsigned char sg[sk::SGB], b[32];
  for (int j = 0; j < c.t && j < upto; j++) {
    int i = c.n - c.t + j;
    F m = P.msg(who), r = rnd();
    sk::msgb(b, m, k->p.ak);
    double t = now();
    static std::map<std::string, std::string> ses;
    auto& c_ = ses[std::string((char*)b, 32) + (char)i];
    if (SRT && c_.size()) memcpy(sg, c_.data(), sk::SGB);
    else if (!sk::ssign(sg, k->k[i], b, (unsigned char*)&r)) throw Err{"signer gave up"};
    else c_.assign((char*)sg, sk::SGB);
    if (l) rec("device: stock sign", now() - t);
    t = now();
    if (auto e = sk::wit3(sc, w, PA_, PB_, k->pk[i], m, sg, k->p, i)) throw Err{e};
    sk::blind(PA_, rnd());
    sk::blind(sc.a.pf[4], rnd());
    sk::blind(sc.b.pf[4], rnd());
    t = now() - t;
    if (l) rec("  host: verify signature, cells", t);
    TSUM += t;
    O* x[2];
    for (int h = 0; h < 2; h++) {
      sk::kload(h ? sc.b : sc.a);
      Sw& p = S_(S_KEC);
      wv<WKec>(p).ph = fu(!h);
      p.pa = (h ? sc.b : sc.a).pf[4];
      p.pb = p.pa + NR;
      x[h] = go(l ? "wallet: Kec" : 0, p, 0, 0);
    }
    Sw& p = S_(S_SIG);
    wv<WSig>(p) = w;
    p.pa = PA_;
    p.pb = PB_;
    O* u = go(l ? "wallet: SigAlg" : 0, p, x[0], x[1]);
    if (prev) {
      Sw& q = S_(S_SJOIN);
      wv<WOj>(q).n = fu(!j);
      u = go(l ? "wallet: join signers" : 0, q, prev, u);
    }
    prev = u;
  }
  return prev;
}
static O* close(const char* l, Plan& P, O* a, Acct& c, int rel = 0, O* prev = 0, bool = 1) {
  for (SRT = 0;; SRT++) try {
      O* o = join(l ? "wallet: Join + release" : 0, P, a, okobj(l, c, P, 0, prev), rel);
      SRT = 0;
      return o;
    } catch (Err& e) {
      if (SRT == 15 || strcmp(e.e, "not admissible")) {
        SRT = 0;
        throw;
      }
    }
}  // refused child: same signature, fresh blinders
