// keys, addresses, slots and the device. Native only. Included after driver.h.
#pragma once
#include "slot_kem.h"
typedef unsigned char u8;
typedef std::array<u8, 16> Dv;
typedef std::string Str;
static void pp(By& b, const F& x) { pf(b, x); }
static void pp(By& b, const By& x) {
  pc(b, x.size());
  pb(b, x.data(), x.size());
}
static void pp(By& b, const Str& x) {
  pc(b, x.size());
  pb(b, x.data(), x.size());
}
template <class T>
static void pp(By& b, const T& x) {
  pb(b, &x, sizeof x);
}
static u64 nB2;
template <class... A>
static Id HP_(const char* t, const A&... a) {
  By b;
  (pp(b, a), ...);
  nB2 += (b.size() + 127) / 128;
  return b2(t, b.data(), b.size());
}
template <class... A>
static F PF_(const char* t, const A&... a) {
  return id2f(HP_(t, a...));
}  // F, G, H2: BLAKE2b-256, one personalisation a use
static u64 lo8(const Id& x) {
  u64 v;
  memcpy(&v, &x, 8);
  return v;
}
static void xr(u8* o, const u8* a, size_t n) {
  for (size_t i = 0; i < n; i++) o[i] ^= a[i];
}
static By stream(const Id& k, size_t n) {
  By o(n);
  ml::xof(256, k.data(), 32, o.data(), n);
  return o;
}
static const u64 NET = 1, VER = 1, DUST = 3, BMIN = 1;
static int OUTL;
static void dkrow(int id) {
  DKID = id;
  CTL = id ? dk_ct(id) : 16;
  OUTL = id ? 48 : 32;
  MEMO = 16 + CTL + OUTL + 528;
}  // 0 invoice (no KEM), 1 ML-KEM-1024, 2 diversified KEM, 3 toy
// ---- accounts
struct Mem {
  F kd;
  Id c;
}; /* key digest, view bytes */
struct Zd {
  u64 net = NET, ver = VER, alg = ALG_P, kind = 0, idx = 0, t = 1, n = 1;
  Mem m[16];
};  // kind 0 single, 1 shared
struct Sk {
  au::Dev d;
  u8 tr[64];
};
static bool KC = 1, IDSIG;
static u64 CALL; /* RAM of one call */
static F tg_(const char* t, std::initializer_list<F> x) {
  char s[17] = {};
  strncpy(s, t, 16);
  Sp<F> h(F0, tagF(s));
  h.ab(x.begin(), x.size());
  au::nperm += (x.size() + 3) / 4;
  return h.s[0];
}
#include "device_stock.h"
static const Sk& skey(const Id& seed, u64 alg, u64 path) {
  static std::map<Id, Sk*> c;
  static Sk t[8];
  static int k;
  Sk* p = t + (k++ & 7);
  static Id ks[8];
  static u64 kc[8];
  if (!KC) {
    Id y = HP_("ram", seed, alg, path);
    for (int i = 0; i < 8; i++)
      if (ks[i] == y && kc[i] == CALL) return t[i];
    ks[p - t] = y;
    kc[p - t] = CALL;
  } else {
    auto& q = c[HP_("cache", seed, alg, path)];
    if (q) return *q;
    p = q = al<Sk>(1);
  }
  if (IDSIG) p->d.kd = PF_("idealkd", seed, alg, path);
  else if (alg == ALG_P) au::devkey(p->d, seed.data(), path);
  else skeyS(*p, seed, path);
  return *p;
}  // KC: test memo of a pure function
static Id sub(const Id& seed, const Zd& z) {
  return HP_("pq/path", seed, z.net, z.ver, z.alg, z.kind, z.idx, z.t, z.n);
}  // whole tuple, with the seed
static Mem member(const Id& seed, const Zd& z) {
  Id p = sub(seed, z);
  Mem m;
  m.kd = skey(p, z.alg, 0).d.kd;
  m.c = {};
  return m;
}
static Id viewb(const Id& seed, const Zd& z) {
  By l;
  for (u64 i = 0; i < z.n; i++) pp(l, z.m[i].kd);
  return HP_("pq/view", sub(seed, z), l);
}
static Zd single(const Id& seed, u64 idx, u64 alg = ALG_P) {
  Zd z;
  z.idx = idx;
  z.alg = alg;
  z.m[0] = member(seed, z);
  z.m[0].c = viewb(seed, z);
  return z;
}
static Zd shared(std::vector<Id>& s, u64 t, u64 idx, u64 alg = ALG_P) {
  Zd z;
  z.kind = 1;
  z.idx = idx;
  z.t = t;
  z.n = s.size();
  z.alg = alg;
  std::sort(s.begin(), s.end(), [&](auto& a, auto& b) { return ltF(member(a, z).kd, member(b, z).kd); });
  for (u64 i = 0; i < z.n; i++) z.m[i] = member(s[i], z);
  for (u64 i = 0; i < z.n; i++) z.m[i].c = viewb(s[i], z);
  return z;
}  // enrolment screens are outside the model
struct Ivk {
  F ow;
  Id dk, dt, sd;
  void* key = 0;
};
struct Ac {
  Id acc, vr, chg, ovk;
  F ak, nk, bl0, pk0;
  au::Pol p;
  Ivk i;
};
static void fromfvk(Ac& a) {
  a.chg = HP_("pq/chg", a.vr);
  a.ovk = HP_("pq/ovk", a.vr);
  Id iv = HP_("pq/iv", a.vr);
  a.i.ow = au::Hc(G_OW, &a.ak, 2);
  a.i.dk = HP_("pq/dk", iv, a.i.ow);
  a.i.dt = HP_("pq/dt", iv, a.i.ow);
  a.i.sd = HP_("pq/sd", a.i.dt, DKID);
  a.bl0 = PF_("pq/bl0", a.chg, a.i.ow);
  F x[2] = {a.i.ow, a.bl0};
  a.pk0 = au::Hc(G_PK, x, 2);
}
static Ac keys(const Zd& z) {
  Ac a;
  By c, w;
  F kd[16];
  for (u64 i = 0; i < z.n; i++) kd[i] = z.m[i].kd, pp(c, z.m[i].c), pp(w, kd[i]);
  Id vs = HP_("pq/vs", z.net, z.ver, z.alg, z.kind, z.idx, z.t, z.n, w, c);
  a.acc = HP_("pq/acc", vs);
  F uw = PF_("pq/uw", HP_("pq/vs2", vs), z.t, z.n, w);
  au::mkpol(a.p, z.alg, z.t, z.n, kd, uw);
  a.ak = a.p.ak;
  a.nk = PF_("pq/nk", HP_("pq/nk0", vs), a.ak, uw);
  a.vr = HP_("pq/vr", vs);
  fromfvk(a);
  return a;
}
struct Ad {
  F pk;
  u64 ver = VER, net = NET, dk = 0;
  Dv d = {}, au = {};
  Id sg = {};
  By ek;
  Id fp() const { return HP_("pq/au", pk, ver, net, dk, d, sg, ek); }
  By adr() const {
    By b;
    pf(b, pk);
    if (DKID) pb(b, &au, 16);
    return b;
  }
  bool payable() const {
    Id f = fp();
    return !memcmp(&f, &au, 16) && ver == VER && net == NET && dk == (u64)DKID &&
           (!DKID || (ek.size() == dk_ek(DKID) && dk_payable(DKID, ek.data())));
  }
  size_t bytes() const { return DKID ? 32 + 3 + 16 + 32 + ek.size() + 16 : 53; }
};
static F blof(const Ivk& i, const u8* d) {
  Dv x;
  memcpy(&x, d, 16);
  return PF_("pq/bl", HP_("pq/bk", i.dk, DKID, x), i.ow);
}
static F H2_(int g, F a, F b) {
  F x[2] = {a, b};
  return au::Hc(g, x, 2);
}
static F H4_(int g, F a, F b, F c, F d) {
  F x[4] = {a, b, c, d};
  return au::Hc(g, x, 4);
}
static void sgf(void* c, const u8* d, u8* o) {
  Dv x;
  memcpy(&x, d, 16);
  Id s = HP_("pq/sg", ((Ivk*)c)->dt, DKID, x);
  memcpy(o, &s, 32);
}
static Ad addr(Ivk& i, const Id& coins) {
  Ad a;
  Id r = HP_("pq/drnd", i.dk, DKID, coins);
  memcpy(&a.d, &r, 16);
  a.dk = DKID;
  a.pk = H2_(G_PK, i.ow, blof(i, a.d.data()));
  if (DKID) {
    sgf(&i, a.d.data(), a.sg.data());
    a.ek.resize(dk_ek(DKID));
    dk_addr(DKID, i.sd.data(), a.d.data(), a.sg.data(), a.ek.data());
  }
  r = a.fp();
  memcpy(&a.au, &r, 16);
  return a;
}
// transparent keys: ML-DSA-87 (coin_signature.h). With IDSIG the signature is ideal: the verifier looks the key up in a
// table that no party reads
static std::map<By, Id> XSK;
static const coin::Key& xkey(const Id& s) {
  static std::map<Id, coin::Key> c;
  auto k = c.find(s);
  if (k == c.end()) k = c.emplace(s, coin::keygen(s.data())).first;
  return k->second;
}
static By xpub(const Id& seed, u64 idx, u64 p) {
  Id s = HP_("pq/xkey", seed, NET, idx, p);
  if (!IDSIG) return xkey(s).pub;
  Id r = b2("pq/xpub", &s, 32);
  By y(r.begin(), r.end());
  XSK[y] = s;
  return y;
}
static By xmac(const Id& k, const Id& d) {
  Id x[2] = {k, d}, r = b2("pq/xsig", x, 64);
  return By(r.begin(), r.end());
}
static void xsign(Xi& o, const Id& seed, u64 idx, u64 p, const Id& d, const Id& rnd = {}) {
  o.pk = xpub(seed, idx, p);
  o.sig = IDSIG ? xmac(XSK[o.pk], d) : coin::sign(xkey(HP_("pq/xkey", seed, NET, idx, p)), d.data(), rnd.data());
}
static bool xver_(const Xi& o, const Id& d) {
  if (!IDSIG) return coin::verify(o.pk, d.data(), o.sig);
  auto k = XSK.find(o.pk);
  return k != XSK.end() && o.sig == xmac(k->second, d);
}
// ---- notes in slots: slot = ho 8 | hp 8 | ct | out | mem 528
static Id lab(const F& x, int fee = 0) { return HP_(fee ? "pq/adF" : "pq/ad", x); }
static F rcmk(const Id& k, const F& pk, u64 v, const F& psi) { return PF_("pq/rcm", k, pk, v, psi); }
static u64 hdr(const Id& k, u64 v, const F& c) { return v ^ lo8(HP_("pq/hdr", k, c)); }
static void memo(u8* o, const Id& k, const Id& ad, const F& cm, const Str& t) {
  u8 p[512] = {};
  size_t n = std::min<size_t>(t.size(), 510);
  memcpy(p, &n, 2);
  memcpy(p + 2, t.data(), n);
  Id km = HP_("pq/mem", k), g = HP_("pq/siv", km, ad, cm, p);
  memcpy(o, &g, 16);
  Dv x;
  memcpy(&x, &g, 16);
  By s = stream(HP_("pq/sivk", km, x), 512);
  xr(p, s.data(), 512);
  memcpy(o + 16, p, 512);
}
static bool unmemo(Str& t, const u8* o, const Id& k, const Id& ad, const F& cm) {
  Dv x;
  memcpy(&x, o, 16);
  By s = stream(HP_("pq/sivk", HP_("pq/mem", k), x), 512);
  xr(s.data(), o + 16, 512);
  size_t n = s[0] | s[1] << 8;
  if (n > 510) return 0;
  t.assign((char*)&s[2], n);
  u8 c[528];
  memo(c, k, ad, cm, t);
  if (memcmp(c, o, 528)) return t.clear(), 0;
  return 1;
}
static F payth(const Ac& a, const F& al, u64 i, const Id& fs) { return PF_("pq/th", a.ovk, al, i, fs); }
static Id paymu(const Id& ovk, const Id& ad, const By& adr, const Id& fs) {
  Id m = {};
  if (DKID) m = HP_("pq/mu", ovk, DKID, ad, adr, fs), dk_canon(DKID, m.data());
  return m;
}
static Id notek(const Id& mu, const Id& ad, const Dv& d, const F& pk) { return HP_("pq/note", DKID, mu, ad, d, pk); }
static F mkpay(u8* s, const Ad& A, const Id& mu, u64 v, const Str& t, const F& psi, F& rcm, const Id* ovk,
               const Id& fs) {
  Id ad = lab(psi), k = notek(mu, ad, A.d, A.pk);
  if (DKID) dk_enc(DKID, A.d.data(), A.sg.data(), A.ek.data(), mu.data(), ad.data(), s + 16);
  else memcpy(s + 16, &A.d, 16);
  rcm = rcmk(k, A.pk, v, psi);
  F c = H4_(G_CM, rcm, A.pk, fu(v), psi);
  u64 h = hdr(k, v, c);
  memcpy(s + 8, &h, 8);
  if (ovk) {
    By o = A.adr(), p = stream(HP_("pq/out", *ovk, ad, c, fs), OUTL);
    xr(o.data(), p.data(), OUTL);
    memcpy(s + 16 + CTL, o.data(), OUTL);
  }
  memo(s + 16 + CTL + OUTL, k, ad, c, t);
  return c;
}
static F mkown(u8* h8, const Ac& a, u64 v, const F& psi, F& rcm) {
  Id k = HP_("pq/own", a.chg, lab(psi));
  rcm = rcmk(k, a.pk0, v, psi);
  F c = H4_(G_CM, rcm, a.pk0, fu(v), psi);
  u64 h = hdr(k, v, c);
  memcpy(h8, &h, 8);
  return c;
}
static Id feek(const Ac& a, const F& al) { return HP_("pq/own", a.chg, lab(al, 1)); }
static F feercm(const Id& k, const Ac& a, u64 w) { return PF_("pq/rcmF", k, a.pk0, w); }
// ---- device: a pure function of (seed, request, device coins, user's press)
enum { Y_NONE, Y_SP, Y_DU, Y_PAY, Y_OWN, Y_FEE };
struct Pd_ {
  int ty = 0, ref = 0, lab = 0;
  F th = F0, id = F0, psi = F0, au = F0;
  u64 v = 0, cap = 0;
  Id fs = {}, mu = {};
  Ad ad;
  Str t;
};
struct Req {
  std::vector<Zd> z;
  u64 br = BRANCH, mask = 0, com = 0, flo = 0, dl = 0;
  i64 vbal = 0;
  std::vector<F> a;
  std::vector<Hv> hv;
  By sl;
  std::vector<u8> wh;
  Xd X;
  std::vector<Pd_> d;
  std::vector<u64> xp;
  u64 xsign = ~0ULL;
};  // wh[j] bit h: half h of slot j is given whole in sl; xsign: the host's claim which X inputs are own
struct Ln {
  Id to;
  u64 v;
  int k;
  Str t;
};
struct Scr {
  std::vector<Id> acc;
  u64 in[4] = {}, kept[4] = {}, dust = 0, nk = 0, br = 0, xin = 0, cap = 0, dl = 0, flo = 0, mask = 0, com = 0;
  i64 vbal = 0, phi = 0, rest = 0, phij = 0;
  std::vector<Ln> nm, cm, xs;
  F m, msg;
  bool nodl = false;
};  // Ln.k 0 pay, 1 no record, 2 X
struct Sg {
  F ak, kd, msg;
  int idx;
  ml::Sig s;
  const ml::Key* pk;
  const u8* tr;
};
struct Ap {
  std::vector<Sg> s;
  std::vector<std::pair<int, Xi>> x;
  Scr c;
};
enum {
  A_BR,
  A_MEM,
  A_RNG,
  A_WHOLE,
  A_ALL,
  A_EQ,
  A_REFS,
  A_SEAT,
  A_PAYABLE,
  A_LAB,
  A_CT,
  A_HP,
  A_OUT,
  A_MEMO,
  A_OWNH,
  A_FEEONLY,
  A_FEELAB,
  A_CAP,
  A_HO,
  A_DUST,
  A_LOCK,
  A_XNAME,
  A_XOWN,
  A_XSINGLE,
  A_PHI,
  A_XNOT,
  A_KEPT,
  A_JX,
  A_JDIS,
  A_JCOM,
  A_JFLOOR,
  A_JPHI,
  A_XSHOW,
  A_N
};
static const char* AN[A_N] = {"branch",
                              "member",
                              "ranges",
                              "halves whole",
                              "every position",
                              "a=L[i]",
                              "every ref",
                              "seats",
                              "payable",
                              "label in mask",
                              "ct",
                              "hp",
                              "out",
                              "mem",
                              "own header",
                              "u is fee",
                              "u-3 in mask",
                              "cap<=w",
                              "ho",
                              "dust",
                              "lock",
                              "X named",
                              "X all own",
                              "single",
                              "phi>=0",
                              "no X sig without u",
                              "kept<=in",
                              "joint: no X in",
                              "joint: disjoint",
                              "joint: com",
                              "joint: floor",
                              "phi iff u",
                              "X shown"};
static u64 ADEL;
static std::set<Id> ISG;
#define RQ(c, x) \
  if (!(ADEL >> c & 1) && !(x)) return AN[c];
static const char* approve(const Id& seed, const Req& q, bool (*press)(const Scr&), const Id& rnd, Ap& o) {
  CALL++;
  o = Ap();
  Scr& s = o.c;
  size_t nr = q.z.size(), n = q.a.size(), c = n / 4, u = n - 1;
  if (!nr || nr > 4 || !c || n % 4 || c > 15 || q.d.size() != n || q.hv.size() != c || q.wh.size() != c ||
      q.sl.size() != c * MEMO || q.xp.size() != q.X.i.size())
    return "shape";  // c<=15: masks are 64-bit here
  static Ac k[4];
  int ix[4];
  RQ(A_BR, q.br == LISTED) for (size_t r = 0; r < nr; r++) {
    Zd z = q.z[r];
    RQ(A_BR, z.net == NET && z.ver == VER && (z.alg == ALG_P || z.alg == ALG_S))
    if (z.t < 1 || z.t > z.n || z.n > 16 || (z.kind && (nr > 1 || z.n < 2 || z.idx < 64)) ||
        (!z.kind && (z.n > 1 || z.idx > 63)))
      return "refs";
    Mem m = member(seed, z);
    if (!z.kind) z.m[0] = m, z.m[0].c = viewb(seed, z);
    ix[r] = -1;
    for (u64 i = 0; i < z.n; i++) {
      if (z.m[i].kd == m.kd) ix[r] = i;
      RQ(A_MEM, !i || ltF(z.m[i - 1].kd, z.m[i].kd))
    }
    if (ix[r] < 0) return "not a member";
    RQ(A_MEM, z.m[ix[r]].c == viewb(seed, z)) k[r] = keys(z);
    for (size_t j = 0; j < r; j++)
      if (k[j].ak == k[r].ak) return "refs";
    s.acc.push_back(k[r].acc);
  }
  RQ(A_RNG, q.mask && !(q.mask >> n) && !(q.com >> n) && q.flo <= MAXM && (q.flo || !q.com) && !(q.dl >> 32) &&
                q.vbal <= (i64)MAXM && q.vbal >= -(i64)MAXM)
  RQ(A_RNG, q.X.rng()) for (auto& x : q.X.i) RQ(A_RNG, x.o.v <= MAXM) auto hv = q.hv;
  for (size_t j = 0; j < c; j++) {
    if (q.wh[j] & 1) hv[j][0] = half0(&q.sl[j * MEMO]);
    if (q.wh[j] & 2) hv[j][1] = half1(&q.sl[j * MEMO]);
  }
  Id tx = mktx(q.br, q.vbal, q.a, hv, q.X);
  s.m = id2f(mksig(tx, q.X, ~0ULL));
  s.br = q.br;
  s.vbal = q.vbal;
  s.mask = q.mask;
  s.com = q.com;
  s.flo = q.flo;
  s.dl = q.dl;
  s.nodl = 1;
  By t(MEMO);
  int seen = 0;
  i64 net = 0, named = 0;
  bool U = q.mask >> u & 1;
  auto cmp = [&](const u8* w, bool out) -> const char* {
    RQ(A_HP, !memcmp(&t[8], w + 8, 8))
    RQ(A_CT, !memcmp(&t[16], w + 16, CTL))
    RQ(A_OUT, !out || !memcmp(&t[16 + CTL], w + 16 + CTL, OUTL))
        RQ(A_MEMO, !memcmp(&t[16 + CTL + OUTL], w + 16 + CTL + OUTL, 528)) return 0;
  };
  for (size_t i = 0; i < n; i++)
    if (q.mask >> i & 1) {
      auto& d = q.d[i];
      if (!d.ty) { RQ(A_ALL, 0) continue; }
      if (d.ref < 0 || d.ref >= (int)nr || d.ty > Y_FEE) return "ref";
      const Ac& a = k[d.ref];
      seen |= 1 << d.ref;
      const u8* w = &q.sl[i / 4 * MEMO];
      F x, r;
      RQ(A_RNG, d.v <= MAXM && d.cap <= MAXM)
      RQ(A_FEEONLY, (d.ty == Y_FEE) == (i == u))
      auto kp = [&](u64 v) {
        if (v >= DUST || ADEL >> A_DUST & 1) s.kept[d.ref] += v, s.nk += v > 0;
        else s.dust += v;
      };
      if (d.ty == Y_SP)
        x = H4_(G_ACT, H2_(G_TH, d.th, fu(q.dl)), d.id, a.ak, fu(d.v)), s.in[d.ref] += d.v, net += d.v, s.nodl = 0;
      else if (d.ty == Y_DU) x = H4_(G_OU, d.th, d.id, a.ak, F0);
      else if (d.ty == Y_PAY) {
        RQ(A_SEAT, i % 4 == 2)
        RQ(A_WHOLE, q.wh[i / 4] & 2)
        RQ(A_PAYABLE, d.ad.payable() && d.t.size() <= 510) if (d.lab < 0 || d.lab >= (int)n ||
                                                               (DKID && d.ad.ek.size() != dk_ek(DKID))) return "label";
        RQ(A_LAB, d.lab % 4 < 2 && q.mask >> d.lab & 1)
        x = mkpay(t.data(), d.ad, paymu(a.ovk, lab(d.psi), d.ad.adr(), d.fs), d.v, d.t, d.psi, r, &a.ovk, d.fs);
        if (auto e = cmp(w, 1)) return e;
        x = H4_(G_OU, payth(a, q.a[d.lab], i, d.fs), x, a.ak, fu(d.v));
        s.nm.push_back({d.ad.fp(), d.v, d.fs != Id{}, d.t});
        named += d.v;
        net -= d.v;
      } else if (d.ty == Y_OWN) {
        RQ(A_SEAT, i % 4 > 1) int h = i % 4 == 2;
        RQ(A_WHOLE, q.wh[i / 4] >> h & 1) x = mkown(t.data(), a, d.v, d.psi, r);
        RQ(A_OWNH, !memcmp(t.data(), w + 8 * h, 8)) x = H4_(G_OU, d.th, x, a.ak, fu(d.v));
        kp(d.v);
        net -= d.v;
      } else {
        RQ(A_FEELAB, q.mask >> (u - 3) & 1)
        RQ(A_CAP, d.cap <= d.v) RQ(A_WHOLE, q.wh[c - 1] & 1) Id f = feek(a, q.a[u - 3]);
        x = H4_(G_FS, d.th, H4_(G_FO, feercm(f, a, d.v), a.pk0, fu(d.cap), fu(q.dl)), a.ak, fu(d.v));
        u64 h = hdr(f, d.v, x);
        RQ(A_HO, !memcmp(&h, w, 8)) kp(d.v - d.cap);
        s.cap = d.cap;
        net -= d.v;
        s.nodl = 0;
      }
      RQ(A_EQ, x == q.a[i])
    }
  RQ(A_REFS, seen == (1 << nr) - 1) int ur = U ? q.d[u].ref : 0;
  if (ur < 0 || ur >= (int)nr) ur = 0;
  std::vector<int> xs;
  if (U || ADEL >> A_XNOT & 1) {
    for (size_t i = 0; i < q.X.i.size(); i++) {
      bool own = q.xsign >> i & 1 && q.X.i[i].o.kind == 1 && xh(xpub(seed, q.z[ur].idx, q.xp[i])) == q.X.i[i].o.h;
      if (U) { RQ(A_XOWN, own) RQ(A_XSINGLE, !q.z[ur].kind) }
      if (own) {
        xs.push_back(i);
        if (U) s.in[ur] += q.X.i[i].o.v, s.xin += q.X.i[i].o.v;
      }
    }
  }
  if (U) {
    RQ(A_LOCK, !q.X.lock && !q.X.exp) for (auto& x : q.X.o) {
      RQ(A_XNAME, x.kind == 1) s.nm.push_back({x.h, x.v, 2});
      named += x.v;
    }
    s.phi = q.vbal + q.X.net();
    RQ(A_PHI, s.phi >= 0)
  }
  if (nr > 1)
    for (size_t r = 0; r < nr; r++) RQ(A_KEPT, s.kept[r] <= s.in[r])
  if (q.flo) {
    RQ(A_JX, !q.X.in()) RQ(A_JDIS, !(q.mask & q.com)) for (size_t i = 0; i < n; i++) if (q.com >> i & 1) {
      auto& d = q.d[i];
      RQ(A_RNG, d.v <= MAXM) if (!(ADEL >> A_JCOM & 1)) {
        if (i % 4 != 2 || !(q.wh[i / 4] & 2) || !d.ad.payable() || d.t.size() > 510 ||
            (DKID ? !dk_iscanon(DKID, d.mu.data()) : d.mu != Id{}))
          return AN[A_JCOM];
        F r, x = mkpay(t.data(), d.ad, d.mu, d.v, d.t, d.psi, r, 0, d.fs);
        if (cmp(&q.sl[i / 4 * MEMO], 0) || H4_(G_OU, d.th, x, d.au, fu(d.v)) != q.a[i]) return AN[A_JCOM];
      }
      s.cm.push_back({d.ad.fp(), d.v, 0, d.t});
    }
    s.phij = q.vbal;
    for (auto& x : q.X.o) { RQ(A_XNAME, x.kind == 1) s.phij -= x.v; }
    RQ(A_JFLOOR, net + (U ? (i64)q.flo - 1 : 0) >= 0) if (ADEL >> A_JPHI & 1) s.phi = s.phij;
  }
  s.rest = -named - s.phi - s.cap;
  for (size_t r = 0; r < nr; r++) s.rest += s.in[r] - s.kept[r];
  if (!U && (s.rest > 0 || q.flo) && !(ADEL >> A_XSHOW & 1))
    for (auto& x : q.X.o) s.xs.push_back({x.h, x.v, 2});
  s.msg = H4_(G_MSG, s.m, fu(q.mask), fu(q.com), fu(q.flo));
  if (!press(s)) return "no press";
  for (size_t r = 0; r < nr; r++) {
    auto& y = skey(sub(seed, q.z[r]), q.z[r].alg, 0);
    o.s.emplace_back();
    auto& g = o.s.back();
    g.ak = k[r].ak;
    g.kd = y.d.kd;
    g.msg = s.msg;
    g.idx = ix[r];
    g.pk = &y.d.k;
    g.tr = y.tr;
    Id z = HP_("pq/devrnd", rnd, r);
    if (IDSIG) ISG.insert(HP_("sig", g.kd, g.msg, g.ak));
    else if (!(q.z[r].alg == ALG_P ? au::devsign(g.s, y.d, s.msg, g.ak, z.data())
                                   : signS(g.s, y, s.msg, g.ak, z.data())))
      return "sign";
  }
  for (int i : xs) {
    Xi y = q.X.i[i];
    xsign(y, seed, q.z[ur].idx, q.xp[i], mksig(tx, q.X, i), b2("pq/xrnd", &rnd, 32));
    o.x.push_back({i, y});
  }
  return 0;
}
