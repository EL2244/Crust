// native ledger: bundle bytes, identifiers, expected roots, chunks, anchors, window, block rules
#pragma once
#include "step_api.h"
#include "coin_signature.h"
#include <map>
#include <set>
#include <array>
typedef std::array<unsigned char, 32> Id;
static Id b2(const char* pers, const void* in, size_t n) {
  static const u64 iv[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b,
                            0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
                            0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};  // BLAKE2b-256, 16-byte personalisation
  static const unsigned char sg[10][16] = {
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
      {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4}, {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
      {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13}, {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
      {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11}, {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
      {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5}, {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}};
  u64 h[8], p[2] = {};
  memcpy(h, iv, 64);
  strncpy((char*)p, pers, 16);
  h[0] ^= 0x01010020;
  h[6] ^= p[0];
  h[7] ^= p[1];
  size_t o = 0;
  do {
    u64 m[16] = {}, v[16];
    size_t l = std::min<size_t>(128, n - o);
    memcpy(m, (const char*)in + o, l);
    o += l;
    memcpy(v, h, 64);
    memcpy(v + 8, iv, 64);
    v[12] ^= o;
    if (o == n) v[14] = ~v[14];
    auto R = [](u64 x, int r) { return x >> r | x << (64 - r); };
    auto G = [&](int a, int b, int c, int d, u64 x, u64 y) {
      v[a] += v[b] + x;
      v[d] = R(v[d] ^ v[a], 32);
      v[c] += v[d];
      v[b] = R(v[b] ^ v[c], 24);
      v[a] += v[b] + y;
      v[d] = R(v[d] ^ v[a], 16);
      v[c] += v[d];
      v[b] = R(v[b] ^ v[c], 63);
    };
    for (int r = 0; r < 12; r++) {
      auto s = sg[r % 10];
      for (int i = 0; i < 4; i++) G(i, 4 + i, 8 + i, 12 + i, m[s[2 * i]], m[s[2 * i + 1]]);
      for (int i = 0; i < 4; i++)
        G(i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, m[s[8 + 2 * i]], m[s[9 + 2 * i]]);
    }
    for (int i = 0; i < 8; i++) h[i] ^= v[i] ^ v[i + 8];
  } while (o < n);
  Id r;
  memcpy(&r, h, 32);
  return r;
}
static F id2f(const Id& x) {
  F a;
  memcpy(&a, &x, 32);
  a.l[3] &= P3 - 1;
  return a * R2;
}
static Id f2id(const F& a) {
  F c = can(a);
  Id r;
  memcpy(&r, &c, 32);
  return r;
}
static bool ltF(const F& a, const F& b) {
  F x = can(a), y = can(b);
  for (int i = 3; i >= 0; i--)
    if (x.l[i] != y.l[i]) return x.l[i] < y.l[i];
  return 0;
}
static void pb(By& b, const void* x, size_t n) {
  b.insert(b.end(), (const unsigned char*)x, (const unsigned char*)x + n);
}
static void pf(By& b, const F& a) {
  F c = can(a);
  pb(b, &c, 32);
}
static void pc(By& b, u64 n) {
  if (n < 253) b.push_back(n);
  else if (n < 65536) {
    b.push_back(253);
    pb(b, &n, 2);
  } else {
    b.push_back(254);
    pb(b, &n, 4);
  }
}
struct Rd {
  const By& b;
  size_t o = 0;
  bool ok = 1;
  void g(void* x, size_t n) {
    if (o + n > b.size()) {
      ok = 0;
      memset(x, 0, n);
      return;
    }
    memcpy(x, &b[o], n);
    o += n;
  }
  F f() {
    F a;
    g(&a, 32);
    if (!canon(&a, 1)) ok = 0, a = F0;
    return a * R2;
  }
  u64 c() {
    u64 n = 0;
    g(&n, 1);
    if (n == 255) ok = 0;
    if (n > 252) {
      int l = n == 253 ? 2 : 4;
      u64 m = n == 253 ? 253 : 65536;
      n = 0;
      g(&n, l);
      if (n < m) ok = 0;
    }
    return n;
  }
};
// X = transparent part of a transaction. Drivers without delivery slots model it by xin (the number of a coinbase coin,
// spendable once), xn (the value taken, at most that of the coin) and xa (its key and signature)
static const u64 LISTED = 0x70716e0001ULL;  // the one branch in the device's table
static u64 BRANCH = LISTED;                 // the chain's branch; only a test of the device changes it
static int MEMO = 0;      // bytes of one delivery slot (opaque here), fixed by the branch
const i64 SUBS = 100000;  // block subsidy
struct Xo {
  u64 v = 0, kind = 1;
  Id h = {};
  bool operator==(const Xo& o) const { return !memcmp(this, &o, sizeof o); }
};
struct Xi {
  Id prev = {};
  Xo o;
  By pk, sig;
};
static Id xh(const By& pk) {
  return b2("PQnode-KeyHash", pk.data(), pk.size());
}  // kind 1 = address script (hash of a key)
struct Xd {
  std::vector<Xi> i;
  std::vector<Xo> o;
  u64 lock = 0, exp = 0;
  bool in() const { return i.size(); }
  bool rng() const {
    u64 a = 0, b = 0;
    for (auto& x : i)
      if (x.o.v > MAXM || (a += x.o.v) > MAXM) return 0;
    for (auto& x : o)
      if (x.v > MAXM || (b += x.v) > MAXM) return 0;
    return 1;
  }
  i64 net() const {
    i64 s = 0;
    for (auto& x : i) s += x.o.v;
    for (auto& x : o) s -= x.v;
    return s;
  }
  Id eff() const {
    By b;
    pc(b, i.size());
    for (auto& x : i) pb(b, &x.prev, 32);
    pc(b, o.size());
    for (auto& x : o) pb(b, &x, sizeof x);
    pb(b, &lock, 8);
    pb(b, &exp, 8);
    return b2("PQnode-XEffect", b.data(), b.size());
  }
  Id amt() const {
    By b(1, 0);
    for (auto& x : i) pb(b, &x.o, sizeof x.o);
    return b2("PQnode-XAmounts", b.data(), b.size());
  }
};
static int CTL = -1;
typedef std::array<Id, 2> Hv;
static Id half0(const unsigned char* s) { return b2("PQnode-Slot0", s, 8); }
static Id half1(const unsigned char* s) {
  By b;
  pb(b, s + 8, 8);
  Id c = b2("PQnode-SlotCt", s + 16, CTL);
  pb(b, &c, 32);
  pb(b, s + 16 + CTL, MEMO - 16 - CTL);
  return b2("PQnode-Slot1", b.data(), b.size());
}
static Id mktx(u64 br, i64 vbal, const std::vector<F>& a, const std::vector<Hv>& h, const Xd& X) {
  By b;
  pb(b, &vbal, 8);
  b.push_back(a.size() / 4);
  for (auto& x : a) pf(b, x);
  Id d[3] = {b2("PQnode-Core", b.data(), b.size())};
  b.clear();
  for (auto& x : h) {
    Id s = b2("PQnode-Slot", &x, 64);
    pb(b, &s, 32);
  }
  d[1] = b2("PQnode-Slots", b.data(), b.size());
  d[2] = X.eff();
  b.clear();
  pb(b, &br, 8);
  pb(b, d, 96);
  return b2("PQnode-TxId", b.data(), b.size());
}
static bool NOAMT;
static Id mksig(const Id& t, const Xd& X, u64 i) {
  Id x[3] = {t, NOAMT ? Id{} : X.amt()};
  memcpy(x + 2, &i, 8);
  return b2("PQnode-TxSig", x, 72);
}
static Id opt(const Id& t, u64 i) {
  Id x[2] = {t};
  memcpy(x + 1, &i, 8);
  return b2("PQnode-OutPoint", x, 40);
}
static bool (*xver)(const Xi&, const Id&) = [](const Xi& x, const Id& d) {
  return coin::verify(x.pk, d.data(), x.sig);
};
struct Bu {
  Xd X;
  int state = 2;
  i64 vbal = 0;
  std::vector<F> a;
  By memo;
  u64 xin = 0;
  i64 xn = 0;
  Xi xa; /* key and signature of the X input; xn = X in - X out */
  std::vector<F> tg;
  u64 fee = 0, x = 0;
  F cmF, anc;
  std::vector<Id> gst;
  By proof;  // a = (a_1..a_n,a_F)
  int n() const { return a.size() - 1; }
  By eff() const {
    By b;
    pb(b, &vbal, 8);
    b.push_back(a.size() / 4);
    for (auto& x : a) pf(b, x);
    pb(b, memo.data(), memo.size());
    return b;
  }
  By prv() const {
    By b;
    for (auto& x : tg) pf(b, x);
    pb(b, &fee, 8);
    pf(b, cmF);
    pb(b, &x, 4);
    return b;
  }
  By trl() const {
    By b;
    if (state == 1) {
      pf(b, anc);
      pc(b, gst.size());
      for (auto& x : gst) pb(b, &x, 32);
      pc(b, proof.size());
      pb(b, proof.data(), proof.size());
    }
    return b;
  }
  By ser() const {
    By b(1, state);
    for (auto&& x : {eff(), prv(), trl()}) pb(b, x.data(), x.size());
    return b;
  }
  Id txid() const {
    if (CTL >= 0) {
      std::vector<Hv> h;
      for (size_t j = 0; j < a.size() / 4; j++) h.push_back({half0(&memo[j * MEMO]), half1(&memo[j * MEMO])});
      return mktx(BRANCH, vbal, a, h, X);
    }
    By b = eff();
    pb(b, &xin, 8);
    pb(b, &xn, 8);
    pb(b, &BRANCH, 8);
    return b2("PQnode-TxId", b.data(), b.size());
  }
  F m() const {
    Id t = txid();
    if (CTL >= 0) return id2f(mksig(t, X, ~0ULL));
    return id2f(b2("PQnode-TxSig", &t, 32));
  }
  Id auth() const {
    By b(1, state), p = prv(), t = trl();
    pb(b, p.data(), p.size());
    for (auto& x : X.i) pb(b, x.pk.data(), x.pk.size()), pb(b, x.sig.data(), x.sig.size());
    pb(b, xa.pk.data(), xa.pk.size()), pb(b, xa.sig.data(), xa.sig.size());
    Id h = b2("PQnode-Stamp", t.data(), t.size());
    pb(b, &h, 32);
    return b2("PQnode-TxAuth", b.data(), b.size());
  }
  Id vid() const {
    By b = prv();
    Id t = txid();
    pb(b, &t, 32);
    return b2("PQnode-Version", b.data(), b.size());
  }
  F broot() const { return Hn(G_BD, {m(), Dof(a.data(), a.size()), fi(vbal), fu(a.size())}); }
  F froot() const { return Hn(G_FEE, {a.back(), fu(fee), cmF, fu(x)}); }
  void roots(std::vector<F>& r) const {
    for (int i = 0; i < n(); i++) r.push_back(dgof(a[i], tg[2 * i], tg[2 * i + 1], x));
    r.push_back(froot());
    r.push_back(broot());
  }
  void strip() {
    state = 2;
    gst.clear();
    proof.clear();
    anc = F0;
  }
};
#ifndef XG_
#define XG_ 1  // divides x+1 (64 at full size)
#endif
// many 4-word hashes of one tag at once (x: n rows of 4 words), lanes = independent calls
static void HnN(int g, const F* x, size_t n, F* o) {
  const int Bk = 128;
  static F s[2][5][Bk], y[Bk], t[Bk], on[Bk];
  if (on[0] != F1)
    for (auto& v : on) v = F1;
  F tg = tagF(TAGS[g]) + RC[4];
  auto sb = [&](F* d, const F* a, int m) {
    vmul(t, a, a, m);
    vmul(t, t, t, m);
    vmul(d, t, a, m);
  };
  for (size_t b = 0; b < n; b += Bk) {
    int c = std::min<size_t>(Bk, n - b), m = (c + 7) & ~7, p = 0, k = 0;
    for (int j = 0; j < m; j++) {
      for (int i = 0; i < 4; i++) s[0][i][j] = x[4 * (b + std::min(j, c - 1)) + i] + RC[i];
      s[0][4][j] = tg;
    }
    auto full = [&](int no, int nc) {
      for (int i = 0; i < 5; i++) sb(s[p][i], s[p][i], m);
      k += 5;
      const F* a[6] = {s[p][0], s[p][1], s[p][2], s[p][3], s[p][4], on};
      for (int i = 0; i < no; i++) {
        F w[6];
        memcpy(w, MX + 5 * i, 160);
        w[5] = RCZ[std::min(k + i, 95)];
        vlin(s[!p][i], a, w, 5 + (i < nc), m, 1, 0);
      }
      p = !p;
    };
    for (int r = 0; r < 4; r++) full(5, r < 3 ? 5 : 1);
    for (int r = 0; r < 56; r++) {
      sb(y, s[p][0], m);
      k++;
      const F* a[6] = {s[p][1], s[p][2], s[p][3], s[p][4], y, on};
      F w[6];
      memcpy(w, PV + 4 * r, 128);
      w[4] = MX[0];
      w[5] = RCZ[k];
      vlin(s[p][0], a, w, 6, m, 1, 0);
      for (int i = 0; i < 4; i++) vaxpy(s[p][i + 1], s[p][i + 1], y, PU[4 * r + i], m);
    }
    {
      const F* a[5] = {s[p][1], s[p][2], s[p][3], s[p][4], on};
      for (int i = 0; i < 4; i++) {
        F w[5];
        memcpy(w, PH + 4 * i, 128);
        w[4] = RCZ[k + 1 + i];
        vlin(s[!p][i + 1], a, w, 5, m, 1, 0);
      }
      memcpy(s[!p][0], s[p][0], 32 * m);
      p = !p;
    }
    for (int r = 0; r < 4; r++) full(r < 3 ? 5 : 1, r < 3 ? 5 : 0);
    memcpy(o + b, s[p][0], 32 * c);
  }
}
static void rootsN(const std::vector<const Bu*>& v, std::vector<F>& r) {
  size_t n = v.size();
  if (n < 4) {
    for (auto u : v) u->roots(r);
    return;
  }
  std::vector<F> x, d(n, F0), o;
  auto go = [&](int g) {
    o.resize(x.size() / 4);
    HnN(g, x.data(), o.size(), o.data());
    x.clear();
  };
  auto A = [&](std::initializer_list<F> y) { x.insert(x.end(), y); };
  for (auto u : v)
    for (int i = 0; i < u->n(); i++) A({u->a[i], u->tg[2 * i], u->tg[2 * i + 1], fu(u->x)});
  go(G_DG);
  r.insert(r.end(), o.begin(), o.end());
  for (auto u : v) A({u->a.back(), fu(u->fee), u->cmF, fu(u->x)});
  go(G_FEE);
  r.insert(r.end(), o.begin(), o.end());
  for (size_t k = 0;; k += 3) {
    std::vector<int> id;
    for (size_t j = 0; j < n; j++) {
      auto& a = v[j]->a;
      if (k < a.size())
        id.push_back(j), A({d[j], a[k], k + 1 < a.size() ? a[k + 1] : F0, k + 2 < a.size() ? a[k + 2] : F0});
    }
    if (id.empty()) break;
    go(G_D);
    for (size_t j = 0; j < id.size(); j++) d[id[j]] = o[j];
  }
  for (size_t j = 0; j < n; j++) A({v[j]->m(), d[j], fi(v[j]->vbal), fu(v[j]->a.size())});
  go(G_BD);
  r.insert(r.end(), o.begin(), o.end());
}
static const char* bparse(const By& b, u64 xin, Bu& u) {
  Rd r{b};
  u = Bu();
  u.xin = xin;
  u.state = 0;
  r.g(&u.state, 1);
  r.g(&u.vbal, 8);
  u64 n = 0;
  r.g(&n, 1);
  u64 l = n * MEMO;
  n = 4 * n - 1;
  if (n > 239 || u.state < 1 || u.state > 2) return "shape";
  for (u64 i = 0; i <= n; i++) u.a.push_back(r.f());
  u.memo.resize(l);
  r.g(u.memo.data(), l);
  for (u64 i = 0; i < 2 * n; i++) u.tg.push_back(r.f());
  r.g(&u.fee, 8);
  u.cmF = r.f();
  r.g(&u.x, 4);
  if (u.state == 1) {
    u.anc = r.f();
    l = r.c();
    if (l > 8191) return "shape";
    u.gst.resize(l);
    r.g(u.gst.data(), 32 * l);
    for (u64 i = 1; i < l; i++)
      if (!(u.gst[i - 1] < u.gst[i])) return "order";
    l = r.c();
    if (l > b.size()) return "shape";
    u.proof.resize(l);
    r.g(u.proof.data(), l);
  }
  if (!r.ok || r.o != b.size()) return "format";
  if (u.fee > MAXM || u.vbal > (i64)MAXM || u.vbal < -(i64)MAXM) return "range";
  if (u.x >= (1ULL << 32) - EL || (u.x + 1) % XG_) return "expiry";
  {
    std::set<Id> z;
    for (auto& x : u.a)
      if (!z.insert(f2id(x)).second) return "descriptor repeated";
  }
  return 0;
}
#ifndef CHUNK
#define CHUNK 3712
#endif
struct Tick {
  F prev, name, lh, anc;
  u64 e;
  int k;
  std::vector<F> tg;
  F w[8];
};  // k=0 chunk of index e; k=1 end of block: e = closed indices, w = the eight words
#ifdef GAPS
const unsigned long long CKB = (NMQ ? 55000000 : 1ULL << 2 * (CD - 5)) / (EL + 192);
#else
const unsigned long long CKB = (1ULL << 2 * CD) / (EL + GAP);
#endif
static u64 LDEL;
enum { L_ABSENT, L_UNLISTED, L_TWICE, L_ANC, L_AGE, L_WIN, L_W0, L_W1, L_PROOF, L_POOL, L_XIN, L_OLD, L_N };
static bool lon(int c) { return !(LDEL >> c & 1); }
static const char* (*chkproof)(const By&, const F* hdr, const F* set);
static double tL[4];  // roots, proof, window, names
static void fastroots(F* s, const F* r, int n) {
  if (n < 200) return proots(s, r, n);
  if (n <= 4096) return roots2(s, r, n);
  static F a[4200], b[4200];
  roots2(a, r, n / 2);
  roots2(b, r + n / 2, n - n / 2);
  pmul(s, a, n / 2, b, n - n / 2);
}
static void expect(const std::vector<F>& r, F* s) {
  memset(s, 0, 32 * 8192);
  fastroots(s, r.data(), r.size());
}
#ifdef STAMPRULE
static std::map<Id, u64> EOB;
static u64 CURX, EXPST;
static u64 canv(const std::map<Id, u64>& m, const F& a, u64 x, int n) {
  if (n < 1) return 0;
  if (a == F0) return 16 * n;
  auto k = m.find(f2id(a));
  if (k == m.end()) return 0;
  u64 s = k->second + GAP - x;
  return s < 1 || s > GAP || (k->second + HG_ - 1) % HG_ ? 0 : 16 * (8192 * ((s + HG_ - 1) / HG_) + n);
}  // 0: not a travelling form; k->second = block of the anchor + 1
#endif
struct Led {
  u64 h = 0;
  F anc = Hn(G_X4, {fu(BRANCH)});
  i64 pool = 0, subsidy = SUBS;
  std::vector<Tick> tk;
  std::vector<F> sc, Tj;
  std::map<Id, u64> eob, fwd, bas;
  std::set<u64> xs;
  std::vector<Xo> xc;
  std::map<Id, Xo> ut;
  i64 paid =
      0;  // h = next height; sc[j] side chain of index j, Tj[j] = T_j; fwd, bas: value -> index whose close ends it
  F& side(u64 j) {
    while (sc.size() <= j) sc.push_back(Hn(G_X0, {fu(sc.size())}));
    return sc[j];
  }
#ifdef GAPS
  std::vector<std::shared_ptr<File>> fl;
  By lb;
  F T(i64 j) const { return j < 0 ? Hn(G_X4, {fi(j)}) : j < (i64)Tj.size() ? Tj[j] : unfiled(); }
  void fileup(u64 j) {
    VF b;
    for (auto& t : tk)
      if (!t.k && t.e == j) b.insert(b.end(), t.tg.begin(), t.tg.end());
    auto f = std::make_shared<File>();
    f->sort(b);
    f->lf = id2f(b2("PQnode-File", f->k.data(), 32 * f->k.size()));
    f->lh = Hn(G_LEAF, {f->lf, root(j)});
    f->tree();
    fl.push_back(f);
    Tj.push_back(filed(T((i64)j - 1), j, f->rt, f->lh));
  }
#else
  F T(i64 j) const { return j < 0 ? Hn(G_X4, {fi(j)}) : Tj[j]; }
#endif
  std::map<u64, VF> nm;  // chunk names of each epoch
  std::map<u64, F> rc;   // and the root of their tree
  F root(i64 j) {
    if (!rc.count(j))
#ifdef VALTREE
      rc[j] = rtree(nm[j]);
#else
      rc[j] = ctree(nm[j]);
#endif
    return rc[j];
  }
  Id bh = {};  // hash of the newest block: parent, the anchor BEFORE it, wtxids; proof of work is not modelled
  std::vector<F> bks;
  F bk(u64 j) const { return bks[j]; }
#ifdef GAPS
#ifdef STAMPRULE
  void mark() {
    i64 n = h / EL;
    pb(lb, &pool, 8);
    Tick c = {anc,
              F0,
              F0,
              F0,
              (u64)n,
              1,
              {},
              {anc, fu(n), T(n - 1), T(n - 2), root(n - 1), root(n), root(n + 1),
               id2f(b2("PQnode-Lists", lb.data(), lb.size()))}};
    lb.clear();
    c.anc = Hn(G_EP, c.w, 8);
    tk.push_back(c);
    eob[f2id(anc = c.anc)] = h;
    EOB[f2id(anc)] = h;
  }
  Led() { mark(); }
#else
  void mark() {
    i64 n = h / EL;
    pb(lb, &pool, 8);
    Tick c = {anc,
              F0,
              F0,
              F0,
              (u64)n,
              1,
              {},
              {anc, fu(n), T(n - 1), T(n - 2), root(n - 1), root(n), root(n + 1),
               id2f(b2("PQnode-Lists", lb.data(), lb.size()))}};
    lb.clear();
    c.anc = Hn(G_EP, c.w, 8);
    tk.push_back(c);
    eob[f2id(anc = c.anc)] = h;
  }
  Led() { mark(); }
#endif
  void end(By b = {}) {
    h++;
    if (h >= EL + LAG && (h - LAG) % EL == 0) fileup((h - LAG) / EL - 1);
    mark();
  }
  void to(u64 t) {
    while (h < t) end();
  }
#else
#ifdef STAMPRULE
  void mark() {
    i64 n = Tj.size();
    F y[3] = {can(side(n)), can(side(n + 1)), raw(pool)};
    Tick c = {
        anc,    F0,
        F0,     F0,
        (u64)n, 1,
        {},     {anc, fu(n), T(n - 1), T(n - 2), root(n - 1), root(n), root(n + 1), id2f(b2("PQnode-Sides", y, 72))}};
    c.anc = Hn(G_EP, c.w, 8);
    tk.push_back(c);
    eob[f2id(anc = c.anc)] = h;
    EOB[f2id(anc)] = h;
  }
  Led() { mark(); }
#else
  void mark() {
    i64 n = Tj.size();
    F y[3] = {can(side(n)), can(side(n + 1)), raw(pool)};
    Tick c = {
        anc,    F0,
        F0,     F0,
        (u64)n, 1,
        {},     {anc, fu(n), T(n - 1), T(n - 2), root(n - 1), root(n), root(n + 1), id2f(b2("PQnode-Sides", y, 72))}};
    c.anc = Hn(G_EP, c.w, 8);
    tk.push_back(c);
    eob[f2id(anc = c.anc)] = h;
  }
  Led() { mark(); }
#endif
  void end(By b = {}) {
    pb(b, &bh, 32);
    pf(b, anc);
    bh = b2("PQnode-Block", b.data(), b.size());
    h++;
    if (h % EL == 0) {
      i64 j = h / EL - 1;
      bks.push_back(id2f(bh));
      Tj.push_back(sclose(T(j - 1), j, side(j), Hn(G_LEAF, {bk(j), root(j)})));
    }
    mark();
  }
  void to(u64 t) {
    while (h < t) end();
  }
#endif
  bool has(const std::map<Id, u64>& m, const F& x) const {
    auto k = m.find(f2id(x));
    return k != m.end() && k->second >= h >> LGE;
  }
  void absorb(std::vector<F> t, u64 e) {
    std::sort(t.begin(), t.end(), ltF);
    int k = (t.size() + CHUNK - 1) / CHUNK;
    for (int i = 0; i < k; i++) chunk(&t[t.size() * i / k], t.size() * (i + 1) / k - t.size() * i / k, e);
  }
  void chunk(const F* t, int n, u64 e) {
    static F s[4200];
    if (NMQ) memset(s, 0, sizeof s), fastroots(s, t, n);
    if (NMQ && n >= 255) {
      if (!admc(s)) {
        chunk(t, n / 2, e);
        chunk(t + n / 2, n - n / 2, e);
        return;
      }
    } /* column cap */
    {
      Tick c;
      c.tg.assign(t, t + n);
      By b;
      for (auto& x : c.tg) pf(b, x);
      c.lh = id2f(b2("PQnode-ChunkList", b.data(), b.size()));
      c.name = NMQ ? nameof(s, 0) : ctree(c.tg, 0, 0, 5);
      c.prev = anc;
      c.e = e;
      c.k = 0;
      c.anc = F0;
      nw.push_back(c);
    }
  }
  std::vector<Tick> nw;
  void file() {
    for (auto& c : nw) {
#ifdef GAPS
      pb(lb, &c.e, 4);
      pf(lb, c.lh);
#else
      side(c.e) = Hn(G_ST, {side(c.e), fu(c.e), c.name, c.lh});
#endif
      nm[c.e].push_back(c.name);
      rc.erase(c.e);
      tk.push_back(c);
    }
  }
  void filler(int n, u64 seed) {
    std::vector<F> t;
    for (int i = 0; i < n; i++) t.push_back(hashF("other traffic", seed << 20 | i));
    extra = t;
  }
  std::vector<F> extra;  // other users' filed values, added to the next block under index h>>LGE
#ifdef STAMPRULE
  const char* stamp(const Bu& u, const std::vector<const Bu*>& c) const {
    auto k = eob.find(f2id(u.anc));
    if (lon(L_ANC) && k == eob.end()) return "anchor unknown";
    if (lon(L_OLD) && k != eob.end() && k->second && k->second + 2 * EL + GAP <= h) return "anchor too old";
    double t = now();
    std::vector<F> r;
    {
      auto a = c;
      a.push_back(&u);
      rootsN(a, r);
    }
    if (r.size() > 8191) return "stamp full";
    static F s[8192];
    expect(r, s);
    F hd[16] = {fu(T_STAMP), u.anc};
    EXPST = canv(eob, u.anc, u.x, r.size());
    for (auto x : c)
      if (x->x != u.x) EXPST = 0;
    tL[0] += now() - t;
    t = now();
    const char* w = lon(L_PROOF) ? chkproof(u.proof, hd, s) : 0;
    tL[1] += now() - t;
    return w;
  }
#else
  const char* stamp(const Bu& u, const std::vector<const Bu*>& c) const {
    auto k = eob.find(f2id(u.anc));
    if (lon(L_ANC) && k == eob.end()) return "anchor unknown";
    if (lon(L_OLD) && k != eob.end() && k->second && k->second + 2 * EL + GAP <= h) return "anchor too old";
    double t = now();
    std::vector<F> r;
    {
      auto a = c;
      a.push_back(&u);
      rootsN(a, r);
    }
    if (r.size() > 8191) return "stamp full";
    static F s[8192];
    expect(r, s);
    F hd[16] = {fu(T_STAMP), u.anc};
    tL[0] += now() - t;
    t = now();
    const char* w = lon(L_PROOF) ? chkproof(u.proof, hd, s) : 0;
    tL[1] += now() - t;
    return w;
  }
#endif
  struct Mint {
    F pk;
    u64 v;
    unsigned char d[16];
  };
  Nt minted(const Mint& m, int i) const {
    u64 x[7] = {h, (u64)i, m.v};
    F c = can(m.pk);
    memcpy(x + 3, &c, 32);
    return {id2f(b2("PQnode-MintRcm", x, 56)), m.pk, fu(m.v), id2f(b2("PQnode-MintPsi", x, 56))};
  }
  std::vector<Mint> mints;
  std::vector<Xo> cbo;
  Id cbpt(u64 k) const {
    return opt(b2("PQnode-Coinbase", &h, 8), k);
  }  // coinbase of the next block: mints, transparent outputs and their outpoints
  const char* block(const std::vector<Bu>& in,
                    int apply = 1) { /* 1 append, 0 full check, -1 pool test at the next height */
    std::vector<Bu> v(in.size());
    std::map<Id, int> ix, tkn;
    std::set<Id> all, us;
    for (size_t i = 0; i < in.size(); i++) {
      if (auto w = bparse(in[i].ser(), in[i].xin, v[i])) return w;
      v[i].xn = in[i].xn;
      v[i].xa = in[i].xa;
      if (CTL >= 0) {
        auto& X = v[i].X = in[i].X;
        if (!X.rng()) return "X sum";
        v[i].xn = X.net();
        v[i].xin = 0;
        if (!X.in() && (X.lock || X.exp)) return "lock";
        if ((X.exp && h > X.exp) || h < X.lock) return "X expiry";
        Id t = v[i].txid();
        for (size_t k = 0; k < X.i.size(); k++) {
          auto q = ut.find(X.i[k].prev);
          if (q == ut.end() || !us.insert(q->first).second) return "prevout";
          if (NOAMT) v[i].xn += q->second.v - X.i[k].o.v;
          else if (!(q->second == X.i[k].o)) return "prevout data";
          if (xh(X.i[k].pk) != q->second.h || !xver(X.i[k], mksig(t, X, k))) return "X signature";
        }
      }
      if (v[i].xn < -(i64)MAXM || v[i].xn > (i64)MAXM || v[i].vbal + v[i].xn < 0 ||
          (v[i].xn > 0 && !v[i].xin && !v[i].X.in()))
        return "phi";
      if (!all.insert(v[i].txid()).second) return "txid repeated";
      if (v[i].state == 2) ix[v[i].txid()] = i;
    }
    for (auto& u : v)
      if (u.state == 1) {
        std::vector<const Bu*> c;
        for (auto& x : u.gst) {
          auto k = ix.find(x);
          if (k == ix.end()) {
            if (lon(L_ABSENT)) return "listed, absent";
            continue;
          }
          if (tkn[x]++ && lon(L_TWICE)) return "listed twice";
          c.push_back(&v[k->second]);
        }
        if (auto w = stamp(u, c)) return w;
      }
    if (lon(L_UNLISTED)) {
      size_t n = 0;
      for (auto& u : v) n += u.state == 2;
      if (n != tkn.size()) return "unlisted";
    }
    double t = now();
    std::map<u64, std::vector<F>> g;
    std::map<Id, u64> nf, nb;
    std::set<u64> x;
    __int128 p = pool, cb = subsidy;
    for (auto& u : v) {
      if (lon(L_AGE) && (h > u.x || h + GAP <= u.x)) return "outside its life";
      u64 j = u.x >> LGE;
      for (int i = 0; i <= u.n(); i++) {
        bool z = i == u.n();
        F a = z ? u.cmF : u.tg[2 * i], b = z ? a : u.tg[2 * i + 1];
        if (lon(L_W0) && !z && (has(fwd, a) || has(nf, a))) return "tg0 in Fwd";
        if (lon(L_WIN) && (has(fwd, b) || has(nf, b))) return "tg1 in Fwd";
        if (lon(L_W1) && !z && (has(bas, b) || has(nb, b))) return "tg1 in Base";
        nf[f2id(b)] = j + 1;
        if (!z && j * EL > h) nb[f2id(a)] = j - 1;
        g[j].push_back(a);
      }
      p -= u.vbal + (i64)u.fee;
      cb += (__int128)u.xn + u.vbal + (i64)u.fee;
      if (u.vbal + (i64)u.fee <= 0 && !u.xin && !u.X.in()) return "no funds";
      if (u.xin && (u.xin > xc.size() || u.xn > (i64)xc[u.xin - 1].v)) return "prevout";
      if (u.xin && (xh(u.xa.pk) != xc[u.xin - 1].h || !xver(u.xa, mksig(u.txid(), u.X, 0)))) return "X signature";
      if (u.xin && lon(L_XIN) && (xs.count(u.xin) || !x.insert(u.xin).second)) return "input spent";
    }
    for (auto& y : cbo)
      if (y.v > MAXM || (cb -= y.v) < 0) return "coinbase";
    if (mints.size() > 16) return "mints";
    for (size_t i = 0; i < mints.size(); i++) {
      if (!mints[i].v || mints[i].v > MAXM || (cb -= mints[i].v) < 0) return "mints";
      p += mints[i].v;
      F c = cmof(minted(mints[i], i));
      if (has(fwd, c) || has(nf, c)) return "mints";
      nf[f2id(c)] = (h >> LGE) + 1;
      g[h >> LGE].push_back(c);
    }
    if (lon(L_POOL) && p < 0) return "pool";
    tL[2] += now() - t;
    if (apply < 0) return 0;
    t = now();
    nw.clear();
    if (extra.size()) {
      auto& z = g[h >> LGE];
      z.insert(z.end(), extra.begin(), extra.end());
    }
    for (auto& y : g) {
      size_t n = nw.size();
      absorb(y.second, y.first);
      if (nw.size() - n > std::min(8192ULL, CKB)) return "chunks";
    }
    if (!apply) return 0;
    for (size_t k = 0; k < cbo.size(); k++)
      if (CTL >= 0) ut[cbpt(k)] = cbo[k];
      else xc.push_back(cbo[k]);
    cbo.clear();
    mints.clear();
    extra.clear();
    pool = p;
    xs.insert(x.begin(), x.end());
    for (auto& y : us) ut.erase(y);
    for (auto& u : v) {
      paid += u.vbal + u.xn + u.fee;
      if (u.X.o.size()) {
        Id t = u.txid();
        for (size_t k = 0; k < u.X.o.size(); k++) ut[opt(t, k)] = u.X.o[k];
      }
    }
    for (auto& y : nf) fwd[y.first] = y.second;
    for (auto& y : nb) bas[y.first] = y.second;
    file();
    By ids;
    for (auto& u : v) {
      Id x[2] = {u.txid(), u.auth()};
      pb(ids, x, 64);
    }
    end(ids);
    tL[3] += now() - t;
    return 0;
  }
  int find(const F& c, int from = 0) const {
    for (size_t i = from; i < tk.size(); i++)
      for (auto& x : tk[i].tg)
        if (x == c) return i;
    return -1;
  }
};
