// driver layer: the same scenario code runs on ideal objects (default) or on the node (-DREAL)
#pragma once
#include "ledger.h"
#ifdef REAL
#include "node_api.h"
#include "seal.h"
typedef Obj O;
static F* HD(const O& o) { return o.hd(); }
static F* ST(const O& o) { return (F*)o.set; }
#else
static bool step(int, const App&) { return 0; }
typedef Mo O;
static F* HD(const O& o) { return (F*)o.h; }
static F* ST(const O& o) { return (F*)o.s; }
#endif
struct Tm {
  std::vector<double> t;
  size_t b = 0;
};
static std::map<std::string, Tm> TT;
static std::vector<std::string> TO_;
static void rec(const char* l, double s, size_t b = 0) {
  if (!l) return;
  if (!TT.count(l)) TO_.push_back(l);
  TT[l].t.push_back(s * 1e3);
  if (b) TT[l].b = b;
}
static void table() {
  for (auto& l : TO_) {
    auto v = TT[l].t;
    std::sort(v.begin(), v.end());
    printf("%-44s n %3zu  %7.2f / %7.2f ms", l.c_str(), v.size(), v[0], v[v.size() / 2]);
    if (TT[l].b) printf("  %zu B", TT[l].b);
    puts("");
  }
}
static u64 rc_;
static F rnd() { return seeded_field("coins", ++rc_); }
static int REPS = 1, FID, FIX, FLN, NODES;
static bool FORCE;
static double TSUM;
static std::map<const O*, By> WIRE;
static std::vector<O*> pool_;
static size_t pn_;
static O* nO() {
  if (pn_ == pool_.size()) pool_.push_back(al<O>(1));
  return pool_[pn_++];
}
struct Fr {
  size_t n = pn_;
  ~Fr() { pn_ = n; }
};  // frame allocator
struct Err {
  const char* e;
};
#ifdef STAMPRULE
#ifdef REAL
static u64 STV(const O* o) { return o ? lo64(o->G1[MO + M_CNT]) : 0; }
#else
static u64 STV(const O* o) { return o ? o->st : 0; }
#endif
static i64 WST = -1;
static bool ist(O* a) { return a && HD(*a)[0] == fu(T_STAMP); }  // WST: tests set the next node's stamp
static u64 priv(Sw& p, O* a, O* b) {
  u64 x = a ? STV(a) + 1 : 0, y = b ? STV(b) + 1 : 0;
  switch (p.id) {
    case S_ID:
    case S_DROP: return ist(a) ? x : std::max<u64>(x, 60);
    case S_INGEST:
    case S_ACT1:
    case S_ACTOUT:
    case S_LIFT:
    case S_UNMERGE:
    case S_UNANC: return x;
    case S_ROUTE: return wv<WRoute>(p).sp == F1 ? 0 : std::max(x, y);
    case S_MERGE: return std::max(x, y);
    case S_PMERGE: return b ? 0 : x;
    case S_FLUSH:
    case S_PCLOSE: return y;
    case S_JOIN:
    case S_SIG: return ist(a) ? x : 0;
    case S_STORE:
    case S_TJOIN:
    case S_PAIR:
    case S_STRETCHEXT:
    case S_STRETCHJOIN: return 62;
  } /* evidence: mode P at 62, slim at 63 */
  return 0;
}
static int P2P;  // 1: point-to-point channel, one version's roots: 3 lower (room for a coat and its one retry)
static u64 trav(const F* h, const F* s) {
  if (h[0] != fu(T_STAMP)) return h[0] == fu(T_PCL) ? 8191 : 63;
  int n = pdeg(s);
  u64 c = canv(EOB, h[1], CURX, n);
  return !c || !P2P ? c : n > 241 ? 0 : c - 3;
}
static void setst(Sw& p, O* a, O* b, int rel) {
  static F h[16], s[8192];
  MST[1] = STV(a);
  MST[2] = STV(b);
  p.st = priv(p, a, b);
  if (WST >= 0) p.st = WST, WST = -1;
  else if (rel) {
    mk::run(p, a ? HD(*a) : 0, a ? ST(*a) : 0, b ? HD(*b) : 0, b ? ST(*b) : 0, h, s);
    if (u64 t = trav(h, s)) p.st = t - 1;
  }
  MST[0] = p.st;
}
static int RETRY = 1, NRT;
static void (*spy)(Sw&, O*, O*) = 0;
static const char* go0(const char* l, Sw& p, O* a, O* b, O& o, int rel) {
  if (spy) spy(p, a, b);
  static char m[64];
  static F h[16], s[8192];
  NODES += 1 + rel;
  setst(p, a, b, rel);
#else
static int RETRY = 1, NRT;
static void (*spy)(Sw&, O*, O*) = 0;
static const char* go0(const char* l, Sw& p, O* a, O* b, O& o, int rel) {
  if (spy) spy(p, a, b);
  static char m[64];
  static F h[16], s[8192];
  NODES += 1 + rel;
#endif
#ifdef REAL
#ifdef STOCK
  const char* e = 0;
  std::vector<double> tv;
  for (int r = 0; r < (l ? REPS : 1); r++) {
    double t = now();
    int x = 0;
    mk::FAST = l && !FORCE;
    if (mk::FAST && p.s3) memcpy(s, p.s3, sizeof s);
    else if (!FORCE && (p.id == S_SIG || p.id == S_KEC)) memset(s, 0, sizeof s), s[0] = F1;
    else x = mk::run(p, a ? HD(*a) : 0, a ? ST(*a) : 0, b ? HD(*b) : 0, b ? ST(*b) : 0, h, s, mk::FAST);
    if (mk::FAST) x = 0;
    mk::FAST = 0;
    if (x && !FORCE) {
      FID = p.id, FIX = mk::C.fidx, FLN = x;
      sprintf(m, "step %d check %d line %d", p.id, FIX, x);
      return m;
    }
#else
  const char* e = 0;
  std::vector<double> tv;
  for (int r = 0; r < (l ? REPS : 1); r++) {
    double t = now();
    int x = 0;
    mk::FAST = l && !FORCE;
    if (mk::FAST && p.s3) memcpy(s, p.s3, sizeof s);
    else if (mk::FAST && p.id >= S_SIG) memset(s, 0, sizeof s), s[0] = F1;
    else x = mk::run(p, a ? HD(*a) : 0, a ? ST(*a) : 0, b ? HD(*b) : 0, b ? ST(*b) : 0, h, s, mk::FAST);
    if (mk::FAST) x = 0;
    mk::FAST = 0;
    if (x && !FORCE) {
      FID = p.id, FIX = mk::C.fidx, FLN = x;
      sprintf(m, "step %d check %d line %d", p.id, FIX, x);
      return m;
    }
#endif
#ifdef STAMPRULE
    force = x;
    {
      F tp = rnd();
      e = rprove(p, a, b, s, o, rel, tp);
      for (int k = 1; k < 9 && rel && !x && ((e && !strcmp(e, "bottom")) || (k == 1 && !e && getenv("REBOT"))); k++)
        NRT++, e = rprove(p, a, b, s, o, rel, tp + fu(k));
    } /* bottom: same inputs, counter in the tape */
    if (e && rel && RETRY && strstr(e, "admissible")) {
      static O* y = al<O>(1);
      NRT++;
      static Sw z;
      z.st = p.st;
      p.st = priv(p, a, b);
      if (!(e = rprove(p, a, b, s, *y, 0, F0))) e = rprove(z, y, 0, s, o, 1, rnd());
      p.st = z.st;
    } /* refused as the blind node: run it public-mode in private, release by identity */
    force = 0;
    t = now() - t;
    rec(l, t);
    tv.push_back(t);
    if (e) return e;
    if (x) {
      if ((e = Decide(o))) return "forced object rejected";
    }
  }
#else
    force = x;
    {
      F tp = rnd();
      e = rprove(p, a, b, s, o, rel, tp);
      for (int k = 1; k < 9 && rel && !x && ((e && !strcmp(e, "bottom")) || (k == 1 && !e && getenv("REBOT"))); k++)
        NRT++, e = rprove(p, a, b, s, o, rel, tp + fu(k));
    } /* bottom: same inputs, counter in the tape */
    if (e && rel && RETRY && strstr(e, "admissible")) {
      static O* y = al<O>(1);
      NRT++;
      static Sw z;
      if (!(e = rprove(p, a, b, s, *y, 0, F0))) e = rprove(z, y, 0, s, o, 1, rnd());
    } /* refused as the blind node: run it public-mode in private, release by identity */
    force = 0;
    t = now() - t;
    rec(l, t);
    tv.push_back(t);
    if (e) return e;
    if (x) {
      if ((e = Decide(o))) return "forced object rejected";
    }
  }
#endif
  std::sort(tv.begin(), tv.end());
  TSUM += tv[tv.size() / 2];
  Obj* c[2] = {a ? a : DUM, b ? b : DUM};
  WIRE[&o] = pack(o, rel ? OA->Uy : c[0]->Uy, c[1]->Uy, 1);
  if (l) TT[l].b = WIRE[&o].size() - 32 * (len(o.set) + len(o.set + 4096));
  return 0;
#else
#ifdef STAMPRULE
  int x = mk::run(p, a, b, o);
  o.st = p.st;
  o.sl = 0;
  if (!x) return 0;
  FID = p.id, FIX = mk::C.fidx, FLN = x;
  sprintf(m, "step %d check %d line %d", p.id, FIX, x);
  return m;
#else
  int x = mk::run(p, a, b, o);
  if (!x) return 0;
  FID = p.id, FIX = mk::C.fidx, FLN = x;
  sprintf(m, "step %d check %d line %d", p.id, FIX, x);
  return m;
#endif
#endif
}
static bool FGN = 1;
static void go(const char* l, Sw& p, O* a, O* b, O& o, int rel = 0) {
  int d = p.id;
  if (rel && FGN &&
      (d == S_PART || d == S_PMERGE || d == S_PCLOSE || d == S_MERGE || d == S_LIFT || d == S_UNMERGE ||
       (d == S_FLUSH && b) || ((d == S_JOIN || d == S_SIG) && a && HD(*a)[0] == fu(T_STAMP)))) {
#ifdef REAL
    if (d != S_UNMERGE && d != S_LIFT) {
      if (auto e = go0(l, p, a, b, o, rel)) throw Err{e};
      return;
    } /* A is padded; a large set goes by P, Rel(Id) */
#endif
    static O* y = al<O>(1);
    static Sw z;
    std::string s = l ? l : "";
    s = s.substr(0, s.find(" + release")) + " (P)";
    go(l ? strdup(s.c_str()) : 0, p, a, b, *y, 0);
    go(l ? "  Rel(Id)" : 0, z, y, 0, o, 1);
    return;
  }
  if (auto e = go0(l, p, a, b, o, rel)) throw Err{e};
}
static O* go(const char* l, Sw& p, O* a, O* b, int rel = 0) {
  O* o = nO();
  go(l, p, a, b, *o, rel);
  return o;
}
static Sw& S_(int id) {
  static Sw p[4];
  static int k;
  Sw& q = p[k++ & 3];
  memset(&q, 0, sizeof q);
  q.id = id;
  return q;
}
// proof bytes: first byte 0 = seal (blocks), 1 = mergeable object without its set, 2 = its slim form (mempool,
// hand-offs)
#ifdef REAL
#include "slim.h"
static std::map<std::string, By> SLW;
static bool ANYS;
static bool pubty(const F* h) { return h[0] == fu(T_STRETCH) || h[0] == fu(T_PCL) || h[0] == fu(T_TREE); }
static bool SLIM = !getenv("NOSLIM");
static double tSL;
#endif
#ifndef REAL
static bool ANYS;
#endif
static O* LAST;
static By wire(const O& o) {
  By b(1, 1);
#ifdef REAL
#ifdef STOCK
  if (SLIM) {
    auto& x = SLW[std::string((char*)o.sc, 32)];
    if (x.empty()) {
      static O* t;
      if (!t) {
        t = al<O>(1);
        ssetup();
        TRUST = !FORCE;
      }
      for (int r = 0; r < REPS; r++) {
        double s = now();
        if (auto e = Slim((O&)o, 0, *t, x, 0, !ANYS && !pubty(o.hd()))) {
          static int dp;
          if (strcmp(e, "not slim") || dp > 7) throw Err{e};
          NRT++;
          dp++;
          By z = wire(*go(0, S_(S_ID), (O*)&o, 0, 1));
          dp--;
          x.assign(z.begin() + 1, z.end());
          break;
        } /* release again */
        rec("  slim (node + pack)", tSL = now() - s, x.size());
      }
    }
    b[0] = 2;
    pb(b, x.data(), x.size());
    return b;
  }
#elif defined STAMPRULE
  if (SLIM) {
    auto& x = SLW[std::string((char*)o.sc, 32)];
    if (x.empty()) {
      static O* t;
      if (!t) {
        t = al<O>(1);
        ssetup();
        TRUST = !FORCE;
      }
      for (int r = 0; r < REPS; r++) {
        double s = now();
        static int dp;
        if (auto e = getenv("RESLIM") && !dp && !ANYS ? "not slim"
                                                      : Slim((O&)o, STV(&o) + 1, *t, x, 0, !ANYS && !pubty(o.hd()))) {
          if (strcmp(e, "not slim") || dp > 7) throw Err{e};
          NRT++;
          dp++;
          By z = wire(*go(0, S_(S_ID), (O*)&o, 0, 1));
          dp--;
          x.assign(z.begin() + 1, z.end());
          break;
        } /* release again */
        rec("  slim (node + pack)", tSL = now() - s, x.size());
      }
    }
    b[0] = 2;
    pb(b, x.data(), x.size());
    return b;
  }
#else
  if (SLIM) {
    auto& x = SLW[std::string((char*)o.sc, 32)];
    if (x.empty()) {
      static O* t;
      if (!t) {
        t = al<O>(1);
        ssetup();
        TRUST = !FORCE;
      }
      for (int r = 0; r < REPS; r++) {
        double s = now();
        static int dp;
        if (auto e =
                getenv("RESLIM") && !dp && !ANYS ? "not slim" : Slim((O&)o, 0, *t, x, 0, !ANYS && !pubty(o.hd()))) {
          if (strcmp(e, "not slim") || dp > 7) throw Err{e};
          NRT++;
          dp++;
          By z = wire(*go(0, S_(S_ID), (O*)&o, 0, 1));
          dp--;
          x.assign(z.begin() + 1, z.end());
          break;
        } /* release again */
        rec("  slim (node + pack)", tSL = now() - s, x.size());
      }
    }
    b[0] = 2;
    pb(b, x.data(), x.size());
    return b;
  }
#endif
  auto& w = WIRE[&o];
  pb(b, w.data(), w.size() - 32 * (len(o.set) + len(o.set + 4096)));
#else
#ifdef STAMPRULE
  pb(b, o.h, 512);
  Id x = b2("m", o.s, sizeof o.s);
  pb(b, &x, 32);
  {
    u64 t = o.st + !o.sl;
    pb(b, &t, 8);
  } /* the slim Id */
#else
  pb(b, o.h, 512);
  Id x = b2("m", o.s, sizeof o.s);
  pb(b, &x, 32);
#endif
#endif
  return b;
}
static bool NOREL;
static By sealed(const char* l, O& o0) {
  By b(1, 0);
  O* op = &o0;
#ifdef REAL
#ifdef STAMPRULE
  if ((o0.G1[MO + M_MB] == F0 || STV(op) != TOP) && !NOREL)
    WST = TOP, op = go(l ? "miner: release before the seal" : 0, S_(S_ID), op, 0, 1);
  O& o = *op;
  By s;
  for (int r = 0; r < (l ? std::min(REPS, 3) : 1); r++) {
    double t = now();
    s = seal(o, pubof(o, 1));
    rec(l, now() - t, s.size());
  }
  pb(b, s.data(), s.size());
#else
  if (o0.G1[MO + M_MB] == F0 && !NOREL) op = go(l ? "miner: release before the seal" : 0, S_(S_ID), op, 0, 1);
  O& o = *op;
  By s;
  for (int r = 0; r < (l ? std::min(REPS, 3) : 1); r++) {
    double t = now();
    s = seal(o, pubof(o, 1));
    rec(l, now() - t, s.size());
  }
  pb(b, s.data(), s.size());
#endif
#else
#ifdef STAMPRULE
  if (STV(op) != TOP && !NOREL) WST = TOP, op = go(0, S_(S_ID), op, 0, 1);
  b = wire(*op);
  b[0] = 0;
#else
  b = wire(o0);
  b[0] = 0;
#endif
#endif
  return b;
}
static bool INBLK, ADM;
static const char* chk_(const By& b, const F* h, const F* s) {
  if (b.size() < 2 || b[0] > 2 || (INBLK && b[0])) return "proof form";
  if (!LAST) LAST = al<O>(1);
#ifdef REAL
#ifdef STAMPRULE
  if (b[0] && b[0] != 1 + SLIM) return "proof form";
  By w(b.begin() + 1, b.end());
  if (!b[0]) {
    Pub p;
    memcpy(p.hdr, h, 512);
    p.cnt = fu(TOP);
    p.set = s;
    return checkseal(w, p);
  }
  if (b[0] < 2)
    for (int c = 0; c < 2; c++) pu(w, s + 4096 * c, len(s + 4096 * c));
  double t = now();
  const char* e = b[0] < 2 ? unpack(w, *LAST) : SC ? unslim(w, *LAST, s, !pubty(h)) : "proof form";
  rec(b[0] < 2 ? "  unpack" : "  unslim", now() - t);
  t = now();
  if (!e) e = b[0] > 1 && !pubty(h) ? DecideS(*LAST) : Decide(*LAST);
  if (!e && b[0] > 1) SLW[std::string((char*)LAST->sc, 32)] = w;
  rec("  decide", now() - t);
  if (!e && ADM) {
    t = now();
    e = Admit(*LAST);
    rec("  admit", now() - t);
  }
  WIRE[LAST] = w;
  return e                                                                    ? e
         : h[0] == fu(T_STAMP) && (b[0] > 1 ? SC : LAST)->G1[MO + M_MB] == F0 ? "not a release"
         : memcmp(h, HD(*LAST), 512)                                          ? "header"
         : (!EXPST || (b[0] > 1 && SC->G1[MO + M_CNT] != fu(EXPST - 1)) ||
            LAST->G1[MO + M_CNT] != fu(EXPST) - LAST->G1[MO + M_MB])
             ? "stamp value"
             : 0;
#else
  if (b[0] && b[0] != 1 + SLIM) return "proof form";
  By w(b.begin() + 1, b.end());
  if (!b[0]) {
    Pub p;
    memcpy(p.hdr, h, 512);
    p.cnt = F0;
    p.set = s;
    return checkseal(w, p);
  }
  if (b[0] < 2)
    for (int c = 0; c < 2; c++) pu(w, s + 4096 * c, len(s + 4096 * c));
  double t = now();
  const char* e = b[0] < 2 ? unpack(w, *LAST) : SC ? unslim(w, *LAST, s, !pubty(h)) : "proof form";
  rec(b[0] < 2 ? "  unpack" : "  unslim", now() - t);
  t = now();
  if (!e) e = b[0] > 1 && !pubty(h) ? DecideS(*LAST) : Decide(*LAST);
  if (!e && b[0] > 1) SLW[std::string((char*)LAST->sc, 32)] = w;
  rec("  decide", now() - t);
  if (!e && ADM) {
    t = now();
    e = Admit(*LAST);
    rec("  admit", now() - t);
  }
  WIRE[LAST] = w;
  return e                                                                    ? e
         : h[0] == fu(T_STAMP) && (b[0] > 1 ? SC : LAST)->G1[MO + M_MB] == F0 ? "not a release"
         : memcmp(h, HD(*LAST), 512)                                          ? "header"
                                                                              : 0;
#endif
#else
#ifdef STAMPRULE
  if (b.size() != 553) return "proof form";
  Id x = b2("m", s, 32 * 8192);
  if (memcmp(&b[1], h, 512) || memcmp(&b[513], &x, 32)) return "proof";
  memcpy(LAST->h, h, 512);
  memcpy(LAST->s, s, 32 * 8192);
  memcpy(&LAST->st, &b[545], 8);
  LAST->sl = 1;
  return (b[0] ? EXPST != LAST->st : LAST->st != TOP + 1) ? "stamp value" : 0;
#else
  if (b.size() != 545) return "proof form";
  Id x = b2("m", s, 32 * 8192);
  if (memcmp(&b[1], h, 512) || memcmp(&b[513], &x, 32)) return "proof";
  memcpy(LAST->h, h, 512);
  memcpy(LAST->s, s, 32 * 8192);
  return 0;
#endif
#endif
}
#ifdef STAMPRULE
static O* recv(const char* l, O& o) {
  By w = wire(o);
  EXPST = trav(HD(o), ST(o));
  double t = now();
  ADM = 1;
  auto e = chk_(w, HD(o), ST(o));
  ADM = 0;
  if (e) throw Err{e};
  rec(l, now() - t, w.size());
  TSUM += now() - t;
  O* r = nO();
  memcpy(r, LAST, sizeof(O));
  WIRE[r] = WIRE[LAST];
  return r;
}  // through the wire format
#else
static O* recv(const char* l, O& o) {
  By w = wire(o);
  double t = now();
  ADM = 1;
  auto e = chk_(w, HD(o), ST(o));
  ADM = 0;
  if (e) throw Err{e};
  rec(l, now() - t, w.size());
  TSUM += now() - t;
  O* r = nO();
  memcpy(r, LAST, sizeof(O));
  WIRE[r] = WIRE[LAST];
  return r;
}  // through the wire format
#endif
static const char* blk(Led& L, const std::vector<Bu>& v, bool ap = 1) {
  INBLK = 1;
  auto e = L.block(v, ap);
  INBLK = 0;
  return e;
}
static void (*twk)(Sw&) = 0;  // tests edit the step input
// ---- public roles
static O* facts(const char*, const char*, const Led&, struct Plan&, O**, int, bool, O*, int);
static O* stretch(const char* l, const Led& L, int nb, int per = 1, int back = 0) {
  std::vector<int> t;
  for (int i = L.tk.size() - 1; (int)t.size() < nb + back; i--)
    if (L.tk[i].k) t.push_back(i);
  t.erase(t.begin(), t.begin() + back);
  O* c = 0;
  while (t.size()) {
    Sw& p = S_(S_STRETCHEXT);
    auto& w = wv<WStretch>(p);
    w.start = L.tk[t.back()].prev;
    for (int k = 0; k < 24; k++) w.b[k][1] = fu(k);
    for (int k = 0; k < 6; k++)
      for (int j = 0; j < per && t.size(); j++) {
        memcpy(w.b[SPT * k + j], L.tk[t.back()].w, 256);
        w.fl[SPT * k + j] = F1;
        t.pop_back();
      }
    if (twk) twk(p);
    c = go(l, p, c, 0);
  }
  return c;
}  // nb blocks ending back blocks below the tip, a member every per blocks
static O* stretchjoin(const char* l, O* a, O* b, int k = 3) {
  Sw& p = S_(S_STRETCHJOIN);
  for (int i = 0; i < 4; i++) wv<WGen>(p).fl[i] = fu(k >> i & 1);
  return go(l, p, a, b);
}
static O* one1(const char* l, int id, O* a, O* b = 0, int rel = 0) { return go(l, S_(id), a, b, rel); }
static O* merge(const char* l, O* a, O* b, int rel = 0) {
  Sw& p = S_(S_MERGE);
  wv<WGen>(p).x = HD(*a)[1] == F0 ? HD(*b)[1] : HD(*a)[1];
  if (twk) twk(p);
  return go(l, p, a, b, rel);
}
static bool LEFT;
static WGen LW;
static O* flush(const char* l, O* a, O* b = 0, int rel = 0, F x = F0) {
  Sw& p = S_(S_FLUSH);
  auto& w = wv<WGen>(p);
  w.o[1].th = F1;
  w.o[2].th = -F1;
  w.x = a && HD(*a)[1] != F0 ? HD(*a)[1] : b && HD(*b)[1] != F0 ? HD(*b)[1] : x;
  for (int i = 0; a && i < 6; i++) w.fl[i] = fu(HD(*a)[AC_R + i] != F0);
  if (LEFT) {
    LEFT = 0;
    w.ex = LW.ex;
    w.f = LW.f;
    for (int i = 0; i < 4; i++)
      if (LW.b[i] == F1) {
        w.b[i] = w.fl[2 + i] = F1;
        if (i < 3) w.o[i] = LW.o[i];
      }
  }
  if (twk) twk(p);
  return go(l, p, a, b, rel);
}
static O* unmerge(const char* l, O* a, const std::vector<F>& keep, const std::vector<F>& drop, int rel = 0) {
  static F s[2][8192];
  double t = now();
  expect(keep, s[0]);
  expect(drop, s[1]);
  if (l) rec("  unmerge: roots to coefficients", now() - t);
  Sw& p = S_(S_UNMERGE);
  p.s3 = s[0];
  p.s2 = s[1];
  wv<WGen>(p).x = F1;
  if (twk) twk(p);
  return go(l, p, a, 0, rel);
}
static O* unanc(const char* l, O* a, const Bu& u, int fee = 0) {
  Sw& p = S_(S_UNANC);
  auto& w = wv<WGen>(p);
  w.k = fu(fee);
  F x[2][4] = {{u.m(), Dof(u.a.data(), u.a.size()), fi(u.vbal), fu(u.a.size())},
               {u.a.back(), fu(u.fee), u.cmF, fu(u.x)}};
  memcpy(w.y, x[fee], 128);
  return go(l, p, a, 0);
}
// ---- wallet
struct Acct {
  F ak, nk;
  int t, n;
  u64 id;
  void* k;
};
struct Held {
  Acct* c;
  F rcm, bl, psi;
  u64 v;
  F cm() const { return cmof({rcm, pkof_(c->ak, c->nk, bl), fu(v), psi}); }
};
static Held minto(Led& L, Acct& a, u64 v) {
  F bl = rnd();
  L.mints.push_back({pkof_(a.ak, a.nk, bl), v});
  Nt n = L.minted(L.mints.back(), L.mints.size() - 1);
  return {&a, n.rcm, bl, n.psi, v};
}  // a coinbase mint to a in the next block
static coin::Key coinkey(u64 id) {
  unsigned char s[32];
  member_seed(s, id, 255);
  return coin::keygen(s);
}
static const coin::Key& miner() {
  static coin::Key k = coinkey(0);
  return k;
}
static void signcoin(Bu& u, const coin::Key& k = miner()) {
  unsigned char h[32];
  seeded_bytes(h, "coin hedge", u.xin);
  u.xa.pk = k.pub;
  u.xa.sig = coin::sign(k, mksig(u.txid(), u.X, 0).data(), h);
}  // the miner's transparent key
static void coins(Led& L, int n, u64 v) {
  L.cbo.assign(n, {v, 1, xh(miner().pub)});
  if (auto e = blk(L, {})) throw Err{e};
}  // a block whose coinbase pays n transparent coins
struct Plan {
  std::vector<WSp> sp;
  std::vector<u64> e0;
  std::vector<WOu> ou;
  WFe fe;
  std::vector<WOp> q;
  std::vector<int> src, who;
  std::vector<Held> got;
  Bu u;  // q,src,who by list position; src: i spend, 100+j output, -1 fee slot; who = party
  F com = F0, flo = F0;
  F msg(int w) const { return msgof(u.m(), mask(w), com, flo); }
  void head(WPart& w, int k) const {
    for (int i = 0; i < 24; i++) w.q[i].x[0] = w.a[i] = fu(i + 1); /* idle calls differ */
    w.m = u.m();
    w.mask = mask(k);
    w.com = com;
    w.flo = flo;
  }
  F mask(int w) const {
    F s = F0;
    for (int i = q.size() - 1; i >= 0; i--) s = s + s + fu(who[i] == w);
    return s;
  }
#ifdef STAMPRULE
  void fill(u64 x_, u64 fee) {
    u64 e = x_ >> LGE;
    u.x = CURX = x_;
    fe.fee = fu(fee);
    u.fee = fee;
    u.cmF = cmof(noteF(fe));
    u.tg.clear();
    for (int i = 0; i < u.n(); i++) {
      F x, y;
      int s = src[i];
      if (s < 100) {
        F k = q[i].x[1];
        x = nfof(k, e);
        y = nfof(k, e + 1);
      } else x = q[i].x[1], y = noteO(ou[s - 100]).psi;
      u.tg.push_back(x);
      u.tg.push_back(y);
    }
    got.back().v = lo64(fe.w) - fee;
    if (u.xin) signcoin(u);
  }
};
#else
  void fill(u64 x_, u64 fee) {
    u64 e = x_ >> LGE;
    u.x = x_;
    fe.fee = fu(fee);
    u.fee = fee;
    u.cmF = cmof(noteF(fe));
    u.tg.clear();
    for (int i = 0; i < u.n(); i++) {
      F x, y;
      int s = src[i];
      if (s < 100) {
        F k = q[i].x[1];
        x = nfof(k, e);
        y = nfof(k, e + 1);
      } else x = q[i].x[1], y = noteO(ou[s - 100]).psi;
      u.tg.push_back(x);
      u.tg.push_back(y);
    }
    got.back().v = lo64(fe.w) - fee;
    if (u.xin) signcoin(u);
  }
};
#endif
struct In {
  Held h;
  int who;
};
struct Ou {
  Acct* c;
  u64 v;
  int who;
};
static Plan plan(const Led& L, std::vector<In> in, std::vector<Ou> out, std::vector<Acct*> pa, u64 w, u64 cap, i64 vbal,
                 u64 xin = 0, u64 life = EL) {
  Acct* chg = pa[0];
  Plan P;
  std::vector<std::pair<F, int>> k;
  std::vector<WOp> q;
  std::vector<int> s, wh;
  for (auto& x : in) {
    int t = L.find(x.h.cm());
    u64 e0 = t < 0 ? L.h >> LGE : L.tk[t].e;
    P.sp.push_back({x.h.rcm, x.h.c->nk, x.h.c->ak, x.h.bl, fu(x.h.v), x.h.psi, rnd(), fu(L.h + life)});
    P.e0.push_back(e0);
    q.push_back(opS(P.sp.back(), e0));
    s.push_back(P.sp.size() - 1);
    wh.push_back(x.who);
  }
  for (auto& x : out) {
    F bl = rnd();
    P.ou.push_back({pa[x.who]->ak, rnd(), pkof_(x.c->ak, x.c->nk, bl), fu(x.v), rnd()});
    q.push_back(opO(P.ou.back()));
    s.push_back(99 + P.ou.size());
    wh.push_back(x.who);
    P.got.push_back({x.c, P.ou.back().rcm, bl, noteO(P.ou.back()).psi, x.v});
  }
  for (size_t i = 0; i < q.size(); i++) k.push_back({aof(q[i]), i});
  std::sort(k.begin(), k.end(), [](auto& a, auto& b) { return ltF(a.first, b.first); });
  for (auto& x : k) {
    P.u.a.push_back(x.first);
    P.q.push_back(q[x.second]);
    P.src.push_back(s[x.second]);
    P.who.push_back(wh[x.second]);
  }
  F bl = rnd();
  P.fe = {rnd(), chg->ak, rnd(), pkof_(chg->ak, chg->nk, bl), fu(cap), fu(w), F0, fu(L.h + life)};
  P.q.push_back(opF(P.fe));
  P.u.a.push_back(aof(P.q.back()));
  P.src.push_back(-1);
  P.who.push_back(0);
  P.got.push_back({chg, P.fe.rcm, bl, P.u.a.back(), w});
  P.u.vbal = vbal;
  P.u.xin = xin;
  P.u.xn = -vbal;
  P.u.memo.resize(MEMO * P.q.size() / 4);
  for (auto& x : P.u.memo) x = lo64(rnd());
  return P;
}
// action facts of party who (-1: all) at the tip. notes[i] = NOTE object of an old input, null for a new note. fee=0
// leaves the fee fact to close()
static int OL = -1;
static bool TWO = 1;
static F OANC;
#ifdef STOCK
static O* acts(const char* l, const Led& L, Plan& P, O** notes, int who = -1, bool fee = 1, O** st = 0, bool fl = 0) {
  std::vector<int> a, o;
  for (int i = 0; i < P.u.n(); i++)
    if (who < 0 || P.who[i] == who) {
      int s = P.src[i];
      (s > 99 ? o : a).push_back(s % 100);
    }
  std::sort(a.begin(), a.end());
  O* c = 0;
  int n = 0;
  static F ck[8192];
  auto& B_ = L.tk.back();
  int lt = -1;
#else
static O* acts(const char* l, const Led& L, Plan& P, O** notes, int who = -1, bool fee = 0, O** st = 0, bool fl = 0) {
  std::vector<int> a, o;
  for (int i = 0; i < P.u.n(); i++)
    if (who < 0 || P.who[i] == who) {
      int s = P.src[i];
      (s > 99 ? o : a).push_back(s % 100);
    }
  std::sort(a.begin(), a.end());
  O* c = 0;
  int n = 0;
  static F ck[8192];
  auto& B_ = L.tk.back();
  int lt = -1;
#endif
  auto in = [&](Sw& p, int s, int h) -> O* {
    auto& w = wv<WAct>(p);
    auto& x = (h ? w.s2 : w.s) = P.sp[s];
    auto& q = w.n[h];
    O* r = notes ? notes[s] : 0;
    int t = r ? -1 : std::max(1, L.find(cmof({x.rcm, pkof_(x.ak, x.nk, x.bl), x.v, x.psi})));
#ifdef VALTREE
    if (!r) {
      auto& k = L.tk[t];
      double t0 = now();
      auto& v = L.nm.at(k.e);
      vpath(v, std::find(v.begin(), v.end(), k.name) - v.begin(), k.tg,
            cmof({x.rcm, pkof_(x.ak, x.nk, x.bl), x.v, x.psi}), &q.p);
      if (k.e + 1 - B_.e < 3) q.r[k.e + 1 - B_.e] = F1;
      if (l) rec("  chunk tree and path", now() - t0, 32 * k.tg.size()), TSUM += now() - t0;
    } else ctree({F0, fu(h)}, 0, &q.p);
    return r;
#endif
    if (!h) memset(ck, 0, sizeof ck), ck[0] = F1, p.s3 = ck;
    if (!r && h && t == lt) w.pl[0][0] = F1;
    else if (!r) {
      auto& k = L.tk[t];
      double t0 = now();
      fastroots(ck + 4096 * h, k.tg.data(), k.tg.size());
      auto& v = L.nm.at(k.e);
      ctree(v, std::find(v.begin(), v.end(), k.name) - v.begin(), &q.p);
      if (k.e + 1 - B_.e < 3) q.r[k.e + 1 - B_.e] = F1;
      if (l) rec("  chunk roots to coefficients", now() - t0, 32 * k.tg.size()), TSUM += now() - t0;
    }
    if (r || (h && t == lt)) {
      static WPath z[2];
      if (z[h].c[0][0] == F0) ctree({F0, fu(h)}, 0, z + h);
      q.p = z[h];
    }
    lt = t;
    return r;
  };
  OL = -1;
  while (a.size() || o.size() || fee) {
    if (!A2O && SJN && !fl && !fee && a.empty() && o.size() == 1 && n < 4) {
      OL = o[0];
      break;
    } /* close() proves it */
    if (fl && a.empty() && o.size() < 4 && n + o.size() < 6) {
      memset(&LW, 0, sizeof LW);
      LEFT = 1;
      LW.f.dl = LW.ex = fu(P.u.x);
      for (size_t j = 0; j < o.size(); j++) LW.o[2 - j] = P.ou[o[j]], LW.b[2 - j] = F1;
      if (fee) LW.f = P.fe, LW.b[3] = F1;
      break;
    } /* the caller's Flush proves the rest */
    int id = a.size() > 1 && !c && TWO && (CD <= PA2 || (notes && notes[a[a.size() - 2]])) ? S_ACT2
             : a.size()                                                                    ? S_ACT1
                                                                                           : S_ACTOUT;
    Sw& p = S_(id);
    auto& w = wv<WAct>(p);
    O* r = 0;
    for (int i = 0; i < 3; i++) w.o[i].th = fu(i);
    w.f.dl = w.x = fu(P.u.x);
    memcpy(w.bk, B_.w, 256);
    w.prev = c ? HD(*c)[1] : OANC;
    if (id == S_ACT2) {
      c = in(p, a.back(), 0);
      a.pop_back();
      r = in(p, a.back(), 1);
      a.pop_back();
      n = 2;
      if (A2O && o.size()) {
        w.o[0] = P.ou[o.back()];
        o.pop_back();
        w.pl[0][1] = F1;
        n = 3;
      }
    } else {
      for (int i = 0; i < n; i++) w.pl[i][0] = F1;
      if (id == S_ACT1) {
        r = in(p, a.back(), 0);
        a.pop_back();
        w.pl[n++][1] = F1;
      }
      for (int j = 0; j < (id == S_ACT1 ? 2 : 3) && o.size() && n < 6; j++) {
        w.o[j] = P.ou[o.back()];
        o.pop_back();
        w.pl[n++][2 + j] = F1;
      }
      if (fee && a.empty() && o.empty() && n < 6) {
        w.f = P.fe;
        w.pl[n++][5] = F1;
        fee = 0;
      }
    }
    if (twk) twk(p);
    c = go(l ? id == S_ACT2   ? c && r   ? "wallet: Act2 (old, old)"
                                : c || r ? "wallet: Act2 (old, new)"
                                         : "wallet: Act2 (new, new)"
               : id == S_ACT1 ? "wallet: Act1"
                              : "wallet: ActOut"
             : 0,
           p, c, r);
    if ((n == 6 || (fl && n < 4 && n + o.size() > 5)) && (a.size() || o.size() || fee)) {
      if (n < 4) {
        memset(&LW, 0, sizeof LW);
        LEFT = 1;
        LW.f.dl = LW.ex = fu(P.u.x);
        for (int j = std::max(0, n - 2); j < 3; j++) LW.o[j] = P.ou[o.back()], LW.b[j] = F1, o.pop_back();
      }
      *st = flush(l ? "wallet: Flush" : 0, c, *st, 0, F0);
      c = 0;
      n = 0;
    }
  }
  return c;
}
static O* facts(const char* l, const char* l2, const Led& L, Plan& P, O** n, int who = -1, bool fee = 1, O* on = 0,
                int rel = 0) {
  O* c = acts(l, L, P, n, who, fee, &on, 1);
  return flush(l2, c, on, rel);
}  // a stamp of action and fee facts, merged onto on
static void joinw(WPart& w, Plan& P, O* a) {
  P.head(w, 0);
  for (size_t i = 0; i < P.q.size(); i++) w.q[i] = P.q[i];
  if (a && HD(*a)[0] == fu(T_ACTS))
    for (int i = 0; i < 5; i++) w.fl[i] = fu(HD(*a)[AC_R + i] != F0);
}
static O* join(const char* l, Plan& P, O* a, O* ok, int rel = 0) {
  Sw& p = S_(S_JOIN);
  joinw(wv<WPart>(p), P, a);
  if (twk) twk(p);
  return go(l, p, a, ok, rel);
}
struct Ed {
  F s, r;
};
typedef std::vector<Ed> Es;
static void edw(WEd& w, const Es& a, const Es& b, int pd) {
  for (int i = 0; i < 9; i++) {
    auto& v = i < 3 ? a : b;
    size_t j = i < 3 ? i : i - 3;
    w.s[i] = fu(i + 1);
    if (j < v.size()) w.s[i] = v[j].s, w.r[i] = v[j].r, w.f[i] = F1;
  }
  w.pd = fu(pd);
}
static O* pmerge(const char* l, O* a, O* b, int pd = 0, const Es& x = {}, const Es& y = {}, int rel = 0) {
  Sw& p = S_(S_PMERGE);
  edw(wv<WEd>(p), x, y, pd);
  if (twk) twk(p);
  return go(l, p, a, b, rel);
}
static O* pclose(const char* l, Plan& P, O* a, O* s = 0, int rel = 0) {
  Sw& p = S_(S_PCLOSE);
  auto& w = wv<WGen>(p);
  w.y[0] = P.u.m();
  w.y[1] = P.com;
  w.y[2] = P.flo;
  if (twk) twk(p);
  return go(l, p, a, s, rel);
}
static O* part(const char* l, Plan& P, int who, O* ok, int rel = 0, int per = 8, const Es& ea = {}, const Es& eb = {}) {
  O* c = 0;
  int n = P.q.size();
  for (int b = 0; b < n; b += 3 * per) {
    Sw& p = S_(S_PART);
    auto& w = wv<WPart>(p);
    w.n1 = fu(n);
    P.head(w, who);
    w.fin = fu(b + 3 * per >= n);
    for (int i = b; i < n && i < b + 3 * per; i++) {
      w.en[(i - b) / 3] = F1;
      w.a[i - b] = P.u.a[i];
      if (i == n - 1)
        for (int j = i - b + 1; j % 3; j++) w.a[j] = F0;
      if (P.who[i] == who) w.q[i - b] = P.q[i];
    }
    {
      auto& y = wv<WPx>(p);
      bool z = b + 3 * per >= n;
      edw(y.e, z ? ea : Es(), z ? eb : Es(), z && ea.size() + eb.size());
      y.ex = fu(P.flo == F0 || w.mask == P.com);
    }
    if (twk) twk(p);
    c = go(l, p, c, c ? 0 : ok, rel && b + 3 * per >= n);
  }
  return c;
}
static Bu stamped(Bu u, O* o, std::vector<const Bu*> gst, bool seal, const char* l = 0) {
  u.state = 1;
  u.anc = HD(*o)[1];
  u.gst.clear();
  for (auto x : gst) u.gst.push_back(x->txid());
  std::sort(u.gst.begin(), u.gst.end());
  u.proof = seal ? sealed(l, *o) : wire(*o);
  return u;
}
#ifdef STOCK
#include "driver_stock.h"
#else
#include "driver_authority.h"
#endif
#ifdef GAPS
#include "driver_gaps.h"
#else
#include "driver_sync.h"
#endif
static void init() {
  setup();
#ifdef REAL
  wsetup();
  sealsetup();
  rinit();
#endif
  chkproof = chk_;
}
