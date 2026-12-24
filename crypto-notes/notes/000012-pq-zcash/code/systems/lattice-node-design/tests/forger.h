// A prover that ignores its own refusals and may change what it has computed. Build with -DREAL -DHOOKS.
#pragma once
#include "circuit.h"
#include <functional>

// Takes the place of the prover's filter on the fold's challenges.
static bool (*wanted)(const int8_t*);
static bool capped(const int8_t* c) { return cfil(c); }
static bool filter(const int8_t* c) { return wanted ? wanted(c) : capped(c); }
#define cfil filter

enum { R_PAIR = 29, R_WORDS, R_MARK, R_NAMED, R_COLUMNS, R_NORM, R_NONE };  // R_NONE stays unregistered
enum { T_TEST = 40, T_MARK };
#define TEST_RULES "test_rules.h"
#define ULTAB "cdcadddedmbgbaacaaadddddddg--ddddca"  // the table of node_api.h, continued for these rules
#include "driver.h"
#include <unistd.h>

typedef std::vector<F> Poly;
static Poly from_roots(const std::vector<F>& r) {
  Poly s(8192);
  expect(r, s.data());
  return s;
}
// One step to prove: the rule with its witness, the children and the output set.
struct Request {
  Sw p = {};
  Obj* child[2];
  Poly set = from_roots({}), free2;
  Request(int id, Obj* a = 0, Obj* b = 0) : child{a, b} { p.id = id; }
  Request& out(const F* s) { return set.assign(s, s + 8192), *this; }
  Request& out(const Poly& s) { return set = s, *this; }
};
static Request id(Obj* a) { return Request(S_ID, a).out(a->set); }
// A stamp with no children. With a value, its set holds the root of one output.
static Request leaf(const F& anchor, const F* value = 0, const F& rcm = F1) {
  Request r(S_FLUSH);
  auto& w = wv<WGen>(r.p);
  w.o[1].th = F1, w.o[2].th = -F1, w.x = anchor;
  if (value) w.b[0] = w.fl[2] = F1, w.o[0].v = *value, w.o[0].rcm = rcm;
  static F h[16];
  mk::run(r.p, 0, 0, 0, 0, h, r.set.data());
  return r;
}
static Request merge(Obj* a, Obj* b) {
  Request r(S_MERGE, a, b);
  wv<WGen>(r.p).x = a->hd()[ST_ANC] == F0 ? b->hd()[ST_ANC] : a->hd()[ST_ANC];
  pmul(r.set.data(), a->set, pdeg(a->set), b->set, pdeg(b->set));
  return r;
}
// A chunk with no children, whose header hashes the names of its two columns.
static Request chunk(const Poly& s, bool low = 1) {
  Request r(S_INGEST);
  wv<WIngest>(r.p).g0 = fu(low), wv<WIngest>(r.p).g1 = F1;
  return r.out(s);
}

static std::function<void(At, void*, void*)> HOOK;
static u64 STREAM;    // the masks of a step come from this stream
static bool STOPPED;  // set if a step asks for a new run
// One step in mode P (0), A (1) or B (2), with no pads and without parsing the children. Clears the hook and the
// patches.
static void forge(const Request& r, Obj& o, int mode = 0) {
  static const unsigned char key[32] = {7};
  App q = {};
  if (mode < 2) {
    q.ty = r.p.id, q.cnt = r.p.st, q.d1 = q.d2 = 1, q.os = r.set.data(), q.ul = ULT[r.p.id] & 3;
    if (r.free2.size()) q.s2 = r.free2.data();
  }
  Obj* c[2] = {r.child[0] ? r.child[0] : DUM, r.child[1] ? r.child[1] : DUM};
  int f[2] = {r.child[0] != 0, r.child[1] != 0};
  force = 1, CUR = &r.p, MD = mode, o.hc = 0;
  hook = HOOK ? +[](At w, void* a, void* b) { HOOK(w, a, b); } : 0;
  RG.seed(key, STREAM + mode);
  const char* e = prove(c, f, q, o);
  if (e && !strcmp(e, "restart"))
    STOPPED = 1;
  else if (e && strcmp(e, "A overflow"))
    printf("(the forger stopped: %s) ", e);
  force = 0, CUR = 0, MD = 0, hook = 0, HOOK = 0, wanted = 0, o.hu = o.pk = 0;
  PT.clear();
}
// A release of x by the identity, for any x.
static void release(Obj* x, Obj& o) {
  static Obj* inner = al<Obj>(1);
  u64 keep = STREAM;
  bool before = STOPPED;
  do {
    STOPPED = 0, STREAM += 1 << 20;
    forge(id(x), *inner, 1);
    if (!STOPPED) forge(id(inner), o, 2);
  } while (STOPPED);
  STREAM = keep, STOPPED = before;
}
// Recomputes every wire from the cells and the patches of Q, with the table of rule i scaled by t[i].
static void reevaluate(const F* t) {
  static F lane[NR], zero[NXL];
  for (int i = 0; i < NR; i++) lane[i] = B.E[i * SE + 15];
  for (auto& l : Lp) l = lane;
  Lk = zero;  // no rule used here reads a free column
  memset(MXV, 0, 32 * NMX);
  rfwd(lane, t);
  B.fwd(B.v, [&](int i, int s) {
    if (s < SE) return B.E[i * SE + s];
    F x = s < S ? fu(B.Q[i] >> (s - SE) & 1) : fu(s == S ? B.Q[i] & (~0ULL >> 2) : B.Q[i] >> 62);
    for (auto& p : PT)
      if (p.j == jQ && p.i == i) {
        if (s < S && p.u == s - SE) x += p.d;
        if (s >= S && (p.u > 61) == (s > S)) x += fu(1ULL << p.u % 62) * p.d;
      }
    return x;
  });
}
static void reevaluate(int id) {
  F t[NID] = {};
  if (id >= 0) t[id] = F1;
  reevaluate(t);
}
// Re-records the circuit without the checks in the mask.
static void rebuild(u64 deleted) {
  DEL = deleted;
  shape();
  wsetup();
  sealsetup();
}
static const char* verdict(const char* e) { return e ? e : "accepted"; }
static const char* final_proof(const Obj& o) { return checkseal(seal(o, pubof(o, 1)), pubof(o, 1)); }
