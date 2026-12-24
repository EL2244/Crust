// joint sessions with pads and floor on the node: joint REPS | joint -1 N [DELID DELN]
#include "driver.h"
#include <unistd.h>
static Led* Lp_;
#define L (*Lp_)
static std::vector<Acct> U;
static std::vector<std::vector<Held>> Hd;
static Acct *Hk, *Pay, *Th;
static void setupw(int k) {
  Lp_ = new Led;
  U.reserve(16);
  for (int i = 0; i < k + 3; i++) U.push_back(acct(i + 1));
  Hk = &U[k];
  Pay = &U[k + 1];
  Th = &U[k + 2];
  Hd.resize(k);
  for (int j = 0; j < k; j++) Hd[j].push_back(minto(L, U[j], 100 + 37 * j));
  if (auto e = blk(L, {})) throw Err{e};
}
// k parties pay one common output (party k, throw-away key); party 0 holds the fee slot; steal goes to an extra output
// of party st
static Plan pool(int k, i64 steal = 0, int st = 1, i64 mint = 0, i64 wx = 0) {
  std::vector<In> in;
  std::vector<Acct*> pa;
  u64 T = 0;
  for (int i = 0; i < k; i++) in.push_back({Hd[i][0], i}), pa.push_back(&U[i]), T += Hd[i][0].v;
  pa.push_back(Th);
  std::vector<Ou> o = {{Pay, T - 30 - steal - wx + mint, k}};
  if (steal) o.push_back({&U[st], (u64)steal, st});
  while ((in.size() + o.size()) % 4 != 3) o.push_back({&U[0], 0, 0});
  Plan P = plan(L, in, o, pa, 30 + wx, 30, 0);
  P.com = P.mask(k);
  P.flo = fu(1 + 30);
  P.fill(L.h + GAP - 1, 10);
  return P;
}
static O* allf(const char* l, Plan& P, int k, bool rel) {
  O* s = 0;
  for (int w = 0; w <= k; w++) {
    O* y = facts(l && w < k ? "w" : 0, w < k ? l : 0, L, P, 0, w, !w, 0, rel);
    if (rel) y = recv("joiner: receive", *y);
    s = s ? merge(rel ? "joiner: Merge" : 0, s, y) : y;
  }
  return s;
}
static const char* fin(Plan& P, O* a, int k) {
  return blk(L, {stamped(P.u, pclose(0, P, a, allf(0, P, k, 0)), {}, 1)});
}
static O* pt(Plan& P, int w, int k, const Es& a = {}, const Es& b = {}, int per = 8) {
  return part(0, P, w, okobj(0, w < k ? U[w] : *Th, P, w), 0, per, a, b);
}
static F S3_[8192];
static int AT, CT9;
static const char* nm[] = {"plus tag left, low identity",
                           "plus tag left, high identity",
                           "ends differ",
                           "part hides its pad (pd=0)",
                           "close a padded part",
                           "pad before the part ends",
                           "part omits a plus tag",
                           "part omits a minus tag",
                           "merge omits a plus tag",
                           "Drop a padded part, then clear",
                           "negative part",
                           "exempt without mask=com",
                           "fee part above flo",
                           "thief signs floor off",
                           "scope switched between Part steps",
                           "close under another m",
                           "one plus tag twice",
                           "junk low column after clearing",
                           "empty part (extraction count only)",
                           "flo = 31+2^60"};
static const char* atk(int n) {
  const int k = 2;
  Ed e = {rnd(), fu(500)}, e2 = {e.s, fu(1)}, em = {rnd(), -fu(500)};
  AT = n;
  CT9 = 0;
  auto one = [&](int hi) {
    memset(S3_, 0, sizeof S3_);
    S3_[0] = S3_[4096] = F1;
  };
  if (n == 19) {
    Plan P = pool(k, 0, 1, 0, 200);
    P.flo = fu(31) + fu(1ULL << 60);
    return fin(P, pmerge(0, pmerge(0, pt(P, 0, k), pt(P, 1, k)), pt(P, 2, k)), k);
  }
  if (n < 10 || n > 15) {
    Plan P = pool(k, 0, 1, n > 16 ? 0 : n == 2 ? 499 : 500);
    O *c = pt(P, 2, k), *a, *b;
    switch (n) {
      case 0: return fin(P, pmerge(0, pmerge(0, pt(P, 0, k, {e}), pt(P, 1, k), 1), c), k);
      case 1:
        a = pmerge(0, pt(P, 0, k, {e}), pt(P, 1, k), 1);
        one(0);
        memcpy(S3_ + 4096, ST(*a), 64);
        twk = [](Sw& p) { p.s3 = S3_; };
        a = pmerge(0, a, c);
        twk = 0;
        return fin(P, a, k);
      case 2: return fin(P, pmerge(0, pmerge(0, pt(P, 0, k, {e}), pt(P, 1, k, {}, {e2}), 1), c), k);
      case 3:
        b = okobj(0, U[0], P, 0);
        twk = [](Sw& p) { wv<WPx>(p).e.pd = F0; };
        a = part(0, P, 0, b, 0, 8, {e});
        twk = 0;
        return fin(P, pmerge(0, pmerge(0, a, pt(P, 1, k)), c), k);
      case 4: return fin(P, pmerge(0, pmerge(0, pt(P, 0, k, {e}), pt(P, 1, k), 1), c, 1), k);
      case 5:
        b = okobj(0, U[0], P, 0);
        twk = [](Sw& p) {
          if (!CT9++) edw(wv<WPx>(p).e, {{F1, fu(500)}}, {}, 1);
        };
        a = part(0, P, 0, b, 0, 1);
        twk = 0;
        return fin(P, pmerge(0, pmerge(0, a, pt(P, 1, k)), c), k);
      case 6:
      case 7:
        b = okobj(0, U[0], P, 0);
        one(0);
        twk = [](Sw& p) { p.s3 = S3_; };
        a = n == 6 ? part(0, P, 0, b, 0, 8, {e}) : part(0, P, 0, b, 0, 8, {}, {em});
        twk = 0;
        return fin(P, pmerge(0, pmerge(0, a, pt(P, 1, k)), c), k);
      case 8:
        a = pt(P, 0, k, {e});
        b = pt(P, 1, k);
        one(0);
        twk = [](Sw& p) { p.s3 = S3_; };
        a = pmerge(0, a, b, 1);
        twk = 0;
        return fin(P, pmerge(0, a, c), k);
      case 9: return fin(P, pmerge(0, pmerge(0, one1(0, S_DROP, pt(P, 0, k, {e})), pt(P, 1, k), 1), c), k);
      case 16:
        return fin(P, pmerge(0, pmerge(0, pmerge(0, pt(P, 0, k, {e}), 0, 1, {e}), pt(P, 1, k, {}, {e}), 1), c), k);
      case 18:
        a = part(0, P, 9, okobj(0, *Hk, P, 9));
        return fin(P, pmerge(0, pmerge(0, pmerge(0, a, pt(P, 0, k)), pt(P, 1, k)), c), k);
      case 17:
        a = pmerge(0, pt(P, 0, k, {e}), pt(P, 1, k, {}, {e}), 1);
        memcpy(S3_, ST(*a), sizeof S3_);
        twk = [](Sw& p) { p.s3 = S3_; };
        a = pmerge(0, a, c);
        twk = 0;
        return fin(P, a, k);
    }
  }
  Plan P = n == 12 ? pool(k, 0, 1, 0, 150) : n == 15 ? pool(k) : pool(k, 170);
  O *c = pt(P, 2, k), *a = n == 12 ? pt(P, 1, k) : pt(P, 0, k), *b;
  Plan Z = P;
  Z.flo = F0;
  switch (n) {
    case 10: b = pt(P, 1, k); break;
    case 11:
      b = okobj(0, U[1], P, 1);
      twk = [](Sw& p) { wv<WPx>(p).ex = F1; };
      b = part(0, P, 1, b);
      twk = 0;
      break;
    case 12: b = pt(P, 0, k); break;
    case 13: b = pt(Z, 1, k); break;
    case 14: {
      b = okobj(0, U[0], P, 0);
      twk = [](Sw& p) {
        if (CT9++) wv<WPart>(p).flo = F0, wv<WPx>(p).ex = F1;
      };
      a = part(0, P, 0, b, 0, 2);
      twk = 0;
      return fin(Z, pmerge(0, pmerge(0, a, pt(Z, 1, k)), pt(Z, 2, k)), k);
    }
    case 15:
      b = pt(P, 1, k);
      a = pmerge(0, pmerge(0, a, b), c);
      P.u.memo.assign(5, 1);
      return fin(P, a, k);
  }
  return fin(P, pmerge(0, pmerge(0, a, b), c), k);
}
int main(int ac, char** av) {
  REPS = atoi(av[1]);
  if (ac > 4) DELID = atoi(av[3]), DELN = atoi(av[4]);
  init();
  if (REPS < 0) {
    int n = atoi(av[2]);
    const char* r[2];
    int id = -1, ix = -1;
    REPS = 1;
    setupw(2);
    for (int f = 0; f < (ac > 4 ? 1 : 2); f++) {
      Fr _;
      FORCE = f;
      FID = -1;
      try {
        r[f] = atk(n);
      } catch (Err& e) {
        r[f] = strdup(e.e);
        twk = 0;
      }
      if (!f) id = FID, ix = FIX;
    }
    if (ac > 4) printf("   deleted %d/%d: %s\n", DELID, DELN, r[0] ? r[0] : "BLOCK ACCEPTED");
    else
      printf("%d %d | %-36s mock: %s | forced: %s\n", id, ix, nm[n], r[0] ? r[0] : "BLOCK ACCEPTED",
             r[1] ? r[1] : "BLOCK ACCEPTED");
    fflush(stdout);
    _exit(0);
  }
#ifdef REAL
  for (int i : {S_PART, S_PMERGE, S_PCLOSE})
    printf("step %2d perms %2d wires %4d rows %4d bits %d\n", i, SR[i].np, SR[i].nw, SR[i].nr, SR[i].nb);
#endif
  try {
    int k = ac > 2 ? atoi(av[2]) : 3;
    setupw(k);
    Plan P = pool(k);
    std::vector<Es> a(k), b(k);
    for (int i = 0; i < k; i++)
      for (int d = 1; 2 * d <= k; d++)
        if (2 * d < k || i < d) {
          Ed e = {rnd(), rnd()};
          a[i].push_back(e);
          b[(i + d) % k].push_back(e);
        }  // circulant orientation
    std::vector<O*> q;
    for (int w = 0; w <= k; w++) {
      TSUM = 0;
      int n0 = NODES;
      O* o = w < k ? okobj("party: Sig", U[w], P, w) : 0;
      if (w == k) continue;
      {
        Es x = a[w], y = b[w];
        bool more = x.size() > 3 || !w;
        Es x1(x.begin(), x.begin() + std::min<size_t>(3, x.size())), x2(x.begin() + x1.size(), x.end());
        o = part(more ? "party: Part+edges" : "party: Part+edges + release", P, w, o, !more, 8, x1, y);
        if (more) o = pmerge("party: PMerge (com or more edges) + release", o, w ? 0 : pt(P, k, k), 1, x2, {}, 1);
        rec(w ? "PARTY after the press" : "PARTY 0 (makes com) after the press", TSUM);
        if (!w) {
          F z = can(HD(*o)[PA_VAL]);
          printf("k=%d n1=%zu party 0: %d nodes, %zu+%zu tags, z top limb %016llx\n", k, P.q.size(), NODES - n0,
                 x.size(), y.size(), z.l[3]);
        }
      }
      q.push_back(o);
    }
    O* s = allf("party: Flush + release", P, k, 1);
    TSUM = 0;
    for (auto& o : q) o = recv("joiner: receive", *o);
    while (q.size() > 1) {
      std::vector<O*> z;
      for (size_t i = 0; i < q.size(); i += 2)
        z.push_back(i + 1 < q.size() ? pmerge("joiner: PartMerge", q[i], q[i + 1], q.size() > 2) : q[i]);
      q = z;
    }
    O* z = pclose("joiner: PartClose + release", P, q[0], s, 1);
    rec("JOINER parts to release", TSUM);
    Bu u = stamped(P.u, z, {}, 0);
    printf("mempool %zu B: %s\n", u.ser().size(), L.stamp(u, {}) ? "REFUSED" : "accepted");
    auto e = blk(L, {stamped(P.u, z, {}, 1)});
    printf("block: %s, pool %lld\n", e ? e : "accepted", L.pool);
  } catch (Err& e) { printf("FAILED %s\n", e.e), fflush(0), _exit(1); }
  table();
  fflush(stdout);
  _exit(0);
}
