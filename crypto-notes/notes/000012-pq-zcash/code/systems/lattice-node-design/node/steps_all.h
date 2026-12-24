// each file defines  static bool step_xxx(const Sw&p)  (true if p.id is its own); witness PODs go in witness_*.h,
// included before step_api.h's namespaces
#include "steps_sync.h"
#include "steps_wallet.h"
#ifdef GAPS
#include "steps_gaps.h"
#define step_sync step_gaps
#endif
#include "steps_authority.h"
#ifdef STOCK
#include "steps_stock.h"
#else
static bool step_stock(const Sw&) { return 0; }
#endif
#if SJN
// Sig and Join in one step: child 1 = earlier signers, jn=1 closes the bundle onto child 0
static bool step_sj(const Sw& p) {
  if (p.id != S_SIG) return 0;
  auto& w = wv<WSJ>(p);
  ar(-1, -1);
  sigalg();
  W jn = bitv(w.jn), nj = one() - jn, m = nw(w.p.m), mask = nw(w.p.mask),
    msg = hash(G_MSG, {m, mask, nw(w.p.com), nw(w.p.flo)}), kd = sigkey(), t, idx, o[8];
  MUST(nj, f(0), Z0);
  W ak = sigpol(w.s, kd, cu(ALG_P), t, idx);
  sigchal(kd, msg, ak);
  sigcount(1, f(1), ak, msg, t, idx, o);
  MUST(jn, o[OK_NEED], Z0);
  expiry(w.x, 0);
  W ff = bitv(w.ff);
  MUST(nj, ff, Z0);
  W r3 = H(0, AC_R + 3), h4 = H(0, AC_R + 4), r4 = sel(ff, gfee(w.f), h4);
  if (!A2O) {
    W fo = bitv(w.fo);
    MUST(nj, fo, Z0);
    r3 = sel(fo, gout_(w.o), r3);
  }
  gjoin(w.p, o + OK_AK, 4, m, mask, SJN, jn, r3, r4);
  out(0, cma(jn, fu(T_STAMP - T_OK), o[0]));
  out(1, hadd(0, 1, nj * msg));
  for (int i = 2; i < 8; i++) out(i, nj * o[i]);
  return 1;
}
#else
static bool step_sj(const Sw&) { return 0; }
#endif
#ifdef STOCK
static bool step(const Sw& p) { return step_sj(p) || step_wal(p) || step_sync(p) || step_stock(p) || step_auth(p); }
#else
static bool step(const Sw& p) { return step_sj(p) || step_wal(p) || step_sync(p) || step_auth(p) || step_stock(p); }
#endif
#undef step_sync
