// end-to-end scenario. ok() must be accepted; no() only prints a control's verdict. Ideal objects have no mode, so
// without -DREAL the two controls on unreleased proofs print ACCEPTED.
#include "driver.h"
#include <unistd.h>
static void ok(const char* w, const char* e) {
  printf("  %-58s %s\n", w, e ? e : "accepted");
  if (e) throw Err{w};
}
static void no(const char* w, const char* e) { printf("  control %-50s %s\n", w, e ? e : "ACCEPTED"); }
#ifdef STAMPRULE
template <class G>
static void sr(const char* w, G g) {
  const char* e;
  try {
    e = g();
  } catch (Err& z) { e = z.e; }
  printf("  stamp control %-48s %s\n", w, e ? e : "ACCEPTED");
}
#endif
static Led* Lp_;
#define L (*Lp_)
static u64 XD() { return (L.h + GAP) / XG_ * XG_ - 1; }
static int n0_;
static void beg() {
  TSUM = 0;
  n0_ = NODES;
}
static void fin(const char* l) {
  rec(l, TSUM);
  printf("  %s: %d nodes\n", l, NODES - n0_);
}
static O* toanc(O* s, O* sp) { return HD(*s)[1] == HD(*sp)[SP_END] ? s : one1("aggregator: Lift", S_LIFT, s, sp); }
static O* mem(const char* l, const Bu& u, std::vector<const Bu*> c = {}) {
  double t = now();
  ADM = 1;
  std::vector<Bu> v = {u};
  for (auto x : c) v.push_back(*x), v.back().strip();
  auto e = L.block(v, -1);
  ADM = 0;
  if (e) throw Err{e};
  rec(l, now() - t, u.ser().size());
  O* r = nO();
  memcpy(r, LAST, sizeof(O));
  WIRE[r] = WIRE[LAST];
  return r;
}  // mempool check
static void mine(const char* w, Bu h, O* s, std::vector<Bu> gst, const char* l = 0) {
  std::vector<const Bu*> c;
  for (auto& x : gst) x.strip(), c.push_back(&x);
  gst.push_back(stamped(h, s, c, 1, l));
  memset(tL, 0, 32);
  for (int r = 1; l && r < REPS; r++) {
    double t = now();
    blk(L, gst, 0);
    rec("validator: block check (no append)", now() - t);
  }
  size_t n = 0;
  for (auto& x : gst) n += x.ser().size();
  memset(tL, 0, 32);
  auto e = blk(L, gst);
  if (l)
    printf("  block: %zu bundles, %zu B; roots %.2f proof %.2f window %.3f chunks+ticks %.2f ms\n", gst.size(), n,
           tL[0] * 1e3, tL[1] * 1e3, tL[2] * 1e3, tL[3] * 1e3);
  ok(w, e);
}
static O* note(const char* l, Plan& P, int i, u64 e) {
  auto& s = P.sp[i];
  return synced(l, L, cmof({s.rcm, pkof_(s.ak, s.nk, s.bl), s.v, s.psi}), mkof(s, P.e0[i]), P.e0[i], e);
}
#ifdef MUT
#include "mutation.h"
#endif
int main(int ac, char** av) {
  if (ac > 1) REPS = atoi(av[1]);
  int FILL_ = ac > 2 ? atoi(av[2]) : 3600, NAG = ac > 3 ? atoi(av[3]) : 3;
  MEMO = ac > 4 ? atoi(av[4]) : 0;
  double t = now();
  init();
  printf("setup %.0f ms\n", (now() - t) * 1e3);
#ifdef REAL
  rcensus();
#else
  mk::census();
#endif
#ifdef MUT
  spy = mut;
#endif
  try {
    Lp_ = new Led;
    Acct A = acct(1), Bo = acct(2), C = acct(3, 2, 3), Hk = acct(4), A2 = acct(5);
    std::vector<Held> a, b, c, a2;
    u64 xin = 0;
    auto deposit = [&](Acct& to, std::vector<Held>& v, O* sp, Bu& u) {
      Plan P = plan(L, {}, {{&to, 700, 0}, {&to, 500, 0}, {&to, 300, 0}}, {&Hk}, 20, 20, -1520, ++xin);
      P.fill(XD(), 10);
      OANC = L.anc;
      O* s = close(0, P, acts(0, L, P, 0), Hk, 1);
      OANC = F0;
      v.insert(v.end(), P.got.begin(), P.got.end() - 1);
      u = P.u;
      return s;
    };
    puts("1 coinbase coins, deposited");
    {
      Fr _;
      coins(L, 9, 1520);
      O* sp = 0;
      std::vector<Bu> u(7);
      O* s = 0;
      int i = 0;
      for (auto x : {std::make_pair(&A, &a), {&A, &a}, {&A, &a}, {&A, &a}, {&Bo, &b}, {&C, &c}, {&A2, &a2}}) {
        O* y = deposit(*x.first, *x.second, sp, u[i++]);
        s = s ? merge(0, s, y) : y;
      }
      Bu h = u.back();
      u.pop_back();
      L.filler(FILL_, 1);
      mine("seven deposits, one stamp", h, s, u);
      Bu g;
      s = deposit(A, a, 0, g);
      {
        Bu t = stamped(g, s, {}, 1), k = t;
        k.xa.sig[100] ^= 1;
        no("coin with an altered signature", blk(L, {k}, 0));
        k = t;
        signcoin(k, coinkey(1));
        no("coin signed under another key", blk(L, {k}, 0));
      }
      L.filler(FILL_, 2);
      mine("one more", g, s, {});
    }
    puts("2 new notes: sign last, either order, aggregate");
    {
      Fr _;
      u64 x = XD();
      Plan P = plan(L, {{a[0], 0}, {a[12], 0}}, {{&Bo, 1100, 0}}, {&A}, 300, 50, 0);
      P.fill(x, 10);
      beg();
      O* ac = acts("w", L, P, 0);
      fin("WALLET c=1 new notes, before the signature");
      double pre = TSUM;
      beg();
      O* s = close("wallet: Sig+Join + release", P, ac, A, 1);
      fin("WALLET after the signature");
      rec("WALLET c=1 new notes, total", pre + TSUM);
      Bu u1 = stamped(P.u, s, {}, 0);
#ifdef REAL
      if (SLIM) {
        auto v = TT["  slim (node + pack)"].t;
        std::sort(v.begin(), v.end());
        rec("WALLET c=1 new notes, total with slim", pre + TSUM + v[v.size() / 2] / 1e3);
      }
#endif
      Bu st = u1;
      st.strip();
      printf("  body %zu B stripped (memo %d), %zu B in the mempool\n", st.ser().size(), MEMO, u1.ser().size());
      O* m1 = mem("mempool: check a payment", u1);
      b.push_back(P.got[0]);
      a.push_back(P.got[1]);
#ifdef STAMPRULE
      sr("network rerandomise", [&] { return L.stamp(stamped(P.u, one1(0, S_ID, m1, 0, 1), {}, 0), {}); });
      sr("same at max+1", [&] {
        WST = STV(m1) + 1;
        return L.stamp(stamped(P.u, one1(0, S_ID, m1, 0, 1), {}, 0), {});
      });
      WST = TOP;
      one1("anyone: rerandomise", S_ID, m1, 0, 1); /* timing, under TOP */
      O* r = close(0, P, acts(0, L, P, 0), A, 1);  /* the maker redraws */
      Bu u1r = stamped(P.u, r, {}, 0);
      printf("  rerandomised: txid %s, wtxid %s\n", u1r.txid() == u1.txid() ? "same" : "DIFFERS",
             u1r.auth() == u1.auth() ? "same" : "differs");
      m1 = mem(0, u1r);
      Plan Q = plan(L, {{a[3], 0}, {a[4], 0}}, {{&Bo, 1000, 0}}, {&A}, 200, 50, 0);
      P2P = 1;
      O* au = close("host: Sig+Join (authority only) + release", Q, 0, A, 1, 0, 0);
      Q.fill(x, 10);
      O* pr = facts("w", "prover: Flush + release", L, Q, 0, -1, 1, 0, 1);
      beg();
      pr = recv("receive (unslim, decide, admit)", *pr);
      au = recv("receive (unslim, decide, admit)", *au);
      {
        O *d = close(0, Q, acts(0, L, Q, 0), A, 1), *e = recv(0, *d);
        P2P = 0;
        sr("point-to-point form in the mempool", [&] { return L.stamp(stamped(Q.u, d, {}, 0), {}); });
        ok("delegated closing, coated", L.stamp(stamped(Q.u, one1(0, S_ID, e, 0, 1), {}, 0), {}));
        ok("coat by its retry (P, then Rel)", L.stamp(stamped(Q.u, one1(0, S_ID, one1(0, S_ID, e), 0, 1), {}, 0), {}));
        sr("one level more", [&] {
          return L.stamp(stamped(Q.u, one1(0, S_ID, one1(0, S_ID, one1(0, S_ID, e)), 0, 1), {}, 0), {});
        }); /* the 12 steps in this block are controls: the stranger's own work so far is two receipts */
        NODES -= 12;
        TSUM = 2e-3 * TT["receive (unslim, decide, admit)"].t[0];
      }
      O* j = merge("stranger: Merge proof, authority + release", pr, au, 1);
      fin("STRANGER joins proof and authority");
      Bu u2 = stamped(Q.u, j, {}, 0);
      O* m2 = mem("mempool: check a payment", u2);
      O* ag = merge("aggregator: Merge", m1, m2);
      std::vector<F> k, d;
      u1.roots(k);
      u2.roots(d);
      O* un = unmerge("aggregator: Unmerge", ag, k, d);
      sr("same-anchor cut, released", [&] { return L.stamp(stamped(P.u, one1(0, S_ID, un, 0, 1), {}, 0), {}); });
      ok("same-anchor cut under TOP, in a block", blk(L, {stamped(P.u, un, {}, 1)}, 0));
      NOREL = 1;
      no("seal of a public node", blk(L, {stamped(P.u, un, {}, 1)}, 0));
      NOREL = 0;
      ANYS = 1;
      no("public node in the mempool", L.stamp(stamped(P.u, un, {}, 0), {}));
      ANYS = 0;
      ag = merge(0, un, m2);
      L.filler(50, 3);
      b[2] = minto(L, Bo, 300);
      ok("block with a coinbase mint", blk(L, {}));
      TWO = 0;
      {
        Plan Z = plan(L, {{a[13], 0}, {a[14], 0}}, {{&Bo, 700, 0}}, {&A}, 100, 50, 0);
        Z.fill(x, 10);
        ok("two Act1 nodes, mempool", L.stamp(stamped(Z.u, close(0, Z, acts("w", L, Z, 0), A, 1), {}, 0), {}));
      }
      TWO = 1;
      O* s2 = stretchjoin("anyone: StretchJoin", stretch(0, L, 1, 1, 1), stretch("anyone: StretchExt", L, 1));
      s2 = recv(0, *s2);
      ok("cut + lift, released, in the mempool", L.stamp(stamped(P.u, one1(0, S_LIFT, un, s2, 1), {}, 0), {}));
      ag = toanc(ag, s2);
      ag = one1("aggregator: release", S_ID, ag, 0, 1);
      ag = mem("mempool: check an aggregate", stamped(P.u, ag, {&u2}, 0), {&u2});
      {
        WST = TOP;
        O* tp = one1(0, S_ID, ag, 0, 1);
        sr("cut of a sealed (TOP) object", [&] { return blk(L, {stamped(P.u, unmerge(0, tp, k, d), {}, 1)}, 0); });
        O* y = recv(0, *one1(0, S_DROP, ac, 0, 1));
        sr("Lift on received actions", [&] {
          one1(0, S_LIFT, y, s2);
          return (const char*)0;
        });
        ok("Flush on received actions", (flush(0, y), (const char*)0));
      }
      mine("aggregate of two payments", P.u, ag, {Q.u}, "miner: seal");
      no("replay of the block's first payment", blk(L, {stamped(P.u, un, {}, 1)}));
      b.push_back(Q.got[0]);
    }
    puts("3 re-prove in later epochs and change the fee, one signature");
    {
      Fr _;
      L.to(EL - 6);
      Plan P = plan(L, {{a[6], 0}, {a[7], 0}}, {{&Bo, 1100, 0}}, {&A}, 100, 60, 0, 0, 2 * EL);
      P.fill(XD(), 10);
      P2P = 1;
      O* bf = recv(0, *close(0, P, 0, A, 1, 0, 0));
      P2P = 0;
      O *pv = facts(0, 0, L, P, 0, -1, 1, bf), *s = one1(0, S_ID, pv, 0, 1);
      Bu v1 = stamped(P.u, s, {}, 1);
      Id id = v1.txid();
      O* bu = unanc("anyone: Unanchor", s, P.u);
      sr("Unanchor, released", [&] {
        recv(0, *one1(0, S_ID, bu, 0, 1));
        return (const char*)0;
      });
      std::vector<F> k, d = {P.u.froot()};
      P.u.roots(k);
      k.erase(k.end() - 2);
      P.fill(P.u.x, 40);
      FGN = 0;
      beg();
      Plan Z = P;
      Z.who.assign(Z.who.size(), 7);
      sr("fee swap from the network object",
         [&] { return L.stamp(stamped(P.u, facts(0, 0, L, Z, 0, 0, 1, unmerge(0, s, k, d), 1), {}, 0), {}); });
      LEFT = 0;
      beg();
      O* s2 =
          facts("w", "host: Flush onto stamp + release", L, Z, 0, 0, 1, unmerge("host: Unmerge old fee", pv, k, d), 1);
      fin("HOST fee change");
      ok("fee 10 -> 40, same txid, mempool", L.stamp(stamped(P.u, s2, {}, 0), {}));
      L.to(EL + GAP - 2);
      no("version past its expiry", blk(L, {v1}));
      P.fill(XD(), 20);
      sr("renewal on an unanchored b (passes iff the slot rose)",
         [&] { return L.stamp(stamped(P.u, facts(0, 0, L, P, 0, -1, 1, bu, 1), {}, 0), {}); });
      LEFT = 0;
      s2 = facts(0, 0, L, P, 0, -1, 1, bf, 1);
      ok("re-proved in the next epoch (still new)", blk(L, {stamped(P.u, s2, {}, 1)}, 0));
      L.filler(FILL_, 4);
      blk(L, {});
      L.to(2 * EL + 2);
#else
      O* r = one1("anyone: rerandomise", S_ID, m1, 0, 1);
      Bu u1r = stamped(P.u, r, {}, 0);
      printf("  rerandomised: txid %s, wtxid %s\n", u1r.txid() == u1.txid() ? "same" : "DIFFERS",
             u1r.auth() == u1.auth() ? "same" : "differs");
      m1 = mem(0, u1r);
      Plan Q = plan(L, {{a[3], 0}, {a[4], 0}}, {{&Bo, 1000, 0}}, {&A}, 200, 50, 0);
      O* au = close("host: Sig+Join (authority only) + release", Q, 0, A, 1, 0, 0);
      Q.fill(x, 10);
      O* pr = facts("w", "prover: Flush + release", L, Q, 0, -1, 1, 0, 1);
      beg();
      O* j = merge("stranger: Merge proof, authority + release", recv("receive (unslim, decide, admit)", *pr),
                   recv("receive (unslim, decide, admit)", *au), 1);
      fin("STRANGER joins proof and authority");
      Bu u2 = stamped(Q.u, j, {}, 0);
      O* m2 = mem("mempool: check a payment", u2);
      O* ag = merge("aggregator: Merge", m1, m2);
      std::vector<F> k, d;
      u1.roots(k);
      u2.roots(d);
      O* un = unmerge("aggregator: Unmerge", ag, k, d);
      ok("unmerged stamp, released, in the mempool", L.stamp(stamped(P.u, one1(0, S_ID, un, 0, 1), {}, 0), {}));
      NOREL = 1;
      no("seal of a public node", blk(L, {stamped(P.u, un, {}, 1)}, 0));
      NOREL = 0;
      ANYS = 1;
      no("public node in the mempool", L.stamp(stamped(P.u, un, {}, 0), {}));
      ANYS = 0;
      ag = merge(0, un, m2);
      L.filler(50, 3);
      b[2] = minto(L, Bo, 300);
      ok("block with a coinbase mint", blk(L, {}));
      TWO = 0;
      {
        Plan Z = plan(L, {{a[13], 0}, {a[14], 0}}, {{&Bo, 700, 0}}, {&A}, 100, 50, 0);
        Z.fill(x, 10);
        ok("two Act1 nodes, mempool", L.stamp(stamped(Z.u, close(0, Z, acts("w", L, Z, 0), A, 1), {}, 0), {}));
      }
      TWO = 1;
      O* s2 = stretchjoin("anyone: StretchJoin", stretch(0, L, 1, 1, 1), stretch("anyone: StretchExt", L, 1));
      ag = toanc(ag, s2);
      ag = one1("aggregator: release", S_ID, ag, 0, 1);
      ag = mem("mempool: check an aggregate", stamped(P.u, ag, {&u2}, 0), {&u2});
      mine("aggregate of two payments", P.u, ag, {Q.u}, "miner: seal");
      no("replay of the block's first payment", blk(L, {stamped(P.u, un, {}, 1)}));
      b.push_back(Q.got[0]);
    }
    puts("3 re-prove in later epochs and change the fee, one signature");
    {
      Fr _;
      L.to(EL - 6);
      Plan P = plan(L, {{a[6], 0}, {a[7], 0}}, {{&Bo, 1100, 0}}, {&A}, 100, 60, 0, 0, 2 * EL);
      P.fill(XD(), 10);
      O* s = close(0, P, acts(0, L, P, 0), A, 1);
      Bu v1 = stamped(P.u, s, {}, 1);
      Id id = v1.txid();
      O* bf = unanc("anyone: Unanchor", s, P.u);
      std::vector<F> k, d = {P.u.froot()};
      P.u.roots(k);
      k.erase(k.end() - 2);
      P.fill(P.u.x, 40);
      FGN = 0;
      beg();
      Plan Z = P;
      Z.who.assign(Z.who.size(), 7);
      O* s2 =
          facts("w", "host: Flush onto stamp + release", L, Z, 0, 0, 1, unmerge("host: Unmerge old fee", s, k, d), 1);
      fin("HOST fee change");
      ok("fee 10 -> 40, same txid, mempool", L.stamp(stamped(P.u, s2, {}, 0), {}));
      L.to(EL + GAP - 2);
      no("version past its expiry", blk(L, {v1}));
      P.fill(XD(), 20);
      s2 = facts(0, 0, L, P, 0, -1, 1, bf, 1);
      ok("re-proved in the next epoch (still new)", blk(L, {stamped(P.u, s2, {}, 1)}, 0));
      L.filler(FILL_, 4);
      blk(L, {});
      L.to(2 * EL + 2);
#endif
#ifdef GAPS
      L.to(2 * EL + LAG);
#endif
      L.filler(FILL_, 5);
      P.fill(XD(), 30);
      O* n[2] = {note(0, P, 0, 1), note(0, P, 1, 2)};
      beg();
      s2 = facts("w", "host: Flush onto stamp + release", L, P, n, -1, 1, bf, 1);
      fin("HOST re-prove, old notes");
      FGN = 1;
      printf("  txid %s\n", P.u.txid() == id ? "same" : "DIFFERS");
      mine("re-proved two epochs later", P.u, s2, {}, "miner: seal");
      b.push_back(P.got[0]);
      L.to(3 * EL + 2);
    }
    puts("4 old notes, threshold, two accounts, co-payers, c=2");
    {
      Fr _;
      u64 x = XD();
      std::vector<Bu> u;
      O* ag = 0;
      auto add = [&](Plan& P, O* s) {
        O* m = mem(0, stamped(P.u, s, {}, 0));
        ag = ag ? merge(0, ag, m) : m;
        u.push_back(P.u);
      };
      {
        Plan P = plan(L, {{a[9], 0}, {a[10], 0}}, {{&Bo, 1000, 0}}, {&A}, 200, 50, 0);
        P.fill(x, 10);
        beg();
        O* n[2] = {note("s", P, 0, 2), note("s", P, 1, 2)};
        fin("SYNC two notes (service + wallet)");
        beg();
        O* s = close("wallet: Sig+Join + release", P, acts("w", L, P, n), A, 1);
        fin("WALLET c=1 old notes, synced, total");
        add(P, s);
      }
      {
        Plan P = plan(L, {{c[0], 0}, {c[1], 0}}, {{&A, 1100, 0}}, {&C}, 90, 50, 10);
        P.fill(x, 10);
        O* n[2] = {note(0, P, 0, 2), note(0, P, 1, 2)};
        O* ac = acts(0, L, P, n);
        beg();
        O* s = close("wallet: Sig+Join + release", P, ac, C, 1);
        fin("WALLET 2-of-3, after the signatures");
        add(P, s);
      }
      {
        Plan P = plan(L, {{a[11], 0}, {a2[0], 0}}, {{&C, 900, 0}}, {&A}, 100, 50, 0);
        P.fill(x, 10);
        O* n[2] = {note(0, P, 0, 2), note(0, P, 1, 2)};
        add(P, join("wallet: Join + release", P, acts(0, L, P, n, -1, 1), okobj(0, A2, P, 0, okobj(0, A, P)), 1));
        puts("  two accounts, one screen");
      }
#ifdef STAMPRULE
      {
        Plan P = plan(L, {{a[2], 0}, {a[5], 0}, {b[0], 1}, {b[1], 1}}, {{&C, 1500, 0}, {&Bo, 150, 1}, {&Bo, 50, 1}},
                      {&A, &Bo}, 100, 50, 0);
        P.fill(x, 10);
        O *n[4], *s[2], *q[2];
        Es ed = {{rnd(), rnd()}};
        P2P = 1;
        for (int i = 0; i < 4; i++) n[i] = note(0, P, i, 2);
        for (int w = 0; w < 2; w++) {
          beg();
          s[w] = facts("w", "co-payer: Flush + release", L, P, n, w, !w, 0, 1);
          q[w] = part("co-payer: Part + release", P, w, okobj("wallet: Sig", w ? Bo : A, P, w), 1, 8, w ? Es() : ed,
                      w ? ed : Es());
          printf("  released part shows val %s net\n", HD(*q[w])[PA_VAL] == fi(w ? 1000 : -1000) ? "=" : "!=");
          fin("CO-PAYER, own half");
        }
        beg();
        for (int w = 0; w < 2; w++) q[w] = recv("r", *q[w]), s[w] = recv("r", *s[w]);
        P2P = 0;
        sr("pads on a received closed part", [&] {
          pmerge(0, q[0], 0, 1, ed, ed);
          return (const char*)0;
        }); /* the control above is not the joiner's work */
        NODES--;
        O* z = pclose("joiner: PartClose + release", P, pmerge("joiner: PartMerge", q[0], q[1]),
                      merge("joiner: Merge", s[0], s[1]), 1);
        fin("JOINER of two co-payers");
        add(P, z);
      }
#else
      {
        Plan P = plan(L, {{a[2], 0}, {a[5], 0}, {b[0], 1}, {b[1], 1}}, {{&C, 1500, 0}, {&Bo, 150, 1}, {&Bo, 50, 1}},
                      {&A, &Bo}, 100, 50, 0);
        P.fill(x, 10);
        O *n[4], *s[2], *q[2];
        Es ed = {{rnd(), rnd()}};
        for (int i = 0; i < 4; i++) n[i] = note(0, P, i, 2);
        for (int w = 0; w < 2; w++) {
          beg();
          s[w] = facts("w", "co-payer: Flush + release", L, P, n, w, !w, 0, 1);
          q[w] = part("co-payer: Part + release", P, w, okobj("wallet: Sig", w ? Bo : A, P, w), 1, 8, w ? Es() : ed,
                      w ? ed : Es());
          printf("  released part shows val %s net\n", HD(*q[w])[PA_VAL] == fi(w ? 1000 : -1000) ? "=" : "!=");
          fin("CO-PAYER, own half");
        }
        beg();
        O* z = pclose("joiner: PartClose + release", P, pmerge("joiner: PartMerge", recv("r", *q[0]), recv("r", *q[1])),
                      merge("joiner: Merge", recv("r", *s[0]), recv("r", *s[1])), 1);
        fin("JOINER of two co-payers");
        add(P, z);
      }
#endif
      {
        Plan P = plan(L, {{a[8], 0}, {a[15], 0}}, {{&Bo, 100, 0}, {&C, 100, 0}, {&A2, 100, 0}, {&A, 0, 0}, {&A, 0, 0}},
                      {&A}, 290, 50, 0);
        P.fill(x, 10);
        O* n[2] = {note(0, P, 0, 2), note(0, P, 1, 2)};
        FGN = 0;
        beg();
        O* s = facts("w", "wallet: Flush", L, P, n);
        s = close("wallet: Sig+Join + release", P, s, A, 1);
        fin("WALLET c=2 old notes, total");
        FGN = 1;
        add(P, s);
        Bu z = P.u;
        printf("  c=2 body %zu B\n", z.ser().size());
      }
      {
        Plan P = plan(L, {{b[2], 0}, {b.back(), 0}}, {{&A, 1300, 0}}, {&Bo}, 100, 50, 0);
        P.fill(x, 10);
        O* n[2] = {note(0, P, 0, 2), 0};
        add(P, close(0, P, acts("w", L, P, n), Bo, 1));
        puts("  one old (minted) and one new note");
      }
      Bu h = u.back();
      u.pop_back();
      mine("six payments under one stamp", h, ag, u, "miner: seal");
    }
    if (NAG) {
      puts("5 large aggregate (self-merges stand for other users' roots; timing only)");
      Fr _;
      Bu u;
      std::vector<Held> v;
      O *s = deposit(A, v, 0, u), *g = s;
      for (int i = 0; i < 9; i++) g = merge(0, g, g);
      O* h = merge("aggregator: Merge 2,560+2,560 roots", g, g);
      h = merge(0, h, g);
      O* z = merge("aggregator: Merge 7,680+5 roots", h, s);
      z = merge("aggregator: last Merge + release, 7,685 roots", h, s, 1);
      recv("aggregator: receive 7,685 roots", *z);
      By w = sealed("miner: seal 7,685 roots", *z);
      for (int r = 0; r < REPS; r++) {
        t = now();
        chk_(w, HD(*z), ST(*z));
        rec("validator: seal check 7,685 roots", now() - t);
        std::vector<F> k;
        std::vector<Bu> vb(1537, u);
        for (auto& y : vb) {
          for (auto& q : y.a) q = rnd();
          for (auto& q : y.tg) q = rnd();
          y.cmF = rnd();
        }
        t = now();
        for (auto& y : vb) y.roots(k);
        rec("validator: roots of 1,537 distinct bundles", now() - t);
        {
          std::vector<const Bu*> q;
          for (auto& y : vb) q.push_back(&y);
          std::vector<F> z, z0 = k;
          t = now();
          rootsN(q, z);
          rec("validator: the same, batched", now() - t);
          std::sort(z.begin(), z.end(), ltF);
          std::sort(z0.begin(), z0.end(), ltF);
          if (memcmp(z.data(), z0.data(), 32 * 7685)) throw Err{"batched roots differ"};
          t = now();
          for (auto& y : vb) y.m();
          rec("  of which sighash (BLAKE2b)", now() - t);
        }
        t = now();
        static F e[8192];
        expect(k, e);
        rec("validator: roots to coefficients 7,685", now() - t);
        k.resize(CHUNK);
        t = now();
        expect(k, e);
        nameof(e, 0);
        rec("validator: coefficients + name of a full chunk", now() - t);
      }
      std::vector<F> k, d;
      for (int i = 0; i < 1536; i++) u.roots(k);
      u.roots(d);
      unmerge("aggregator: Unmerge 5 of 7,685", z, k, d);
    }
  } catch (Err& e) {
    printf("FAILED: %s\n", e.e);
    fflush(stdout);
    _exit(1);
  }
  printf("refusals retried %d; pool %lld height %llu ticks %zu\n", NRT, L.pool, L.h, L.tk.size());
  table();
#ifdef MUT
  mutrep();
#endif
#ifdef REAL
  printf("padded tries %d, second tries %d, joint max %.3f of bz^2\n", NPT, NP2, AJM);
#endif
  fflush(stdout);
  _exit(0);
}
