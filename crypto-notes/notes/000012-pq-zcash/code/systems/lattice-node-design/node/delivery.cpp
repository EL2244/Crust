// delivery + device end to end: delivery ROW REPS FILL
#include "world.h"
#ifndef GAPS
#include "whole_file.h"
#endif
static void ck(const char* w, const char* e) {
  printf("  %-52s %s\n", w, e ? e : "ok");
  if (e) throw Err{w};
}
static Chn* Cp;
#ifdef GAPS
static O* sw(const char*, const Led& L, F cm, F mk, u64 e0, u64 e) { return synced("w", L, cm, mk, e0, e); }
#else
static WFs FS;
static O* sw(const char* l, const Led& L, F cm, F mk, u64 e0, u64 e) {
  for (u64 j = e0; j < e; j++)
    if (!FS.count(j) || FS[j].hdr[TR_NEXT] != L.T(j)) {
      FS[j] = wfile(L, j);
      double t = now();
      if (auto x = waccept(L, j, FS[j], RN())) throw Err{x};
      rec("W: accept a file", now() - t);
    }
  return syncW(L, cm, mk, e0, e, FS, "w");
}
#endif
int main(int ac, char** av) {
  int dk = atoi(av[1]);
  REPS = atoi(av[2]);
  int fl = atoi(av[3]);
  winit(dk);
  PMODE = 1;
  syncf = sw;
  try {
    Chn& C = *(Cp = new Chn);
    User A, Bo, G, Sx;
    mku(A, 1, 2);
    mku(Bo, 2, 1);
    mku(G, 3, 3, 2);
    mku(Sx, 4, 1, 0, ALG_S);
    auto adv = [&](int n) {
      while (n--) C.mine();
    };
    C.L().filler(fl, 1);
    C.mine({}, {mint(A, 700), mint(Bo, 900), mint(G, 800), mint(A, 600, 1), mint(A, 650), mint(Sx, 900)},
           {A.xo(5000), A.xo(4000, 1)});
    C.L().filler(fl, 2);
    C.mine({}, {mint(A, 710), mint(G, 810), mint(A, 660), mint(Sx, 800)});
    adv(4);
    printf("row %d: address %zu B, slot %d B\n", dk, A.ad().bytes(), MEMO);
    auto pay = [&](const char* w, User& u, Rq q, const char* l = 0) {
      Ses S;
      double t;
      scan(u.k, u.H.s, C);
      for (int r = 0; r < REPS; r++) {
        u.H.log.clear();
        t = now();
        if (auto e = Build(u.H, C, q, RN(), S)) ck(w, e);
        if (l) rec("host: Build (select, coins, slot, log)", now() - t);
      }
      want(q, S, C);
      if (auto e = press(u, S, S.req(0))) ck(w, e);
      Bu o;
      if (l) {
        Fr _;
        u64 h = C.dh();
        S.P.fill(C.dx(h), 0);
        TSUM = 0;
        O* s = prove("w", C.at(h), S);
        double p = TSUM;
        Bu m = stamped(S.P.u, s, {}, 0);
#ifdef REAL
        p += tSL;
#endif
        rec(l, p, m.ser().size());
        t = now();
        ADM = 1;
        auto e = C.L().stamp(m, {});
        ADM = 0;
        rec("mempool: check", now() - t);
        ck("mempool", e);
        o = stamped(S.P.u, s, {}, 1);
        m.strip();
        printf("  body %zu B\n", m.ser().size());
      } else if (auto e = Prove(C, S, o)) ck(w, e);
      if (o.X.in()) {
        Bu t = o;
        t.X.i[0].sig[100] ^= 1;
        printf("  control altered transparent signature: %s\n", C.mine({t}));
      }
      ck(w, C.mine({o}));
      adv(3);
      return S;
    };
    Rq q;
    q.waive = 1;
    q.p = {{Bo.ad(), 1100, "invoice 17"}};
    Ses S0 = pay("reference payment, new notes", A, q, "WALLET prove+slim, new notes");
    for (int alg = 0; alg < 2; alg++) {
      User& u = alg ? Sx : A;
      Ses S;
      Host H = u.H;
      q.p[0].v = 1000;
      ck("build", Build(H, C, q, RN(), S));
      want(q, S, C);
      Req r = S.req(0);
      KC = 0;
      u64 a[4] = {}, att = 0;
      int N = 40;
      for (int i = 0; i < N; i++) {
        static Ap o;
        u64 b[4] = {au::nperm, ml::nkec, nB2, ml::nmq};
        double t = now();
        auto e = approve(u.sd[0], r, user, RN(), o);
        rec(alg ? "device: APPROVE stock signer" : "device: APPROVE Poseidon signer", now() - t);
        if (e) ck("approve", e);
        a[0] += au::nperm - b[0];
        a[1] += ml::nkec - b[1];
        a[2] += nB2 - b[2];
        a[3] += ml::nmq - b[3];
        att += o.s[0].s.att;
        if (!sigok(o.s[0], u.k.a[0].p)) ck("sig", "bad");
      }
      KC = 1;
      printf(
          "  device, %s signer, mean of %d: %.1f Poseidon, %.0f Keccak-f, %.0f BLAKE2b (+ids, %d Enc, 2 SHAKE), %.0f products mod q, %.2f attempts\n",
          alg ? "stock" : "Poseidon", N, a[0] * 1. / N, a[1] * 1. / N, a[2] * 1. / N, dk > 0, a[3] * 1. / N,
          att * 1. / N);
    }
    q.p = {};
    q.xin = 1;
    pay("deposit of two transparent inputs", A, q);
    q.xin = 0;
    q.xo = {Bo.xo(300)};
    pay("withdrawal", A, q);
    q.xo = {};
    q.p = {{A.ad(), 1000, "from the vault", 0}};
    pay("2-of-3, no record", G, q);
    q.ac = {0, 1};
    q.p = {{G.ad(), 9900, "a"}, {Bo.ad(), 50, "b"}};
    pay("two accounts, two payees", A, q);
    q.ac = {0};
    {
      Ses S;
      std::vector<Es> ed;
      Bu o;
      ck("joint presses", joint({&Bo, &G}, {&Bo.H, &G.H}, C, {A.ad(), 500, "deal"}, {200, 308}, S, ed));
      {
        Fr _;
        O* s = jprove(C, S, ed);  // fills S.P
        o = stamped(S.P.u, s, {}, 1);
      }
      {
        Ses Z;
        std::vector<Es> e2;
        Host a = Bo.H, b = G.H;
        a.log.clear();
        b.log.clear();
        JT = 1;
        joint({&Bo, &G}, {&a, &b}, C, {A.ad(), 500, "deal"}, {200, 308}, Z, e2);
        JT = 0;
        Bu y;
        printf("  control relay edits a ciphertext: %s\n", Prove(C, Z, y, 0, &e2));
      }
      ck("joint with pads and floor", C.mine({o}));
    }
    {
      Ses S;
      Bu o, o2;
      adv(3);
      q.lng = 1;
      q.p = {{G.ad(), 100, ""}};
      ck("build", Build(Bo.H, C, q, RN(), S));
      want(q, S, C);
      ck("press", press(Bo, S, S.req(0)));
      ck("prove", Prove(C, S, o));
      ck("mined", C.mine({o}));
      C.pop(1);
      while (C.tip() < o.x) adv(1);
      printf("  control expired version: %s\n", C.mine({o}));
      ck("renew + bump", Prove(C, S, o2, 2));
      ck("after a reorg: same txid, new x, fee 12", o.txid() == o2.txid() ? C.mine({o2}) : "txid");
    }
    while (C.tip() < 3 * EL + 4) adv(1);
    q.p = {{A.ad(), 1200, "old"}};
    pay("old notes, whole-file sync", Bo, q, "WALLET prove+slim, old notes (synced)");
    u64 tot = 0;
    int i = 0;
    for (auto u : {&A, &Bo, &G, &Sx}) {
      User n;
      int id[4][4] = {{1, 2, 0, 1}, {2, 1, 0, 1}, {3, 3, 2, 1}, {4, 1, 0, 2}};
      mku(n, id[i][0], id[i][1], id[i][2], id[i][3]);
      scan(n.k, n.H.s, C);
      scan(u->k, u->H.s, C);
      printf("  restore from seed: balance %llu (cache %llu), notes %zu, sent %zu\n", n.H.s.bal(), u->H.s.bal(),
             n.H.s.n.size(), n.H.s.s.size());
      tot += n.H.s.bal();
      i++;
    }
    ck("pool = notes found", tot == (u64)C.L().pool ? 0 : "differs");
    {
      User n;
      mku(n, 9, 1);
      Ws s;
      scantx(n.k, s, C.b[6].tx[0], 6);
      u64 p = au::nperm;
      for (int r = 0; r < 200; r++) {
        double t = now();
        scantx(n.k, s, C.b[6].tx[0], 6);
        rec("scan: one foreign cell, one account", now() - t);
      }
      printf("  %.1f Poseidon a cell\n", (au::nperm - p) / 200.);
    }
  } catch (Err& e) { printf("FAILED: %s\n", e.e), fflush(0), _exit(1); }
  printf("refusals retried %d\n", NRT);
  table();
  fflush(stdout);
  _exit(0);
}
