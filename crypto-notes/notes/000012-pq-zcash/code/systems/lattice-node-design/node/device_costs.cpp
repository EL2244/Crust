// operation counts and native timings with the permutation memo off: device_costs ROW
#include "world.h"
int main(int ac, char** av) {
  winit(atoi(av[1]));
  printf("row %d\n", DKID);
  MM.on = 0;
  LDEL = 1 << L_PROOF;
  Chn& C = *new Chn;
  User A, Bo, Sx, G;
  mku(A, 1, 1);
  mku(Bo, 2, 1);
  mku(Sx, 4, 1, 0, ALG_S);
  mku(G, 3, 3, 2);
  C.mine({}, {mint(A, 700), mint(A, 650), mint(Sx, 900), mint(Sx, 800), mint(G, 900), mint(G, 800)});
  for (int i = 0; i < 5; i++) C.mine();
  Rq q;
  q.p = {{Bo.ad(), 1100, "invoice 17"}};
  Bu o;
  for (int r = 0; r < 200; r++) {
    double t = now();
    F x = Hn(G_PK, {fu(r), F1});
    rec("one permutation", now() - t);
    t = now();
    Bo.ad();
    rec("address", now() - t);
  }
  int k = 0;
  for (User* u : {&A, &Sx, &G}) {
    const char* l[3] = {"APPROVE Poseidon signer", "APPROVE stock signer", "APPROVE Poseidon signer, member of 2-of-3"};
    Ses S;
    u64 a[4] = {}, att = 0;
    int N = 300;
    scan(u->k, u->H.s, C);
    for (int i = 0; i < N; i++) {
      u->H.log.clear();
      double t = now();
      if (auto e = Build(u->H, C, q, RN(), S)) puts(e);
      rec("Build", now() - t);
      want(q, S, C);
      Req r = S.req(0);
      KC = 0;
      static Ap p;
      u64 b[4] = {au::nperm, ml::nkec, nB2, ml::nmq};
      t = now();
      if (auto e = approve(u->sd[0], r, user, RN(), p)) puts(e);
      rec(l[k], now() - t);
      a[0] += au::nperm - b[0];
      a[1] += ml::nkec - b[1];
      a[2] += nB2 - b[2];
      a[3] += ml::nmq - b[3];
      att += p.s[0].s.att;
      if (!sigok(p.s[0], u->k.a[0].p)) puts("BAD SIG");
      KC = 1;
    }
    printf(
        "%s: %.1f Poseidon, %.0f Keccak-f, %.0f BLAKE2b blocks (ids, %s2 streams apart), %.0fk products, %.2f attempts\n",
        l[k], a[0] * 1. / N, a[1] * 1. / N, a[2] * 1. / N, DKID ? "Enc, " : "", a[3] / 1e3 / N, att * 1. / N);
    press(*u, S, S.req(0));
    auto e = Prove(C, S, o);
    printf("  mined (ideal facts, real signature): %s\n", e ? e : C.mine({o}) ?: "ok");
    k++;
  }
  User n;
  mku(n, 9, 1);
  Ws s;
  scantx(n.k, s, o, 6);
  for (int r = 0; r < 300; r++) {
    double t = now();
    scantx(n.k, s, o, 6);
    rec("scan, foreign cell", now() - t);
    Ws z;
    t = now();
    scantx(Bo.k, z, o, 6);
    rec("scan, cell that pays us", now() - t);
  }
  table();
  fflush(stdout);
  _exit(0);
}
