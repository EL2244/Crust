// set relations of the sync steps on the node; included inside namespace rl. del() follows the mock's check order;
// links are node checks (C_SLINK)
static void sets_ingest(W f0, W c, W g0, W g1) {
  free2();
  W n = one() - g1;
  del();
  rel(F_L, f0);
  rel(Q_M0, f0 - f0 * c);
  if (!del()) rel(C_O0, one() - g0);
  if (del()) return;
  rel(B_O1, n);
  rel(P_1, Z0 - n);
  rel(S_L1, f0);
  rel(S_R1, f0);
  rel(A_O0, f0);
  rel(P_0, Z0 - f0);
  rel({S_R0});
  (::out)(O_M + 3 + W_R, ::one);
}
static void sets_route(W f1, W c0, W c1, W sp, W R, W k0, W k1) {
  del();
  del();
  rel({F_L});
  rel(Q_M0, one() - c0);
  rel(Q_M1, one() - c1);
  if (!del()) {
    rel({B_O0O1, S_L1}, {P_1});
    rel(S_R1, f1);
  }
  bool a = del(), b = del();
  if (!a && !b) {
    rel(Q_N, sp);
    rel(P_0 + 1, sp);
    rel(P_0, sp * R);
    rel(A_O0, sp * k0);
    rel(Q_K1, sp * k1);
  }
  if (!del()) rel(C_O0, one() - sp);
}
