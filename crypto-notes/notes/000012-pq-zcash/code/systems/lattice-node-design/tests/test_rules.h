// Rules that only the tests of the fold register, on free places of the registry. Included by ../node/node_api.h.
// Proofs of type T_TEST and T_MARK may carry any set.
static void test_header(int type) { out(0, cu(type)); }
static bool test_rule(const Sw& p) {
  switch (p.id) {
    case R_PAIR:  // takes two children of any type and reads nothing of them
      ar(1, 1);
      test_header(T_TEST);
      return 1;
    case R_WORDS:  // writes 15 header words of the prover's choice, over any set
      ar(0, 0);
      test_header(T_TEST);
      for (int i = 1; i < 16; i++) out(i, nw(p.w[i]));
      rel({});
      return 1;
    case R_MARK:  // writes its type alone, over any set
      ar(0, 0);
      test_header(T_MARK);
      rel({});
      return 1;
    case R_NAMED:  // shows one word of the digest under its set's name
      ar(0, 0);
      test_header(T_TEST);
      out(1, in(I_NM));
      rel({});
      return 1;
    case R_COLUMNS:  // copies the two columns of its child's set by two identities
      ar(1, 0);
      test_header(T_TEST);
      rel({A_O0, S_L0, B_O1, S_L1}, {P_0, P_1});
      return 1;
    case R_NORM:  // O_0 = u^2 - T v^2 for the even and odd parts of its child's low column, and O_1 = 1
      ar(1, 0);
      free2();
      test_header(T_TEST);
      rel({Q_N, Q_K1, A_O0, P_0 + 1});
      return 1;
  }
  return 0;
}
