// Rules that only pad_leaks registers. Included by ../node/node_api.h.
static bool test_rule(const Sw& p) {
  switch (p.id) {
  case R_ANY:  // outputs any set
    ar(0, 0);
    out(0, cu(T_TEST));
    rel({});
    return 1;
  case R_ECHO: {  // keeps its child's header and set, and copies the low column's value at a private point to 1,000
                  // wires
    ar(1, 0);
    copyh();
    sets_prod(one(), Z0);
    msg(M_A, nw(p.w[0]));
    W y = in(I_W);
    for (int i = 0; i < 1000; i++) req(nw(y.v()), y);
    return 1;
  }
  }
  return 0;
}
