// The history proof. Headers carry a running digest of each block proof's format, statement and last transcript state.
//   compile s out.pg block                  the check of a block proof, which also exports that state
//   compile k out.pg block [a.pg ...]       link: each of two runs verifies a block proof and extends the digest, or
//                                           (hidden bit clear) leaves it as it is
//   compile h out.pg link self [a.pg ...]   history: each of two runs verifies a link or a history proof of lower depth,
//                                           and joins its two ranges. self is a format of the same shape as this one
// Both have the statement (digest of the history format, depth | from, to | from, to), and are padded to one shape.
// links list their claims as history steps do: nl tables of programs, and two for the child's own
struct Vl : Vt {
  using Vt::Vt;
  L own(int k) {
    L t = Vf::own(k);
    defer(0, FL[0]);
    return t;
  }
};
struct Vh : Vu {
  using Vu::Vu;
  void first(TV tv, array<u32, 8> &) {
    R(t, TMAX)
      if (t < TP || LOW[t] || t == TY.z[1]) tv(t);
  }
};
// x < y, both below 2^32
static void below(const L &x, const L &y) {
  u32 hi = mid([](int i) { return (u128)(i > 31) << i; });
  L lt;
  CK(70, ap(x, hi));
  CK(70, ap(y, hi));
  R(i, 32) lt = dot({{bit(x, i) + bit(y, i), bit(y, i) + lt}}, lt);
  CK(71, lt + 1);
}
static void history(int k, int c, char **v) {
  if (k == 's') {
    Vf a(f1);
    a.run();
    out2(a.D);
    out2({a.st[0], a.st[1]});
    return;
  }
  gamma_in(3);
  if (k == 'k') {
    int nl = 2;
    R(t, TMAX) nl += !!LOW[t];
    L2 from = {in(), in()};
    L live = bit(in(), 0);
    Vl a(f1, nl);
    a.run();
    sec = "link";
    if (DEL == 72) a.D = {in(), in()};
    if (DEL == 73) a.st[0] = in(), a.st[1] = in();
    L2 to = dig({from[0], from[1], a.k0, a.k1, a.D[0], a.D[1], a.st[0], a.st[1]}, TAG_STUB);
    out2(from);
    R(i, 2) out(dot({{live, to[i] + from[i]}}, from[i]));
    if (c > 4) unify(c - 4, v + 4);
    return;
  }
  *cl = f1;
  fm_load(cl + 1, v[4]);
  TY.z[1] = cl[1].tab[0];
  LV e{in(), in()};
  CK(65, {{e[1], e[0]}}, 0);
  CK(68, e[0] + e[1] + 1);
  Vh a(2, e, {GA[0], GA[1]});
  a.run(DEL == 74 ? LV{} : LV{GA[0], GA[1]});
  sec = "join";
  u32 w = nw(); // public words have no views
  row({}, Wd(3), w);
  below(a.S[2], Wd(w));
  R(i, 2) CK(75, a.S[5 + i] + a.S[7 + i]);
  out2({a.S[3], a.S[4]});
  out2({a.S[9], a.S[10]});
  if (c > 5) unify(c - 5, v + 5);
}
