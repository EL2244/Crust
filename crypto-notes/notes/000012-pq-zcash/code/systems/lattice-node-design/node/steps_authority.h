// Sig step. lane(l,row), mac(i) come from the namespace; au:: from lanes_authority.h
static W abit(int i) { return lane(au::L0 + au::LB_, i); }
static W amac(int i) { return mac(au::M0 + i); }
static W abits(int o, int n) {
  W s = abit(o + n - 1);
  for (int i = n - 2; i >= 0; i--) s = dbl(s, abit(o + i));
  return s;
}
// A z - c t1 2^13 = 2 g2 w1 + e + q K over Z[X]/(X^256+1), boxes by the lanes, at most omega hints, c in {-1,0,1}: 512
// rows for the equation and 5 for c and the hints, no wire
static void sigalg() {
  using namespace au;
  W c[256];
  for (int k = 0; k < 256; k++) c[k] = amac(oC + k);
  for (int i = 0; i < 512; i++) {
    W t = amac(oT + i), z = amac(oZ + i);
    MUST(c[i & 255], t, z);
  }
  F o = F0;
  for (int i = 0; i < 64; i++) o += P8[i];
  W oo = cst(o);
  for (int g = 0; g < 4; g++) EQ(amac(oO + g), oo);
  W s = abits(bH, 6), u = abit(bH + 6), h = amac(oH), omega = cu(ml::OMG);
  EQ(h + cma(u, fu(12), s), omega);
}
static W sigkey() {
  W x[82];
  for (int i = 0; i < 82; i++) x[i] = amac(au::oK + i);
  return hash(G_KD, x, 82);
}  // 21 permutations
// c = the element of B_60 named by two words of H_c(kd,msg,ak,w1): 9 permutations, 512 wires, 515 rows
static void sigchal(W kd, W msg, W ak) {
  using namespace au;
  W x[36] = {kd, msg, ak}, h[4];
  for (int i = 0; i < 33; i++) x[3 + i] = amac(oW + i);
  hash(G_C, x, 36, h);
  EQ(amac(oS), h[1]);
  W L = cst(CF), a = Z0;
  for (int k = 255; k >= 0; k--) {
    W f = amac(oF + k);
    if (k == 255) EQ(f, cst(fu(ml::TAU) * IP[255]));
    W t = L * (one() - f), b = amac(oM + k), u = b * L;
    a = a + u;
    L = t - u;
  }
  W q = abits(bQ, NQB), v = abit(bQ + NQB);
  q = cma(v, QT, q);
  for (int k = 255; k > 253; k--) {
    W n = abit(BO + 256 + k), z = abit(BO + 512 + k);
    q = dbl(q, n + z);
  }
  q = cma(q, CF + CF, a + a + L - one());
  EQ(h[0] + h[0], q);
}
// kd is leaf idx of the policy tree; returns ak. 3 permutations, 11 rows, 11 wires; unused leaves are 0
static W sigpol(const WSig& w, W kd, W alg, W& t, W& idx) {
  NZ_(one(), kd);
  W c = kd;
  idx = Z0;
  for (int l = 0; l < 2; l++) {
    W x[4], s = Z0, e[4];
    for (int i = 0; i < 4; i++) {
      x[i] = nw(w.sib[4 * l + i]);
      e[i] = abit(au::bI + 4 * l + i);
      MUST(e[i], x[i] - c, Z0);
      s = s + e[i];
    }
    EQ(s, one());
    W odd = e[1] + e[3];
    idx = cma(dbl(e[2] + e[3], odd), fu(l ? 4 : 1), idx);
    c = hash(G_KN, x, 4);
  }
  t = nw(w.t);
  W y = nw(w.uw);
  return hash(G_POL, {alg, t, c, y});
}
// one more signer on top of child J. n=1 opens a policy (child absent or complete; older aks shift), n=0 continues
// ak1. o = header words
static void sigcount(int J, W fj, W ak, W msg, W t, W idx, W* o) {
  TIE(J, 0, cm(fj, fu(T_OK)));
  MUST(fj, msg, H(J, AO_MSG));
  W n = abit(au::bX), c = one() - n, a = H(J, AO_NEED), h[4];
  for (int i = 0; i < 4; i++) h[i] = H(J, AO_AK + i);
  MUST(c, one() - fj, Z0);
  MUST(c, h[0] - ak, Z0);
  MUST(n, a, Z0);
#ifdef STAMPRULE
  o[0] = cu(T_OK);
  o[AO_MSG] = msg;
  o[AO_AK] = ak;
  for (int i = 1; i < 4; i++) o[AO_AK + i] = sel(n, h[i - 1], h[i]);
  o[AO_NEED] = abits(au::bN, 4);
  MUST(n, t, o[AO_NEED] + one() - a);
  W d = idx - abits(au::bL, 4);
  MUST(c, H(J, AO_LAST), d);
  o[AO_LAST] = idx + one();
  MUST(n, h[3], Z0);
  NZ_(one(), ak);
}
#else
  o[0] = cu(T_OK);
  o[AO_MSG] = msg;
  o[AO_AK] = ak;
  for (int i = 1; i < 4; i++) o[AO_AK + i] = sel(n, h[i - 1], h[i]);
  o[AO_NEED] = abits(au::bN, 4);
  MUST(n, t, o[AO_NEED] + one() - a);
  W d = idx - abits(au::bL, 4);
  MUST(c, H(J, AO_LAST), d);
  o[AO_LAST] = idx + one();
}
#endif
static void sSig(const Sw& p) {
  auto& w = wv<WSig>(p);
  ar(-1, 0);
  W f0 = f(0);
  sets_prod(Z0, Z0);
  sigalg();
  W kd = sigkey(), msg = nw(w.msg), t, idx, o[8];
  W ak = sigpol(w, kd, cu(ALG_P), t, idx);
  sigchal(kd, msg, ak);
  sigcount(0, f0, ak, msg, t, idx, o);
  for (int i = 0; i < 8; i++) out(i, o[i]);
}
static bool step_auth(const Sw& p) {
  if (p.id != S_SIG) return 0;
  sSig(p);
  return 1;
}
