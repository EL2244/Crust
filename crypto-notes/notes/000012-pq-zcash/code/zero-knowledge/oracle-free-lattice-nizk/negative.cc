// altered proofs, altered statements, false witnesses, other encodings, and proofs that fail one check each
#include "proof.h"
// the first len bits of o, with n zero bits put in at bit pos
BW spread(BW o, size_t len, size_t pos, size_t n) {
  BW x;
  o.n = 0;
  while (o.n < len) {
    if (o.n == pos)
      for (size_t i = 0; i < n; i += 32) x.put(0, 32);
    int k = min<size_t>(32, (o.n < pos ? pos : len) - o.n);
    x.put(o.get(k), k);
  }
  return x;
}
void show(const char *s, BW &o, int (*tau)[D]) {
  bool k = verify(o, tau);
  printf("%s: %d/%d/%d\n", s, k, why, tw);
}
// other encodings of one proof
void encodings(BW &o, int (*tau)[D]) {
  size_t len = sz[3];
  BW x = spread(o, len, 0, 0);
  show("same encoding", x, tau);
  for (size_t i = 0;; i++) {
    o.n = 99 * i;
    u128 v = o.get(50);
    v |= (u128)o.get(49) << 50;
    v += (u128)PR[0] * PR[0];
    if (v >> 99) continue;
    x = o;
    for (int b = 0; b < 99; b++) {
      size_t n = 99 * i + b;
      x.b[n >> 6] = (x.b[n >> 6] & ~(1ULL << (n & 63))) | (u64)(v >> b & 1) << (n & 63);
    }
    break;
  }
  show("ciphertext residue + q0", x, tau);
  x = spread(o, len, sz[0] + 18 * G + 17, 1 << 16);
  show("salt + 2^32", x, tau);
  x = spread(o, len, sz[1] + 23, 1 << 10);
  show("response + 2^32", x, tau);
  x = spread(o, len, sz[2] + 20 + 9, 1 << 23);
  show("hint position + 2^32", x, tau);
  size_t count = 0;
  int p = -1;
  o.n = sz[2];
  for (int j = 0; j < G; j++) {
    count = o.n;
    p = -1;
    for (int n = o.get(20); n--; o.get(1)) p += o.gu(p >= rK * D ? 7 : p >= rS * D ? 6 : p >= rE * D ? 5 : 9) + 1;
  }
  o.n = count;
  u64 n = o.get(20);
  x = spread(o, len, 0, 0);
  x.pu(NROW * D - 1 - p, 7);
  x.put(0, 1);
  for (int b = 0; b < 20; b++) x.b[(count + b) >> 6] ^= ((n ^ (n + 1)) >> b & 1) << ((count + b) & 63);
  show("hint past the last row", x, tau);
  x = spread(o, len, 0, 0);
  x.put(0, 8);
  show("a zero byte appended", x, tau);
  x = spread(o, len - 8, 0, 0);
  show("last byte removed", x, tau);
}
// proofs that fail one check each
void single(int (*w)[D], int (*tau)[D], RG &r) {
  BW o;
  const char *cl[] = {"wide masks on class w", "wide masks on class e", "wide masks on class *",
                      "wide masks on class L"};
  for (int t = 0; t < 4; t++) {
    double s = sig[t];
    sig[t] = .09 * stp[t];
    prove(o, w, tau, 20 + t, 1);
    sig[t] = s;
    show(cl[t], o, tau);
    printf("  the prover's norm %.4f, the verifier's %.4f\n", pn_[t], nr_[t]);
  }
  sy *= 1.1;
  prove(o, w, tau, 24, 1);
  sy /= 1.1;
  show("wide responses", o, tau);
  double s = ssalt;
  ssalt *= 1.1;
  prove(o, w, tau, 25, 1);
  ssalt = s;
  show("wide salt", o, tau);
  const char *nm[] = {"long summaries beta'", "long summaries beta", "long rounding error", "long challenge"};
  int bit[] = {1, 2, 16, 32};
  s = c2;
  c2 = C * sqrt(G / 12.); // the bound for G responses
  for (int t = 0; t < 4; t++) {
    want = bit[t];
    prove(o, w, tau, 26 + t, 1);
    want = 0;
    show(nm[t], o, tau);
  }
  c2 = s;
  for (int coin = 30; prove(o, w, tau, coin), sz[3] % 8 == 0;) coin++;
  BW x = spread(o, sz[3], 0, 0);
  x.put(1, 1);
  show("a padding bit set", x, tau);
  K2N = .28;
  show("bound on x2 lowered by 7%", o, tau);
  K2N = .30;
  // a false statement, with the challenge chosen before the hash
  w[3][77] = 2;
  mktau(w, tau);
  St st;
  memcpy(st.tau, tau, sizeof st.tau);
  P *S = new P[2];
  do {
    stmt(st, w, r, S, 0);
    kk(st, 0);
    kk(st, 1);
  } while (max(beop[0], beop[1]) > BEOP);
  delete[] S;
  vector<i64> c(G), c1(G);
  vector<int> z((size_t)2 * G * D), salt(NSALT * 256);
  alignas(64) static double y[D];
  for (auto &v : c) v = cenp(r.u() % C, C);
  for (size_t i = 0; i < z.size(); i++) {
    if (i % D == 0) r.gau(y, D, sy);
    z[i] = y[i % D];
  }
  vector<Rs> rs(G);
  Ct ct;
  pass(st, z.data(), c.data(), rs, 0, 0, ct);
  for (int again = 0;; again = 1) {
    for (size_t i = 0; i < salt.size(); i++) {
      if (i % 256 == 0) r.gau(y, 256, ssalt);
      salt[i] = y[i % 256];
    }
    if (tail(ct, salt.data(), c1.data(), again)) break;
  }
  o = BW();
  ser(o, st, z.data(), c.data(), salt.data(), rs);
  show("false statement, chosen challenge", o, tau);
}
int main(int c, char **v) {
  if (c != 2) return fputs("usage: negative G\n", stderr), 2;
  G = atoi(v[1]);
  params();
  setup(0);
  k3keys();
  RG r(5);
  k0v.resize(256);
  for (auto &x : k0v) x = r.u() % C;
  static int w[NW][D], tau[NK][D];
  BW o;
  wit(w, r);
  mktau(w, tau);
  prove(o, w, tau, 1);
  printf("honest %d\n", verify(o, tau));
  const char *nm[] = {"tf", "c", "salt", "z", "hints"};
  size_t lo[] = {0, sz[0], sz[0] + 18 * G, sz[1], sz[2]}, hi[] = {sz[0], sz[0] + 18 * G, sz[1], sz[2], sz[3]};
  for (int s = 0; s < 5; s++) {
    printf("flip %s:", nm[s]);
    for (int n = 0; n < 6; n++) {
      size_t b = lo[s] + r.u() % (hi[s] - lo[s]);
      o.b[b >> 6] ^= 1ULL << (b & 63);
      bool k = verify(o, tau);
      printf(" %d/%d", k, why);
      o.b[b >> 6] ^= 1ULL << (b & 63);
    }
    puts("");
  }
  printf("flip LSB of z[0]:");
  {
    size_t b = sz[1] + 1;
    o.b[b >> 6] ^= 1ULL << (b & 63);
    bool k = verify(o, tau);
    printf(" %d/%d\n", k, why);
    o.b[b >> 6] ^= 1ULL << (b & 63);
  }
  printf("flip LSB of salt[0]:");
  {
    size_t b = lo[2] + 1;
    o.b[b >> 6] ^= 1ULL << (b & 63);
    bool k = verify(o, tau);
    printf(" %d/%d\n", k, why);
    o.b[b >> 6] ^= 1ULL << (b & 63);
  }
  tau[1][9]++;
  printf("tau+1: %d", verify(o, tau));
  printf("/%d\n", why);
  tau[1][9] += pp - 1;
  printf("tau+p (same claim): %d", verify(o, tau));
  printf("/%d\n", why);
  tau[1][9] -= pp;
  encodings(o, tau);
  for (int b = 0; b < 3; b++) {
    wit(w, r);
    if (b == 0) w[3][77] = 2;
    if (b == 1) w[NW - 1][5] ^= 1;
    mktau(w, tau);
    if (b == 2) tau[0][0]++;
    prove(o, w, tau, 9, 1);
    bool k = verify(o, tau);
    printf("honest code on false witness %d: %d/%d norms %.3f %.3f %.3f %.3f\n", b, k, why, nr_[0], nr_[1], nr_[2],
           nr_[3]);
  }
  int a = 0, t = 0;
  for (int n = 0; n < 12; n++) {
    wit(w, r);
    mktau(w, tau);
    prove(o, w, tau, 100 + n);
    t += tries;
    a += verify(o, tau);
  }
  printf("completeness %d/12, attempts %d\n", a, t);
  single(w, tau, r);
}
