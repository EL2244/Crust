// The simulator of Lemma Sim (Appendix B, Section 5) on the fold as built. Under a key with planted short
// kernel vectors it forges a masked proof with a given public part, releases it, and compares such releases
// with real ones. Build with -DREAL. simulator TRIES RELEASES
#include "driver.h"
#include <unistd.h>

static int16_t* kernel[64];  // u_t = X^t e_0 + (16 - X) k_t

// Draws 64 ternary columns k_t of density 0.3, and solves the last 64 columns of the key so that A u_t = 0.
static void plant() {
  for (int i = 1; i < 64; i++) ITW[i] = inv(TW[i]);
  I64 = inv(fu(64));
  Rng g;
  unsigned char seed[32] = {9};
  g.seed(seed, 0);
  F* hat = al<F>((size_t)64 * NC);
  for (int t = 0; t < 64; t++) {
    int16_t* u = kernel[t] = al<int16_t>(NC);
    for (int i = 0; i < NR; i++)
      for (int a = 0; a < 63; a++) {
        int x = g.u() % 20, k = x < 3 ? 1 : x < 6 ? -1 : 0;
        u[64 * i + a] += 16 * k, u[64 * i + a + 1] -= k;
      }
    u[t]++;
    for (int i = 0; i < NC; i++) hat[(size_t)t * NC + i] = fi(u[i]);
    for (int i = 0; i < NR; i++) ntt64(hat + (size_t)t * NC + 64 * i);
  }
  for (int i = 0; i < KAP * NR; i++) ntt64(KA + 64 * i);
  const int first = NR - 64;
  for (int slot = 0; slot < 64; slot++) {
    static F m[64][68];
    for (int t = 0; t < 64; t++) {
      const F* h = hat + (size_t)t * NC + slot;
      for (int i = 0; i < 64; i++) m[t][i] = h[64 * (first + i)];
      for (int o = 0; o < KAP; o++) {
        Acc a;
        for (int i = 0; i < first; i++) a.mac(h[64 * i], KA[(o * NR + i) * 64 + slot]);
        m[t][64 + o] = -a.red();
      }
    }
    for (int c = 0; c < 64; c++) {
      int p = c;
      while (m[p][c] == F0) p++;
      std::swap(m[p], m[c]);
      F k = inv(m[c][c]);
      for (auto& x : m[c]) x *= k;
      for (int r = 0; r < 64; r++) {
        F x = m[r][c];
        if (r != c)
          for (int j = c; j < 68; j++) m[r][j] -= x * m[c][j];
      }
    }
    for (int i = 0; i < 64; i++)
      for (int o = 0; o < KAP; o++) KA[(o * NR + first + i) * 64 + slot] = m[i][64 + o];
  }
  for (int i = 0; i < KAP * NR; i++) intt64(KA + 64 * i);
}

// The blank proof: zero columns but the set's, zero rounds, true wiring and key claims. If u is given, it
// opens the zero commitment of column j. Returns the reason if the last challenges or z are out of range.
static F point[LN];
static double norm_sum;
static const char* blank(Obj& o, const int16_t* u, int j) {
  static F er[NR], U[256], T[64];
  static int32_t* z = al<int32_t>(NC);
  const F* sg = o.G1 + SG;
  memset(col[0], 0, (size_t)K * NC);
  cells(col[jS + 4], o.set, 8192);
  commit((Col*)col + jS + 4, 2, o.G1 + 256 * (jS + 4));
  cG1(gout, o);
  Col g[2] = {gout, gout + NC};
  commit(g, 2, o.UG);
  pre2(o.UG, o.T);
  Sp<F> sp(F0);
  sp.abT(o.T), sp.abT(o.T + 64);
  for (int i = 0; i < NZ; i++) sp.sq();
  prehash(o.Uy, 256, 0, o.T + 128);
  sp.abT(o.T + 128);
  F zero[21] = {}, rx[LX];
  for (int b = 0; b < LX; b++) sp.ab(zero, 7), rx[b] = sp.sq() + sg[3 + b];
  sp.ab(zero, 21);
  lam(rx, sp.sq() + sg[18]);
  for (int b = 0; b < LN; b++) {
    sp.ab(zero, 3);
    F x = point[b] = sp.sq() + sg[21 + b];
    int np = NR >> (b + 1), nq = nqp(b);
    if (b == 9) q8();
    vfoldrows(lE, b ? lE : lE0, SE, np, x);
    fld(lQ, 64, 0, nq, x);
    memset(lQ + 64 * nq, 0, 2048);
    fld(lL, 2, 0, np, x);
  }
  eqF(point, LN, er);
  evZ((Col*)col, K, er, o.G3);
  if (u) evalV16(&u, 1, er, o.G3 + 64 * j);
  F* mu = o.G3 + 64 * K;
  memcpy(mu, lE, 32 * SE);
  for (int i = 0; i < 64; i++) mu[SE + i] = lQ[i] + lL[i > 61], lL[i > 61] += lL[i > 61];
  for (int i = 0; i < NID; i++) mu[S + i] = dot(er, lV + i * NR, (SR[i].nw + 7) & ~7);
  for (int l = 0; l < NXL; l++) mu[S + NID + l] = dot(er, lX + l * LS, NR);
  rowsB(er, mu + SM);
  cG3(gout, o);
  commit(g, 1, U);
  prehash(U, 256, 1024, T);
  sp.abT(T, &o.nonce);
  sp.sq();
  int8_t c[NCE * 96];
  bool ok = true, narrow = true;
  u64 top_word;
  for (int x = 0; x < NCE; x++) ok &= cdig(sp.sq() + sg[33 + x], c + 96 * x, top_word);
  for (auto& x : c) x -= 2;
  fold((Col*)col, K, c, z);
  if (u) fold16(&u, 1, c + 64 * j, z);
  double n = 0;
  for (int i = 0; i < NC; i++) narrow &= abs(z[i]) < ZL, o.z[i] = z[i], n += (double)z[i] * z[i];
  if (u) norm_sum += n / (1ULL << 42);
  o.hu = o.pk = 0;
  return !ok || !cfil(c) ? "challenge cap" : narrow ? 0 : "wide entry";
}

// The amount by which the closing equation FIN2 fails, and the number of kinds of check that fail.
static F gap(Obj& o, int* failing = 0) {
  o.hu = 0;
  decide(o);
  if (failing)
    for (int c = 0; c <= C_N; c++) *failing += c != C_FIN2 && c != C_LC && c != C_ZBITS && c != C_CBITS && B.nfail[0][c];
  static int row;  // found on a blank proof that fails no other check
  for (int r = PR; r < B.N10 && !row; r++)
    if (B.v[B.m[1][r]] * B.v[B.m[2][r]] != B.v[B.m[3][r]]) row = r;
  return B.v[B.m[2][row]];
}

// One try. Returns the reason for a failure, or 0.
static int other_checks;
static const char* simulate(const F* header, const F* set, Obj& o) {
  memset(&o, 0, sizeof o);
  memcpy(o.set, set, sizeof o.set);
  F* ms = o.G1 + MO;
  ms[M_ONE] = ms[M_F] = ms[M_MB] = F1, ms[M_VK] = VK;
  memcpy(o.hd(), header, 512);
  for (int i = 0; i < NSG; i++) o.G1[SG + i] = rnd();
  const int j = cB[14];
  blank(o, 0, j);
  F a = gap(o, &other_checks), eq0 = F1;
  for (int b = 0; b < LN; b++) eq0 *= F1 - point[b];
  o.G3[64 * j] += F1;
  F d = a * inv((a - gap(o)) * eq0) * raw(1);  // the integer that row 0 must read
  static int16_t* u = al<int16_t>(NC);
  memset(u, 0, 2 * NC);
  for (int t = 0, carry = 0; t < 64; t++) {
    int x = (d.l[t / 16] >> 4 * (t % 16) & 15) + carry;
    carry = x > 8, x -= 16 * carry;
    for (int i = 0; i < NC; i++) u[i] += x * kernel[t][i];
  }
  const char* e = blank(o, u, j);
  return e ? e : Decide(o);
}

// The words that are equal in all proofs of a sample.
struct Constants {
  std::vector<F> word;
  std::vector<bool> same;
  void add(const Obj& o) {
    const F* x = o.G1;
    int n = offsetof(Obj, z) / 32;
    if (word.empty()) word.assign(x, x + n), same.assign(n, true);
    for (int i = 0; i < n; i++)
      if (x[i] != word[i]) same[i] = false;
  }
  int count() const { return std::count(same.begin(), same.end(), true); }
  int differ(const Constants& o) const {
    int d = 0;
    for (size_t i = 0; i < word.size(); i++) d += same[i] != o.same[i] || (same[i] && word[i] != o.word[i]);
    return d;
  }
};

int main(int, char** argv) try {
  int tries = atoi(argv[1]), n = atoi(argv[2]);
  key_edit = plant;
  init();
  RETRY = 0;
  Led ledger;
  Acct payer = acct(1), payee = acct(2);
  Held notes[2] = {minto(ledger, payer, 700), minto(ledger, payer, 700)};
  blk(ledger, {});
  Plan p = plan(ledger, {{notes[0], 0}, {notes[1], 0}}, {{&payee, 1300, 0}}, {&payer}, 100, 50, 0);
  p.fill(ledger.h + GAP - 1, 10);
  O* spends = acts(0, ledger, p, 0);
  const int output = OL;  // the output that the closing step still has to prove
  auto release = [&] { return OL = output, close(0, p, spends, payer, 1); };
  O *real = release(), *f = nO();
  static F large[8192];
  VF roots(8191);
  for (auto& x : roots) x = rnd();
  expect(roots, large);
  const F* sets[2] = {real->set, large};
  for (int k = 0; k < 2; k++) {
    std::map<std::string, int> why;
    norm_sum = 0;
    for (int i = 0; i < tries; i++) {
      const char* e = simulate(real->hd(), sets[k], *f);
      why[e ? e : "accepted"]++;
    }
    printf("%d roots, %d tries:", top(sets[k], 8192), tries);
    for (auto& w : why) printf(" %s %d;", w.first.c_str(), w.second);
    printf(" mean |z|^2 = %.2f * 2^42\n", norm_sum / tries);
  }
  printf("blank proofs that fail a check other than FIN2 and the ranges of challenges: %d\n", other_checks);
  Constants sample[2];
  int refused = 0;
  for (int i = 0; i < n; i++) {
    Fr frame;
    while (simulate(real->hd(), real->set, *f)) {}
    try {
      O* o = one1(0, S_ID, f, 0, 1);
      if (Decide(*o)) throw Err{"rejected"};
      sample[0].add(*o);
    } catch (Err&) { refused++; }
    sample[1].add(*release());
  }
  printf("%d simulated and %d real releases of one payment: %d refused; constant words %d and %d, of which %d differ\n",
         n, n, refused, sample[0].count(), sample[1].count(), sample[0].differ(sample[1]));
  fflush(stdout);
  _exit(0);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
