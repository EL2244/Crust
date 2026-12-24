// Second fold: sizes, changed proofs, and the forgery stopped by the test of the high halves. second_fold
// [REPEATS]; an argument makes it print times instead.
#include "second_fold.h"
#include <gmpxx.h>

static Folded *f, *g;
static bool good = 1;
static const char* verdict(const char* e, bool accepted = 0) { return good &= !e == accepted, e ? e : "accepted"; }
static void changed(const char* what, std::function<void(Folded&)> change) {
  *g = *f, change(*g);
  printf("  %-34s %s\n", what, verdict(DecideFolded(*g)));
}

// Integral LLL (Cohen, A Course in Computational Algebraic Number Theory, Algorithm 2.6.7)
typedef std::vector<mpz_class> Vec;
static void lll(std::vector<Vec>& b) {
  int n = b.size(), k = 1, most = 0;
  std::vector<Vec> l(n, Vec(n));
  Vec d(n + 1);
  auto dot = [&](int i, int j) {
    mpz_class s;
    for (int t = 0; t < n; t++) s += b[i][t] * b[j][t];
    return s;
  };
  auto reduce = [&](int k, int j) {
    mpz_class q = 2 * l[k][j] + d[j + 1], m = 2 * d[j + 1];
    mpz_fdiv_q(q.get_mpz_t(), q.get_mpz_t(), m.get_mpz_t());
    if (q == 0) return;
    for (int t = 0; t < n; t++) b[k][t] -= q * b[j][t];
    l[k][j] -= q * d[j + 1];
    for (int i = 0; i < j; i++) l[k][i] -= q * l[j][i];
  };
  d[0] = 1, d[1] = dot(0, 0);
  while (k < n) {
    if (k > most) {
      most = k;
      for (int j = 0; j <= k; j++) {
        mpz_class u = dot(k, j);
        for (int i = 0; i < j; i++) u = (d[i + 1] * u - l[k][i] * l[j][i]) / d[i];
        (j < k ? l[k][j] : d[k + 1]) = u;
      }
    }
    reduce(k, k - 1);
    if (100 * d[k + 1] * d[k - 1] < 99 * d[k] * d[k] - 100 * l[k][k - 1] * l[k][k - 1]) {
      std::swap(b[k], b[k - 1]);
      for (int j = 0; j < k - 1; j++) std::swap(l[k][j], l[k - 1][j]);
      mpz_class m = l[k][k - 1], B = (d[k - 1] * d[k + 1] + m * m) / d[k];
      for (int i = k + 1; i <= most; i++) {
        mpz_class t = l[i][k];
        l[i][k] = (d[k + 1] * l[i][k - 1] - m * t) / d[k];
        l[i][k - 1] = (B * t + m * l[i][k]) / d[k + 1];
      }
      d[k] = B;
      k = std::max(1, k - 1);
    } else {
      for (int j = k - 2; j >= 0; j--) reduce(k, j);
      k++;
    }
  }
}
static mpz_class integer(const F& x) {
  F y = x * raw(1);
  mpz_class z;
  mpz_import(z.get_mpz_t(), 4, -1, 8, 0, 0, y.l);
  return z;
}
// small integers e with sum a_i e_i = t modulo p
const int TERMS = 40;
static bool small_solution(const F* a, const F& t, int* e) {
  const int n = TERMS + 1, M = 64;
  std::vector<Vec> b(n, Vec(n));
  F k = inv(a[0]);
  b[0][0] = integer(-F1) + 1;
  for (int i = 1; i < TERMS; i++) b[i][0] = integer(-a[i] * k), b[i][i] = 1;
  b[TERMS][0] = integer(t * k), b[TERMS][TERMS] = M;
  lll(b);
  for (auto& v : b)
    if (abs(v[TERMS]) == M) {
      for (int i = 0; i < TERMS; i++) e[i] = v[i].get_si() * sgn(v[TERMS]);
      return 1;
    }
  return 0;
}
// The forger proves a false step, and then changes one value V_j so that FIN2 holds. The response that fits the
// false value is z + c_j e, for a short column e in the high rows with that value. It parks -c_j e in the high rows
// of the columns for z_lo, where it restores the commitment.
const int LIE = 13;
static int small[TERMS];
typedef SecondProver::Where Where;
static void forge(Where where, SecondProver& p, O& o) {
  static int16_t* parked = al<int16_t>(NC);
  static F er[NR];
  if (where == p.READINGS_DUE) {
    p.readings(o);
    F lie = -p.v2.gap(*p.f, p.ch) * inv(p.v2.onV[64 * LIE]);
    o.G3[64 * LIE] += lie;
    eqF(p.ch + POINT_R, LN, er);
    if (!small_solution(er + HR, lie, small)) puts("no small solution"), exit(1);
  }
  if (where == p.RESPONSE) {
    memset(parked, 0, 2 * NC);
    for (int i = 0; i < TERMS; i++)
      for (int u = 0; u < 64; u++) {
        int d = small[i] * p.c1[64 * LIE + u];
        p.z[NC + 64 * i + u] += d, parked[HC + 64 * i + u] = -d;
      }
    p.parked = parked;
  }
}

int main(int argc, char** argv) try {
  init();
  two_inputs();
  setup_second();
  f = al<Folded>(1), g = al<Folded>(1);
  if (argc > 1) {
    std::vector<double> t[4];
    O *o = al<O>(1), *back = al<O>(1);
    for (int i = 0; i < atoi(argv[1]); i++) {
      double t0 = now();
      input[0].release(*o);
      By plain = pack(*o, OA->Uy, DUM->Uy, 1);
      double t1 = now();
      if (unpack(plain, *back) || Decide(*back)) return 1;
      double t2 = now();
      ReleaseFolded(input[0], *f);
      By p = pack(*f);
      double t3 = now();
      if (unpack(p, *g) || DecideFolded(*g)) return 1;
      t[0].push_back(t1 - t0), t[1].push_back(t2 - t1), t[2].push_back(t3 - t2), t[3].push_back(now() - t3);
    }
    const char* name[4] = {"release and pack", "unpack and check", "release with a second fold, and pack",
                           "unpack and check it"};
    for (int k = 0; k < 4; k++)
      std::sort(t[k].begin(), t[k].end()), printf("%-38s median %.0f ms\n", name[k], t[k][t[k].size() / 2] * 1e3);
    fflush(stdout);
    _exit(0);
  }
  printf("FIN2 reads %d values; field elements and integers take %zu bytes\n", READINGS, offsetof(Folded, z));
  size_t lo = ~0, hi = 0;
  int accepted = 0, n = 100, retries = 0;
  for (int i = 0; i < n; i++) {
    const char* e = ReleaseFolded(input[i & 1], *f);
    By p = pack(*f);
    accepted += !e && !unpack(p, *g) && !DecideFolded(*g);
    size_t s = p.size() - 32 * (top(f->set, 8192) + 1);
    lo = std::min(lo, s), hi = std::max(hi, s), retries += f->nonce[0] + f->nonce[1];
  }
  printf("%d of %d accepted, %zu to %zu bytes without the set, %d retries at the second level\n", accepted, n, lo, hi,
         retries);
  good &= accepted == n;
  printf("of the 28 listed commitments, the first level's checks read those of columns");
  for (int t = 0; t < 28; t++)
    if (!z0(second->v2.onU + 256 * t, 256)) printf(" %d", hidden_col(t));
  puts("");

  puts("Changes");
  changed("the header", [](Folded& o) { o.header[1] += F1; });
  changed("the set", [](Folded& o) { o.set[0] += F1; });
  changed("a shift of the first level", [](Folded& o) { o.shift[4] += F1; });
  changed("a shift of c", [](Folded& o) { o.shift[40] += F1; });
  changed("U_Y", [](Folded& o) { o.Uy[1] += F1; });
  changed("U_0", [](Folded& o) { o.U0[1] += F1; });
  changed("lambda*", [](Folded& o) { o.mu[1] += F1; });
  changed("the scalar for the links", [](Folded& o) { o.sc[LINKS] += F1; });
  changed("a reading", [](Folded& o) { o.reading[5] += F1; });
  for (int j : {0, 4, 5, 8, 9}) changed("a commitment to a half column", [=](Folded& o) { o.U[j][7] += F1; });
  changed("the norm", [](Folded& o) { o.norm--; });
  changed("the first nonce", [](Folded& o) { o.nonce[0]++; });
  changed("a coefficient of the sumcheck", [](Folded& o) { o.row2[9][2] += F1; });
  changed("a value", [](Folded& o) { o.V[3][9] += F1; });
  changed("alpha*", [](Folded& o) { o.alpha[200] += F1; });
  changed("the second nonce", [](Folded& o) { o.nonce[1]++; });
  changed("an entry of z_2", [](Folded& o) { o.z[5]++; });
  changed("an entry in the high half of z_2", [](Folded& o) { o.z[HC + 5]++; });
  By p = pack(*f);
  int refused = 0;
  for (int i = 0; i < 300; i++) {
    By c = p;
    c[lo64(rnd()) % c.size()] ^= 1 << (i & 7);
    refused += unpack(c, *g) || DecideFolded(*g);
  }
  printf("Single bits flipped in the packed form: %d of 300 refused\n", refused);
  good &= refused == 300;

  puts("Deviating provers");
  auto attempt = [&](const char* what, Input& in, bool accepted = 0) {
    if (const char* e = ReleaseFolded(in, *g)) throw Err{e};
    printf("  %s: %s\n", what, verdict(DecideFolded(*g), accepted));
  };
  second->cheat = [](Where where, SecondProver& p, O&) { p.z[77] += where == p.RESPONSE; };
  attempt("another response is committed", input[0]);
  second->cheat = [](Where where, SecondProver& p, O&) { p.Y[3] ^= 4 * (where == p.PROJECTION); };
  attempt("a word of Y_2 is changed", input[0]);
  second->cheat = 0;
  Input false_step = input[0];
  wv<WGen>(false_step.step).x += F1;
  force = 1;
  attempt("a merge to another anchor", false_step);
  second->cheat = forge;
  attempt("the same, with a false value and a short vector parked in high rows", false_step);
  test_high_half = 0;
  printf("  without the factor 1 - rho_2: %s\n", verdict(DecideFolded(*g), 1));
  fflush(stdout);
  _exit(!good);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
