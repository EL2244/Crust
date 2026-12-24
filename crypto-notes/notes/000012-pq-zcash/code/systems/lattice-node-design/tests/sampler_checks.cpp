// Tests the samplers against their exact laws, the rejection step at its largest offset, and the filters, Adm
// and the joint test against explicit matrices. Scores are in standard deviations; any beyond 6 fails the test.
// sampler_checks [PART [DRAWS]] runs one part: gauss, elements, digits, rejection or spectra.
#include "driver.h"
#include <functional>
#include <unistd.h>

static Rng tape;
static int failed;
static double small(double score) { return failed += !(fabs(score) < 6), score; }
static const char* yes(bool ok) { return failed += !ok, ok ? "yes" : "NO"; }

static double sigma2(double s) { return s * s / (2 * M_PI); }
// the score of a chi-square statistic, with classes of fewer than 50 expected draws joined
static double chi_square(const std::vector<double>& count, const std::vector<double>& p, double n) {
  double x = 0, c = 0, e = 0;
  int classes = 0;
  for (size_t i = 0; i < p.size(); i++) {
    c += count[i], e += n * p[i];
    if (e >= 50) x += (c - e) * (c - e) / e, classes++, c = e = 0;
  }
  return (x - (classes - 1)) / sqrt(2. * (classes - 1));
}
struct Histogram {  // of draws from D_{Z,s}, in classes of 'width' integers and by residue modulo 64
  double s, n = 0;
  int width, R;
  std::vector<double> count, residue;
  Histogram(double s, int width) : s(s), width(width), R(7 * s), count(2 * R / width + 1), residue(64) {}
  void add(int x) { n++, count[(x + R) / width]++, residue[x & 63]++; }
  double score(bool by_residue = 0) const {
    std::vector<double> p(by_residue ? 64 : count.size());
    double t = 0;
    for (int x = -R; x <= R; x++) t += exp(-M_PI * x * x / s / s);
    for (int x = -R; x <= R; x++) p[by_residue ? x & 63 : (x + R) / width] += exp(-M_PI * x * x / s / s) / t;
    return chi_square(by_residue ? residue : count, p, n);
  }
};
// The exact law of each cell of a row that reads the word e: for each multiple t of p, sums over the
// carries below and above the cell. law[u][x + R] is the probability that cell u is x.
static std::vector<std::vector<double>> cell_laws(const F& e, int R) {
  const int T = 130, CARRY = 220, X = 640, W = 2 * CARRY + 1;
  const u64 p[4] = {P0, P1, 0, P3};
  std::vector<std::vector<double>> law(64, std::vector<double>(2 * R + 1));
  std::vector<double> rho(2 * X + 1), below(65 * W), above(65 * W);
  for (int x = -X; x <= X; x++) rho[x + X] = exp(-M_PI * x * x / SX / SX) * 16 / SX;
  double total = 0;
  for (int t = -T; t <= T; t++) {
    // f(c, x, d): carry c into position u, cell x and carry d out of it
    auto each = [&](int u, auto f) {
      int digit = (e.l[u >> 4] >> 4 * (u & 15) & 15) + t * int(p[u >> 4] >> 4 * (u & 15) & 15);
      for (int c = -CARRY; c <= CARRY; c++)
        for (int x = -X + (digit + c & 15); x <= X; x += 16)
          if (int d = (digit + c - x) >> 4; abs(d) <= CARRY) f(c + CARRY, x, d + CARRY);
    };
    std::fill(below.begin(), below.end(), 0), std::fill(above.begin(), above.end(), 0);
    below[CARRY] = above[64 * W + CARRY] = 1;
    for (int u = 0; u < 64; u++)
      each(u, [&](int c, int x, int d) { below[(u + 1) * W + d] += below[u * W + c] * rho[x + X]; });
    for (int u = 63; u >= 0; u--)
      each(u, [&](int c, int x, int d) { above[u * W + c] += rho[x + X] * above[(u + 1) * W + d]; });
    for (int u = 0; u < 64; u++)
      each(u, [&](int c, int x, int d) { law[u][x + R] += below[u * W + c] * rho[x + X] * above[(u + 1) * W + d]; });
    total += above[CARRY];
  }
  for (auto& l : law)
    for (auto& x : l) x /= total;
  return law;
}
// the largest scores of the means and covariances of k variables, whose means have been taken off
struct Moments {
  int k;
  double n = 0;
  std::vector<double> sum, product;
  Moments(int k) : k(k), sum(k), product(k * k) {}
  void add(const double* x) {
    n++;
    for (int i = 0; i < k; i++) {
      sum[i] += x[i];
      for (int j = i; j < k; j++) product[i * k + j] += x[i] * x[j];
    }
  }
  template <class G> void print(G cov) const {
    double a = 0, b = 0;
    for (int i = 0; i < k; i++) {
      a = std::max(a, fabs(sum[i]) / sqrt(n * cov(i, i)));
      for (int j = i; j < k; j++)
        b = std::max(b, fabs(product[i * k + j] / n - cov(i, j)) /
                            sqrt((cov(i, i) * cov(j, j) + cov(i, j) * cov(i, j)) / n));
    }
    printf("largest of %d means %.1f, of %d covariances %.1f", k, small(a), k * (k + 1) / 2, small(b));
  }
};

// the top eigenvalue of a positive semidefinite n x n matrix, from below, by power iteration
static double top_eigenvalue(const std::vector<double>& m, int n, int rounds = 20000) {
  std::vector<double> v(n), w(n);
  for (auto& x : v) x = tape.d() - .5;
  double top = 0;
  for (int k = 0; k < rounds; k++) {
    top = 0;
    for (int i = 0; i < n; i++) {
      w[i] = 0;
      for (int j = 0; j < n; j++) w[i] += m[i * n + j] * v[j];
      top += w[i] * w[i];
    }
    top = sqrt(top);
    for (int i = 0; i < n; i++) v[i] = w[i] / top;
  }
  return top;
}
// X^T X for the matrix X of (c_j) -> sum_j c_j a_j, summed over 'rows' rows; cell(j, row, u) gives a_j
static std::vector<double> gram_of(int k, int rows, std::function<double(int, int, int)> cell) {
  int n = 64 * k;
  std::vector<double> m(n * n);
  for (int a = 0; a < k; a++)
    for (int b = 0; b < k; b++)
      for (int d = 0; d < 64; d++) {  // <a, X^d b>, which is also <X^i a, X^(i+d) b>
        double t = 0;
        for (int r = 0; r < rows; r++)
          for (int u = 0; u < 64; u++) t += cell(a, r, u) * (u >= d ? cell(b, r, u - d) : -cell(b, r, u - d + 64));
        for (int i = 0; i < 64; i++) m[(64 * a + i) * n + 64 * b + (i + d) % 64] = i + d < 64 ? t : -t;
      }
  return m;
}

static int16_t* c[6];
static int32_t* zin;
static const double g2 = (pow(256., 6) - 1) / 255;  // |g|^2 for g = (1, 16, ..., 16^5)

static void gauss() {
  puts("D_{Z,s}, 2^26 draws: chi-square scores by value and by residue modulo 64");
  for (double s : {6., 8., S0}) {
    Histogram h(s, s > 100 ? 64 : 1);
    for (int i = 0; i < 512; i++) {
      mk_ov.clear();
      sampG(tape, s, c[0], NC);
      std::vector<int> x(c[0], c[0] + NC);
      for (auto& o : mk_ov) x[o.first - c[0]] += o.second;
      for (int v : x) h.add(v);
    }
    printf("  s = %g: %.1f and %.1f\n", s, small(h.score()), small(h.score(1)));
  }
}

static void elements() {
  puts("Element columns, 2^20 rows for each kind of reading: the cells are uncorrelated, and each has its exact law");
  static F e[NR];
  for (int kind = 0; kind < 4; kind++) {
    Moments m(64);
    std::vector<Histogram> h(64, Histogram(SX, 1));
    long wrong = 0;
    for (int i = 0; i < 512; i++) {
      for (auto& x : e) x = kind == 0 ? F0 : kind == 1 ? -raw(1) : kind == 2 ? hashF("reading", 0) : tape.f();
      sampE(tape, e, 1, SX, c[0]);
      for (int r = 0; r < NR; r++) {
        double x[64];
        F s = F0;
        for (int u = 63; u >= 0; u--) {
          int v = c[0][64 * r + u];
          x[u] = v, h[u].add(v);
          if (i < 8) s = s * fu(16) + fi(v);
        }
        if (i < 8) wrong += s * raw(1) != e[r];
        m.add(x);
      }
    }
    double worst = 0;
    auto law = cell_laws(e[0], h[0].R);
    for (int u = 0; u < 64; u++)
      worst = std::max(worst, fabs(kind < 3 ? chi_square(h[u].count, law[u], h[u].n) : h[u].score()));
    printf("  %s: wrong readings %ld of 16384; ",
           kind == 0   ? "0"
           : kind == 1 ? "p - 1"
           : kind == 2 ? "one hashed value"
                       : "uniform",
           wrong);
    failed += wrong > 0;
    m.print([](int i, int j) { return i == j ? sigma2(SX) : 0; });
    printf(", of 64 chi-squares %.1f\n", small(worst));
  }
}

static void digit_blocks() {
  puts("Digit blocks, 2^24 cells for each kind of reading: mean g z / |g|^2, covariance off g");
  for (int size : {0, 6000, 1 << 21}) {
    Moments m(5);  // digits 0 to 4; the sixth follows from them
    long wrong = 0;
    for (int i = 0; i < 128; i++) {
      for (int j = 0; j < NC; j++) zin[j] = size ? tape.u() % (2 * size) - size : 0;
      sampZ(tape, zin, SX, c);
      for (int j = 0; j < NC; j++) {
        double x[5];
        i64 s = 0;
        for (int t = 5; t >= 0; t--) s = 16 * s + c[t][j];
        for (int t = 0; t < 5; t++) x[t] = c[t][j] - (1 << 4 * t) * (double)zin[j] / g2;
        wrong += s != zin[j];
        m.add(x);
      }
    }
    printf("  readings up to %d: wrong %ld; ", size, wrong);
    failed += wrong > 0;
    m.print([&](int i, int j) { return sigma2(SX) * ((i == j) - pow(16., i + j) / g2); });
    puts("");
  }
}

// The worst case of the filters: |z| is bz and c_g a constant of size 32 / |g|.
static void rejection(int n) {
  puts("The rejection step at the largest offset v");
  i64 cg[64] = {(i64)(OPZ * sqrt(g2))};
  for (int j = 0; j < NC; j++) zin[j] = (tape.u() & 1 ? 1 : -1) * (int)sqrt(BZ2 / NC);
  int kept = 0;
  double all = 0, among_kept = 0, o[3], error = 0;
  for (int i = 0; i < n; i++) {
    mk_ov.clear(), mk_padd = 0;
    sampG(tape, S0, c[0], NC);
    if (i < 20) {  // <y, v> and |v|^2 for a c_g of full degree, computed cell by cell
      i64 full[64];
      for (auto& x : full) x = tape.u() % (1 << 22) - (1 << 21);
      long double yv = 0, vv = 0;
      for (int j = 0; j < NC; j++) {
        long double v = 0;
        for (int u = 0; u < 64; u++) v += full[u] * (long double)((j & 63) >= u ? zin[j - u] : -zin[j - u + 64]);
        yv += v / g2 * c[0][j], vv += v / g2 * v / g2;
      }
      keepx(tape, c[0], zin, full, g2, S0, LM, o);
      error = std::max(error, fabs(o[2] - (double)(M_PI * (2 * yv + vv) / S0 / S0 + LM)));
    }
    bool keep = keepx(tape, c[0], zin, cg, g2, S0, LM, o);
    double score = (o[0] + o[1]) / sqrt(o[1] * sigma2(S0));  // <y + v, v>, scaled to variance 1
    all += score;
    if (keep) kept++, among_kept += score;
  }
  printf("  the exponent agrees with a direct computation within 1e-9: %s\n", yes(error < 1e-9));
  printf("  |v| = %.1f; kept %.4f of %d, against 1/M = %.4f (score %.1f)\n", sqrt(o[1]), kept / (double)n, n, exp(-LM),
         small((kept - n * exp(-LM)) / sqrt(n * exp(-LM) * (1 - exp(-LM)))));
  printf("  score of the mean of <y + v, v>: %.1f over all draws, %.1f over those kept\n", all / sqrt(n),
         small(among_kept / sqrt(kept)));
  if (n >= 200000) printf("  the offset shows before the step: %s\n", yes(all / sqrt(n) > 6));
}

struct Triple {
  double t, f, l;
};
// (t, f, l) of k columns from the explicit matrix, with l from below
static Triple explicit_triple(const Col* cs, int k, int rounds) {
  auto m = gram_of(k, NR, [&](int j, int r, int u) { return cs[j][64 * r + u]; });
  double t = 0, f = 0;
  for (int j = 0; j < k; j++) t += m[64 * j * (64 * k + 1)];
  for (double x : m) f += x * x;
  return {t / UN, f / 64 / UN / UN, top_eigenvalue(m, 64 * k, rounds) / UN};
}

static void spectra() {
  puts("The filters on challenges, against explicit matrices");
  int8_t ch[64 * K];
  for (auto& x : ch) x = tape.u() % 5 - 2;
  int id[22];
  double weight[6];
  for (int j = 0; j < 22; j++) id[j] = j;
  for (int t = 0; t < 6; t++) weight[t] = pow(16., t) / g2;
  auto row_of_c = gram_of(1, 22, [&](int, int j, int u) { return ch[64 * j + u]; });  // the spectrum of C C^T
  auto c_g = gram_of(1, 1, [&](int, int, int u) {
    double x = 0;
    for (int t = 0; t < 6; t++) x += weight[t] * ch[64 * jZ[t] + u];
    return x;
  });
  double a = opn2(ch, id, 22, 0), b = top_eigenvalue(row_of_c, 64), d = opn2(ch, jZ, 6, weight) * g2,
         e = top_eigenvalue(c_g, 64) * g2;
  printf("  |C|^2 and |c_g|^2 agree with power iteration within 1e-6: %s\n",
         yes(fabs(a / b - 1) < 1e-6 && fabs(d / e - 1) < 1e-6));

  // The columns of a padded step over one child, plus five columns with energy at one frequency.
  Led ledger;
  Acct wallet = acct(1), peer = acct(2);
  Held note = {&wallet, rnd(), rnd(), rnd(), 500};
  Plan p = plan(ledger, {{note, 0}}, std::vector<Ou>(14, Ou{&peer, 1, 1}), {&wallet, &peer}, 100, 50, 0);
  O* step = part(0, p, 0, okobj(0, wallet, p));
  Col all[24];
  for (int j = 0; j < 24; j++) all[j] = col[j < 18 ? j : jS + j - 18];
  Triple x = explicit_triple(all, 24, 300);
  joint();
  double best = 1e99, t = 64 * x.t + .14, f = sqrt(64 * x.f) + .1, l = std::max(x.l, 4.) + .07;
  for (double s = 1e-5; 2 * s * l < 1; s += 1e-5) {
    double u = 2 * s * l;
    best = std::min(best, (140 * M_LN2 + 2 * s * s * f * f * (-log(1 - u) - u) / (u * u)) / s);
  }
  double bound = sqrt((t + best) * 2 * UN) + 6 * sqrt(NC);
  puts("The joint test on the 24 byte columns of a step");
  printf("  its bound on |z| is that of Lemma S at the explicit t and f, or up to 0.1%% above: %s\n",
         yes(AJ[3] >= bound * .9999 && AJ[3] <= bound * 1.001));

  puts("Adm's two forms on five columns: bounds in floating point, and the integer test 0.1% above and below");
  static int8_t* five = al<int8_t>(5 * NC);
  for (int shaped = 0; shaped < 2; shaped++) {
    u64 norm;
    digits(step->z, five, five + NC, norm), cG1(five + 2 * NC, *step), cG3(five + 4 * NC, *step);
    for (int i = 0; shaped && i < 5 * NC; i++)
      five[i] = five[i] / 2 + lrint(9 * cos(M_PI * 21 * (i % 64 + 5 * (i / NC)) / 64 + i % NC / 64));
    Col k[5] = {five, five + NC, five + 2 * NC, five + 3 * NC, five + 4 * NC};
    Triple y = explicit_triple(k, 5, 20000);
    double z[4], exact[3] = {y.t, y.f, y.l};
    spec2(k, 5, 0, z, 0);
    double ratio[3] = {z[0] / 64 / UN / y.t, z[1] / 64 / UN / UN / y.f, z[2] / UN / y.l};
    printf("  %s: t exact, f within 0.1%% above, l within 1.5%% above: %s;", shaped ? "shaped" : "honest",
           yes(fabs(ratio[0] - 1) < 1e-12 && ratio[1] >= 1 && ratio[1] < 1.001 && ratio[2] >= 1 && ratio[2] < 1.015));
    gramI(five, 5);
    int above[3], ok = 1;
    for (int i = 0; i < 3; i++) above[i] = ceil(1001 * exact[i]);
    ok &= capI(0, 5, above);
    for (int i = 0; i < 3; i++) {
      int caps[3] = {above[0], above[1], above[2]};
      caps[i] = floor(999 * exact[i]);
      ok &= !capI(0, 5, caps) && !fpass(five, 5, caps);
    }
    printf(" accepts above and refuses below each cap: %s\n", yes(ok));
  }
}

int main(int argc, char** argv) try {
  std::string part = argc > 1 ? argv[1] : "";
  if (!std::set<std::string>{"", "gauss", "elements", "digits", "rejection", "spectra"}.count(part) ||
      (argc > 2 && atoi(argv[2]) < 1))
    return fputs("usage: sampler_checks [gauss|elements|digits|rejection|spectra [DRAWS]]\n", stderr), 2;
  init();
  unsigned char key[32] = {1};
  tape.seed(key, 1);
  for (auto& x : c) x = al<int16_t>(NC);
  zin = al<int32_t>(NC);
  if (part == "" || part == "gauss") gauss();
  if (part == "" || part == "elements") elements();
  if (part == "" || part == "digits") digit_blocks();
  if (part == "" || part == "rejection") rejection(argc > 2 ? atoi(argv[2]) : 200000);
  if (part == "" || part == "spectra") spectra();
  printf("%d checks failed\n", failed);
  fflush(stdout);
  _exit(failed);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
