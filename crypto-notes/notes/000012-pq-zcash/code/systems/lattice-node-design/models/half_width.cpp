// How long the slim form would be if its residual used only half the width of A (Appendix G, slim form, Section 6).
//
// The program proves a reference payment, slims it, and takes the entries that the receiver cannot rebuild: five
// columns and some wires of W0. It then lays the same entries out in half columns, whose rows from 1,024 on are zero.
// The residual has half as many entries, but each half column needs its own pair (U_j, V_j).
//
// A residual's length is the ideal one for the slim form's coder: each row is Gaussian, with the covariance that the
// challenges and the columns' mean squares give, block by block. The line "ideal length of that residual" compares this with the coded bytes.
// Counts go to standard output and times to standard error.
#include "driver.h"
#include <random>
#include <unistd.h>

const int BLOCK = 32;  // rows with one covariance, as in the coder
const double PAIR = 320 * 254 / 8., COMMITMENT = 256 * 254 / 8.;  // bytes, at 254 bits a word
typedef std::vector<int8_t> Column;
typedef std::array<int8_t, 64> Challenge;

// Bytes of sum c_j s_j over the given rows.
static double ideal_bytes(const std::vector<Column> &s, const std::vector<Challenge> &c, int rows) {
  double bits = 0;
  for (int b = 0; b < rows; b += BLOCK) {
    static double cov[64][64];
    memset(cov, 0, sizeof cov);
    for (size_t j = 0; j < s.size(); j++)
      for (int u = 0; u < 64; u++) {
        double square = 0, shifted[64];
        for (int i = b; i < b + BLOCK; i++) square += s[j][64 * i + u] * s[j][64 * i + u];
        if (!square) continue;
        for (int o = 0; o < 64; o++) shifted[o] = o >= u ? c[j][o - u] : -c[j][o - u + 64];  // c X^u
        for (int x = 0; x < 64; x++)
          for (int y = 0; y <= x; y++) cov[x][y] += square / BLOCK * shifted[x] * shifted[y];
      }
    for (int t = 0; t < 64; t++) {  // LDL: the variance of entry t, given those before it
      bits += BLOCK * 0.5 * log2(2 * M_PI * M_E * cov[t][t]);
      for (int x = t + 1; x < 64; x++)
        for (int y = t + 1; y <= x; y++) cov[x][y] -= cov[x][t] * cov[y][t] / cov[t][t];
    }
  }
  return bits / 8;
}

// The shortest of 64 draws of the challenges, as with the prescribed nonce.
static double best_of_64(const std::vector<Column> &s, int rows) {
  static std::mt19937_64 rng(1);
  double best = 1e99;
  for (int nonce = 0; nonce < 64; nonce++) {
    std::vector<Challenge> c(s.size());
    for (auto &x : c)
      for (auto &y : x) y = rng() % 5 - 2;
    best = std::min(best, ideal_bytes(s, c, rows));
  }
  return best;
}

// The nonzero words (32 entries each) of some byte columns, packed into columns of the given number of rows.
static std::vector<Column> packed(const std::vector<Column> &s, int rows) {
  Column words;
  for (auto &x : s)
    for (int i = 0; i < NC; i += 32)
      if (std::any_of(&x[i], &x[i] + 32, [](int8_t v) { return v; })) words.insert(words.end(), &x[i], &x[i] + 32);
  std::vector<Column> out;
  for (size_t i = 0; i < words.size(); i += 64 * rows) {
    out.emplace_back(words.begin() + i, words.begin() + std::min(words.size(), i + 64 * rows));
    out.back().resize(64 * rows);
  }
  return out;
}

static void halve(std::vector<Column> &out, const Column &x) {
  out.emplace_back(x.begin(), x.begin() + NC / 2);
  out.emplace_back(x.begin() + NC / 2, x.end());
}

int main() {
  init();
  Led L;
  Acct A = acct(1);
  std::vector<Held> held;
  for (int i = 0; i < 2; i++) held.push_back(minto(L, A, 700)), L.filler(3600, i), blk(L, {});
  Plan P = plan(L, {{held[0], 0}, {held[1], 0}}, {{&A, 1296, 0}}, {&A}, 100, 50, 4);
  P.fill((L.h + GAP) / XG_ * XG_ - 1, 0);
  O *release = close("close", P, acts("acts", L, P, 0), A, 1);
  double loose = WIRE[release].size() - 32 * (len(release->set) + len(release->set + 4096));
  double slim = stamped(P.u, release, {}, 0).proof.size() - 1;

  // Slim leaves the unknown entries in these buffers, and the sizes of its parts in SZ.
  std::vector<Column> unknown;
  std::vector<Challenge> c(6);
  for (const int8_t *x : {col[0], col[1], col[jG], kc, col[jG + 2], kc + NC}) unknown.emplace_back(x, x + NC);
  for (int j = 0; j < 6; j++) memcpy(c[j].data(), CB + 64 * (j < 5 ? UJ[j] : jW), 64);
  double residual = slim - SZ[5], pairs = SZ[1] - SZ[0], rest = slim - residual - pairs;
  double ideal = ideal_bytes(unknown, c, NR), coder = residual / ideal;
  printf("loose form %.1f kB; slim form %.1f kB: residual %.1f (%.2f bits an entry), pairs and U_Y %.1f, rest %.1f\n",
         loose / 1e3, slim / 1e3, residual / 1e3, residual * 8 / NC, pairs / 1e3, rest / 1e3);
  double closing = SZ[2] - SZ[1];
  printf("the rest: scalars and messages %.1f, challenges and Y %.1f, the vector that closes the wiring claim %.1f "
         "(%.1f with no repeats), other words %.1f\n",
         SZ[0] / 1e3, (SZ[5] - SZ[4]) / 1e3, closing / 1e3, SM * 32 / 1e3, (SZ[4] - SZ[2]) / 1e3);
  printf("wires of W0 that the receiver lacks: %zu\n", UK[1].size());
  printf("ideal length of that residual %.1f kB, so the coder adds %.2f%%\n", ideal / 1e3, 100 * coder - 100);

  auto count = [&](const char *layout, std::vector<Column> s, int rows) {
    int sent = s.size();
    s.push_back(packed({unknown[5]}, rows)[0]);  // W0, whose pair is solved for
    double r = coder * best_of_64(s, rows), p = sent * PAIR + COMMITMENT;
    printf("%-40s %2d pairs: residual %.1f (%.2f bits), pairs and U_Y %.1f, in all %.1f kB\n", layout, sent,
           r / 1e3, r * 8 / (64 * rows), p / 1e3, (r + p + rest) / 1e3);
  };
  count("full width, as built", {unknown.begin(), unknown.begin() + 5}, NR);
  std::vector<Column> halves;
  for (int j = 0; j < 5; j++) halve(halves, unknown[j]);
  count("half width, each column cut in two", halves, NR / 2);
  halves.resize(4);
  for (auto &x : packed({unknown[2], unknown[3], unknown[4]}, NR / 2)) halves.push_back(x);
  count("half width, stage columns packed", halves, NR / 2);

  // The loose form sends every masked column's pair, so halving them costs more than the shorter z saves.
  int masked = 0;
  for (int j = 0; j < K; j++) masked += !om(j, release->G1 + MO);
  double z_bytes = 0;
  for (int i = 0; i < NC; i++) z_bytes += release->z[i] * release->z[i];
  z_bytes = NC / 16. * log2(2 * M_PI * M_E * z_bytes / NC);
  printf("loose form at half width: %d pairs in place of %d, at least %.0f kB\n", 2 * masked, masked,
         (loose - z_bytes / 2 + masked * 320 * 32) / 1e3);

  // Half columns do not commit to the child's z under A, so steps would carry a claim about A, like the one about B.
  // That costs a pass over A for each child's claim, and one for the new claim.
  static F w[NR], row[256], lane[NR];
  for (int i = 0; i < NR; i++) w[i] = hashF("w", i);
  std::vector<double> by_rows, by_lanes;
  for (int r = 0; r < 21; r++) {
    const F *a[64];
    double t = now();
    for (int rho = 0; rho < KAP; rho++)
      for (int i = 0; i < NR; i += 64) {
        for (int k = 0; k < 64; k++) a[k] = KA + (rho * NR + i + k) * 64;
        vlin(row + 64 * rho, a, w + i, 64, 64, 1, i);
      }
    by_rows.push_back(now() - t), t = now();
    for (int rho = 0; rho < KAP; rho++) {
      for (int u = 0; u < 64; u++) a[u] = KA + rho * NR * 64 + u;
      vlin(lane, a, w + 64 * rho, 64, NR, 64, rho);
    }
    by_lanes.push_back(now() - t);
  }
  std::sort(by_rows.begin(), by_rows.end()), std::sort(by_lanes.begin(), by_lanes.end());
  printf("a pass over A takes %d products\n", KAP * NC);
  fprintf(stderr, "a pass over A: %.2f ms for the new claim, %.2f ms for a child's claim\n", by_rows[10] * 1e3,
          by_lanes[10] * 1e3);
  fflush(0);
  _exit(0);
}
