// Tries to link a release to one of two inputs with the same public part, with all masks on and with each one off
// (Appendix G, Section 3, hiding). The linker is given the pads of the blinding step. links RELEASES
#include "views.h"

static bool good = 1;

// Is d, in every slot, a multiple of the key's last column?
static bool in_last_column(const F* d) {
  static F k[256];
  if (k[0] == F0)
    for (int o = 0; o < 4; o++) memcpy(k + 64 * o, KA + (o * NR + 2047) * 64, 2048), ntt64(k + 64 * o);
  for (int s = 0; s < 64; s++)
    for (int o = 1; o < 4; o++)
      if (d[s] * k[64 * o + s] != d[64 * o + s] * k[s]) return 0;
  return 1;
}

// Tests 0 to 4 replay mode A on a candidate input. Bit m of the result says that test m matched.
static int32_t* guess_z[2];
static unsigned tests_on_input(const View& v, int candidate) {
  static O* a = al<O>(1);
  static int16_t *plain = al<int16_t>(NC), *z2 = al<int16_t>(2 * NC);
  const F* G1 = v.b->G1;
  F x0, uy[256], u[256];
  replay_a(v, input[candidate], *a, [&](At w, void* p, void* q) {
    switch_off(1 << SHIFTS_A | 1 << IDLE, w, p, q);
    if (w == AT_DIGEST && !q)  // the digests are those of the commitments that the release shows
      for (int s = 0; s < 4; s++) prehash(G1 + 256 * cB[s], 256, 1024 * (s & 1), (s < 2 ? a->T : a->Tx) + 64 * (s & 1));
    if (w == AT_DIGEST && q) memcpy(uy, a->Uy, 8192), prehash(v.uy, 256, 0, (F*)q);
    if (w == AT_CHALLENGE && *(int*)q == 3) x0 = *(F*)p;
  });
  unsigned hit = (x0 == G1[MO + M_RX]) << SHIFTS_A | !memcmp(uy, v.uy, 8192) << IDLE;
  // The first stage lane, without carries and without its free cell.
  a->G1[4094] = F0;
  nibbles(plain, Masked{a->G1, 2});
  commit16(&plain, 1, u);
  for (int i = 0; i < 256; i++) u[i] -= G1[256 * cB[0] + i];
  hit |= in_last_column(u) << CARRIES_A;
  // The fold of the input's commitments under the shown c, versus the commitments of the digit columns.
  memcpy(a->G1 + RZ, a->G1 + RL, 320);
  memset(u, 0, sizeof u);
  for (int j = 0; j < K; j++) {
    F k[64];
    for (int i = 0; i < 64; i++) k[i] = fi(v.c_a[64 * j + i]);
    ntt64(k);
    for (int i = 0; i < 256; i++) u[i] += k[i & 63] * (j == jY ? v.uy : a->G1 + 256 * j)[i];
  }
  for (int t = 0; t < 6; t++) vaxpy(u, u, G1 + 256 * jZ[t], -fu(1 << 4 * t), 256);
  hit |= z0(u, 256) << COLUMN0_A;
  // The shortness test on the part of z_A that the input fixes.
  int32_t* z = guess_z[candidate];
  fold((Col*)col, K, v.c_a, z);
  for (int i = 0; i < NC; i++) z2[256 * (i / 128) + i % 128] = z[i];
  u64 ze[3 * DD];
  i64 y[NR + 8], far = 0;
  zbits(v.zeta_b, ze);
  shortness(z2, ze, y);
  for (int i = 0; i < NR - 1; i++) far = std::max(far, llabs(y[i] - v.y[i]));
  return hit | (far < 1 << 19) << TEST_MASK;
}

// Tests 5 to 10 are given the inner proof, and ask whether it predicts an item of the release.
static unsigned tests_on_inner(const View& v) {
  static O* o = al<O>(1);
  const O& b = *v.b;
  replay_b(v, *o, [&](At w, void* p, void* q) { switch_off(-1u << WIRES_U, w, p, q); });
  const int j = cB[16];
  F u[256];
  for (int i = 0; i < 256; i++) u[i] = o->G1[256 * j + i] - b.G1[256 * j + i];
  unsigned hit = !memcmp(o->sc, b.sc, 32 * 7) << WIRES_U | !memcmp(o->m1[0], b.m1[0], 192) << GATE_MASK |
                 (pev(o->G3 + 64 * j, 64, fu(16)) == pev(b.G3 + 64 * j, 64, fu(16))) << LAST_ROW |
                 in_last_column(u) << CARRIES_B | !memcmp(o->G1 + 256 * jZ[1], b.G1 + 256 * jZ[1], 8192) << DIGITS;
  replay_b(v, *o, [&](At w, void* p, void* q) {  // this test is also given the other masking values
    if (w != AT_MASKS) return;
    memcpy(p, v.mk, 32 * NR), memcpy(q, v.mki, 8 * NR);
    for (int k = 0; k < 146; k++) masking_value(k, (F*)p) = k >= 97 && k < 133 ? F0 : v.values[k];
  });
  return hit | !memcmp(o->m2[0], b.m2[0], 96) << ROW_MASK;
}

// Inner product of B's response with the direction of the offset c_g z that a candidate predicts. offset gets the
// norm of c_g z.
const i64 G2 = ((1LL << 48) - 1) / 255;  // |g|^2
static double offset;
static double correlation(const View& v, const int32_t* z) {
  double g[64] = {}, s = 0, n = 0;
  for (int u = 0; u < 64; u++)
    for (int t = 0; t < 6; t++) g[u] += v.c_b[64 * jZ[t] + u] * pow(16., t - 5);
  for (int i = 0; i < NR; i++)
    for (int a = 0; a < 64; a++) {
      double x = 0;
      for (int u = 0; u < 64; u++) x += u <= a ? g[u] * z[64 * i + a - u] : -g[u] * z[64 * i + a - u + 64];
      s += x * v.b->z[64 * i + a], n += x * x;
    }
  offset = sqrt(n) * 0x1p20 / G2;
  return s / sqrt(n);
}

// The rejection step alone, on an offset 256 times the true one and with M = e^2, so that its effect shows.
static void rejection(const View& v, const int32_t* z) {
  i64 cg[64] = {};
  for (int u = 0; u < 64; u++)
    for (int t = 0; t < 6; t++) cg[u] += (i64)v.c_b[64 * jZ[t] + u] * (1 << 4 * t);
  const int n = 4000;
  int kept = 0;
  double all = 0, mean = 0, o[3];
  for (int i = 0; i < n; i++) {
    sampG(RG, S0, y0c, NC);
    mk_ov.clear(), mk_padd = 0;
    bool k = keepx(RG, y0c, z, cg, G2 / 256, S0, 2, o);
    double x = (o[0] + o[1]) / sqrt(o[1]);  // y + v along v
    all += x / n, kept += k, mean += k * x;
  }
  double error = S0 / sqrt(2 * M_PI * kept);
  printf(
      "rejection at 256 times the offset: keeps %.3f (1/M = %.3f); "
      "mean along the offset %.0f before, %.0f +- %.0f after\n",
      kept / double(n), exp(-2), all, mean / kept, error);
  good &= fabs(mean / kept) < 5 * error && all > 5 * error && fabs(kept - n * exp(-2)) < 5 * sqrt(n * exp(-2));
}

int main(int argc, char** argv) try {
  if (argc != 2 || atoi(argv[1]) < 2) return fputs("usage: links RELEASES, at least 2\n", stderr), 2;
  int n = atoi(argv[1]);
  init();
  two_inputs();
  for (auto& z : guess_z) z = al<int32_t>(NC);
  static View v;
  int hits[N_MASKS] = {}, by_offset = 0, by_norm = 0;
  std::vector<std::pair<double, int>> norms;
  const int words = offsetof(Obj, z) / 32;
  std::vector<F> first[2];
  std::vector<bool> same[2];
  for (int i = 0; i < n; i++) {
    int s = i & 1;
    release(input[s], 0, v);
    const F* x = (const F*)v.b;
    if (i < 2) first[s].assign(x, x + words), same[s].assign(words, 1);
    for (int k = 0; k < words; k++)
      if (x[k] != first[s][k]) same[s][k] = 0;
    unsigned h = tests_on_inner(v) | tests_on_input(v, 0) | tests_on_input(v, 1);
    for (int m = 0; m < N_MASKS; m++) hits[m] += h >> m & 1;
    by_offset += (correlation(v, guess_z[1]) > correlation(v, guess_z[0])) == s;
    double q = 0;
    for (int k = 0; k < NC; k++) q += (double)v.b->z[k] * v.b->z[k];
    norms.push_back({q, s});
  }
  std::sort(norms.begin(), norms.end());
  for (int i = 0; i < n; i++) by_norm += (i >= n / 2) == norms[i].second;
  int constant[2] = {}, differ = 0;
  for (int k = 0; k < words; k++) {
    constant[0] += same[0][k], constant[1] += same[1][k];
    differ += same[0][k] != same[1][k] || (same[0][k] && first[0][k] != first[1][k]);
  }
  printf("%d releases of two inputs with one public part\n", n);
  printf("constant words: %d and %d, of which %d differ\n", constant[0], constant[1], differ);
  printf("right guesses from the response's offset: %d of %d; from its norm: %d of %d\n", by_offset, n, by_norm, n);
  printf("the offset has norm about %.0f, against a standard deviation above %.0f in each direction\n", offset,
         S0 / sqrt(2 * M_PI));
  good &= !differ && fabs(by_offset - n / 2.) < 2.5 * sqrt(n) && fabs(by_norm - n / 2.) < 2.5 * sqrt(n);
  rejection(v, guess_z[0]);
  printf("%-32s %-22s %s\n", "test against", "matches, all masks on", "matches in 10 releases, this mask off");
  for (int m = 0; m < N_MASKS; m++) {
    int right = 0, wrong = 0;
    for (int i = 0; i < 10; i++) {
      release(input[i & 1], 1 << m, v);
      if (m >= WIRES_U) right += tests_on_inner(v) >> m & 1;
      else right += tests_on_input(v, i & 1) >> m & 1, wrong += tests_on_input(v, ~i & 1) >> m & 1;
    }
    printf("%-32s %-22d %d", MASKS[m], hits[m], right);
    printf(m < WIRES_U ? " on the true input, %d on the other\n" : ", given the inner proof\n", wrong);
    good &= !hits[m] && right >= 8 && !wrong;  // a control can miss now and then
  }
  fflush(stdout);
  _exit(!good);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
