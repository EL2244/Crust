// A co-payer shapes its descriptors so that the step Part concentrates energy at one frequency
// (Appendix C, column pads). Build with -DREAL, and with -DNOCAP -DNOPAD for the fold without pads.
//
// Without pads we evaluate the test of the lattice merge proof on the step's own block of entries.
// With pads we release Part as the blinding step and count refusals.
#include "driver.h"
#include <unistd.h>

const int FREQUENCY = 21;
const double CAP[3] = {1.5, 3.35, 1.5};  // the caps on (t, f, l) for the step's block

// The word whose low 31 centered bytes follow a square wave, in the first or second half of a row.
static F square_wave(int half, int amplitude) {
  mpz_class x = 0;
  for (int j = 31; j >= 0; j--) {
    int sign = cos(M_PI * FREQUENCY * (j + 32 * half + .5) / 64) > 0 ? 1 : -1;
    x = 256 * x + (j == 31 ? 1 : sign * amplitude);  // the top byte keeps the word below 2^254
  }
  F a = F0;
  mpz_export(a.l, 0, -1, 8, 0, 0, x.get_mpz_t());
  return a;
}

static F fifth_root(const F& y) {
  mpz_class p = (mpz_class(1) << 254) + mpz_class("45560315531419706090280762371685220353"), e, m = p - 1;
  mpz_invert(e.get_mpz_t(), mpz_class(5).get_mpz_t(), m.get_mpz_t());
  u64 limbs[4] = {};
  mpz_export(limbs, 0, -1, 8, 0, 0, e.get_mpz_t());
  return fpow(y, limbs, 4);
}

// Position i enters S-box 1 + i mod 3 of a fresh sponge, and the column stores that S-box's output.
static F shaped_descriptor(int i, int amplitude) {
  int box = 1 + i % 3;
  return fifth_root(square_wave(box & 1, amplitude)) - RC[box];
}

// A joint payment of n positions, of which the wallet owns one spend and the fee slot.
static Plan joint_plan(Led& ledger, Acct& wallet, Acct& peer, int n, int shaped, int amplitude) {
  Held note = {&wallet, rnd(), rnd(), rnd(), 500};
  std::vector<Ou> outputs(n - 2, Ou{&peer, 1, 1});
  Plan p = plan(ledger, {{note, 0}}, outputs, {&wallet, &peer}, 100, 50, 0);
  for (int i = 0; i < n && shaped; i++)
    if (p.who[i]) p.u.a[i] = shaped_descriptor(i, amplitude), shaped--;
  return p;
}

// (t, f, l) of the step's block in the last proof: its header and messages in W0 (weight 12), its wires
// in W1 (weight 2) and its permutations in W5 to W7 (weight 2.8).
static void step_block(double out[3]) {
  static int8_t* cellsOf = al<int8_t>(5 * NC);
  memset(cellsOf, 0, 5 * NC);
  auto keep = [&](int to, int column, int row, int half) {
    memcpy(cellsOf + to * NC + 64 * row + 32 * half, col[jW + column] + 64 * row + 32 * half, 32);
  };
  for (int i = 0; i < 16; i++) keep(0, 0, (1024 + X_S + 32 + i) >> 1, (X_S + i) & 1);
  for (int i = 0; i < NOM; i++) keep(0, 0, (X_S + OM[i]) >> 1, (X_S + OM[i]) & 1);
  for (int row = 0; row < NR; row++) keep(1, 1, row, 1);
  for (int j = 0; j < 3; j++)
    for (int row = 16 * NPS; row < NR; row++) keep(2 + j, 5 + j, row, 0), keep(2 + j, 5 + j, row, 1);
  Col c[5];
  for (int j = 0; j < 5; j++) c[j] = cellsOf + j * NC;
  double weight[5] = {12, 2, 2.8, 2.8, 2.8}, x[4];
  spec2(c, 5, weight, x, 0);
  out[0] = x[0] / 64 / UN, out[1] = x[1] / 64 / UN / UN, out[2] = x[2] / UN;
}

struct Trial { double l; bool refused; };

static Trial unpadded(Led& ledger, Acct& wallet, Acct& peer, int n, int shaped, int amplitude) {
  Fr frame;
  Plan p = joint_plan(ledger, wallet, peer, n, shaped, amplitude);
  part(0, p, 0, okobj(0, wallet, p));
  double b[3];
  step_block(b);
  return {b[2], b[0] > CAP[0] || b[1] > CAP[1] || b[2] > CAP[2]};
}

static void without_pads(Led& ledger, Acct& wallet, Acct& peer) {
  printf("without pads: the step's block against the cap l <= %.1f\n", CAP[2]);
  for (int shaped : {0, 8, 12, 20}) {
    double sum = 0;
    int refused = 0, runs = 18;
    for (int r = 0; r < runs; r++) {
      Trial t = unpadded(ledger, wallet, peer, shaped > 14 || r % 2 ? 24 : 16, shaped, 127);
      sum += t.l, refused += t.refused;
    }
    printf("  %2d shaped words: mean l %.2f, refused %d of %d\n", shaped, sum / runs, refused, runs);
  }

  // The co-payer tunes the amplitude on accounts of its own, until half of the runs are refused.
  const int shaped = 20, accounts = 8, runs = 60;
  int low = 0, high = 127;
  while (high - low > 1) {
    int mid = (low + high) / 2, refused = 0;
    for (int r = 0; r < 24; r++) {
      Acct own = acct(100 + r);
      refused += unpadded(ledger, own, peer, 24, shaped, mid).refused;
    }
    (refused >= 12 ? high : low) = mid;
  }
  printf("at the edge of the cap (amplitude %d), refusals in %d runs by account:", high, runs);
  double rate[accounts], advantage = 0, most = 0;
  for (int a = 0; a < accounts; a++) {
    Acct target = acct(200 + a);
    int refused = 0;
    for (int r = 0; r < runs; r++) refused += unpadded(ledger, target, peer, 24, shaped, high).refused;
    rate[a] = refused / double(runs);
    printf(" %d", refused);
  }
  for (int a = 0; a < accounts; a++)
    for (int b = 0; b < a; b++) {
      advantage += fabs(rate[a] - rate[b]) / (accounts * (accounts - 1) / 2);
      most = std::max(most, fabs(rate[a] - rate[b]));
    }
  printf("\n  difference in the rate between two accounts: mean %.2f, largest %.2f\n", advantage, most);
}

static void with_pads(Led& ledger, Acct& wallet, Acct& peer) {
  printf("with pads: Part as the blinding step\n");
  RETRY = 0, FGN = 0;  // no second route through a step in mode P
  for (int shaped : {0, 8, 12, 20}) {
    int refused = 0, runs = 18, second = NP2;
    double worst = 0;
    for (int r = 0; r < runs; r++) {
      Fr frame;
      Plan p = joint_plan(ledger, wallet, peer, shaped > 14 || r % 2 ? 24 : 16, shaped, 127);
      O* ok = okobj(0, wallet, p);
      AJM = 0;
      try {
        part(0, p, 0, ok, 1);
      } catch (Err&) {
        refused++;
      }
      worst = std::max(worst, AJM);
    }
    printf("  %2d shaped words: refused %d of %d, second tries %d, joint test at most %.2f of bz^2\n",
           shaped, refused, runs, NP2 - second, worst);
  }
}

int main() try {
  init();
  Led ledger;
  Acct wallet = acct(1), peer = acct(2);
  if (PADON) with_pads(ledger, wallet, peer);
  else without_pads(ledger, wallet, peer);
  fflush(stdout);
  _exit(0);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
