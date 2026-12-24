// How often a standard ML-DSA-87 signature fails the strict count of hints (Appendix D, Poseidon variant, Section 2).
//
// Write y = Az - 2^13 c t1 = 2 gamma2 w1 + e in each of the 2,048 coefficients. FIPS 204 spends a hint where e is
// outside (-gamma2, gamma2], except at the corner (w1, e) = (0, -gamma2). The strict count takes the corner as a hint
// too, so a signature fails it when hints and corners together pass omega = 75.
//
// Part 1 computes the rates. In an accepted attempt e = r0 + u, where u = c t0, and we take w1 and r0 uniform on
// their ranges and independent. Given the key and c, the count of hints is then a sum of independent bits.
// Part 2 signs with the standard's loop and counts.
//
// hint_rate KEYS CHALLENGES_PER_KEY SIGNATURES_PER_KEY
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <initializer_list>
#include <vector>
typedef unsigned long long u64;
typedef long long i64;
#include "../node/stock_signer.h"
using namespace ml;

static void seed(u8 *out, const char *label, u64 a, u64 b) {
  u8 in[32] = {};
  strncpy((char *)in, label, 16);
  memcpy(in + 16, &a, 8);
  memcpy(in + 24, &b, 8);
  xof(256, in, 32, out, 64);
}

struct Rates {
  double accepted = 0, hints = 0, corner = 0, full = 0, fails = 0;
};

// Adds the masses of one challenge: at most omega hints, and within that a corner, omega hints, a failed strict count.
static void add_challenge(Rates &r, const Key &k, const int8_t *c) {
  const double values = 2 * (G2 - BETA) - 1;  // of r0
  double none[OMG + 1] = {1}, one[OMG + 1] = {}, more[OMG + 1] = {};  // by hints, with 0, 1 and over 1 corners
  for (int i = 0; i < KK; i++) {
    i32 u[256];
    cmul(u, c, k.t0[i]);
    for (int j = 0; j < 256; j++) {
      int outside = u[j] > 0 ? std::max(0, u[j] - BETA - 1) : std::max(0, -u[j] - BETA);
      double corner = u[j] < -BETA ? 1 / (16 * values) : 0;
      double hint = outside / values - corner, rest = 1 - hint - corner;
      for (int n = OMG; n >= 0; n--) {
        more[n] = more[n] * (rest + corner) + one[n] * corner + (n ? more[n - 1] * hint : 0);
        one[n] = one[n] * rest + none[n] * corner + (n ? one[n - 1] * hint : 0);
        none[n] = none[n] * rest + (n ? none[n - 1] * hint : 0);
      }
    }
  }
  for (int n = 0; n <= OMG; n++) {
    double all = none[n] + one[n] + more[n];
    r.accepted += all, r.hints += n * all, r.corner += one[n] + more[n];
  }
  r.full += none[OMG] + one[OMG] + more[OMG];
  r.fails += one[OMG] + more[OMG] + more[OMG - 1];  // three corners have probability below 1e-12
}

struct Counts {
  long hints = 0, corner = 0, full = 0, fails = 0, invalid = 0;
};

static void add_signature(Counts &n, const Key &k, u64 key, u64 index) {
  u8 x[64], bytes[sk::SGB];
  seed(x, "message, rnd", key, index);
  sk::ssign(bytes, k, x, x + 32);
  Sig s;
  i32 w1[KK][256];
  i64 y[KK][256];
  bool ok = sk::sdec(s, bytes);
  sk::sib(s.c, s.ct);
  ok = ok && vfy(k.t1, s, w1, y);
  u8 pk[sk::PKB], block[136], mu[64], ct[64];
  sk::pkenc(pk, k), sk::blk0(block, pk, x), xof(256, block, 114, mu, 64), sk::chal(ct, mu, w1);
  n.invalid += !ok || memcmp(ct, s.ct, 64);
  int hints = 0, corners = 0;
  for (int i = 0; i < KK; i++)
    for (int j = 0; j < 256; j++) hints += s.h[i][j], corners += mq(y[i][j]) == Q - G2 && w1[i][j] == 0;
  n.hints += hints, n.corner += corners > 0, n.full += hints == OMG, n.fails += hints + corners > OMG;
}

int main(int ac, char **av) {
  if (ac != 4 || atoi(av[1]) < 1 || atoi(av[2]) < 1 || atoi(av[3]) < 1)
    return fputs("usage: hint_rate KEYS CHALLENGES_PER_KEY SIGNATURES_PER_KEY\n", stderr), 2;
  int keys = atoi(av[1]), challenges = atoi(av[2]), signatures = atoi(av[3]);
  init();
  std::vector<Rates> rates(keys);
  std::vector<Counts> counts(keys);
#pragma omp parallel for schedule(dynamic)
  for (int a = 0; a < keys; a++) {
    u8 x[64];
    Key k;
    seed(x, "key", a, 0);
    keygen(k, x);
    for (int b = 0; b < challenges; b++) {
      int8_t c[256];
      seed(x, "challenge", a, b);
      sk::sib(c, x);
      add_challenge(rates[a], k, c);
    }
    for (int b = 0; b < signatures; b++) add_signature(counts[a], k, a, b);
  }
  double hints = 0, corner = 0, full = 0, fails = 0;
  std::vector<double> by_key;
  for (auto &r : rates) {
    hints += r.hints / r.accepted / keys, corner += r.corner / r.accepted / keys;
    full += r.full / r.accepted / keys, fails += r.fails / r.accepted / keys;
    by_key.push_back(r.fails / r.accepted);
  }
  std::sort(by_key.begin(), by_key.end());
  printf("computed, over %d keys and %d challenges each\n", keys, challenges);
  printf("  hints in a signature, mean      %.2f\n", hints);
  printf("  a coefficient at the corner     %.3g\n", corner);
  printf("  all 75 hints used               %.3g\n", full);
  printf("  the strict count fails          %.3g (product of the two: %.3g)\n", fails, corner * full);
  printf("  the same by key: least %.2g, median %.2g, most %.2g\n", by_key[0], by_key[keys / 2], by_key.back());
  Counts t;
  for (auto &n : counts)
    t.hints += n.hints, t.corner += n.corner, t.full += n.full, t.fails += n.fails, t.invalid += n.invalid;
  double all = (double)keys * signatures;
  printf("counted, in %.0f signatures under the same keys (%ld invalid)\n", all, t.invalid);
  printf("  hints in a signature, mean      %.2f\n", t.hints / all);
  printf("  a coefficient at the corner     %ld, expected %.1f\n", t.corner, corner * all);
  printf("  all 75 hints used               %ld, expected %.1f\n", t.full, full * all);
  printf("  the strict count fails          %ld, expected %.2f\n", t.fails, fails * all);
}
