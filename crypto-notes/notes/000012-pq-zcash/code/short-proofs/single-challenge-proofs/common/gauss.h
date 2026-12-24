// Discrete Gaussians with weight exp(-x^2 / (2 var)) for an integer var, and coins of bias exp(-a/b).
// A floating-point estimate decides a coin when it is far from the threshold. Otherwise integer arithmetic
// decides it to 256 bits. Proposals stop at 16 standard deviations, where the tail is below 2^-180.
#pragma once
#include <gmpxx.h>
#include <cmath>
#include "keccak.h"

static double coin_margin = 0x1p-40;  // tests widen this, so that the integer path decides most coins

// True with probability min(1, exp(-a/b) * c/d).
static bool exp_coin_exact(const mpz_class& a, const mpz_class& b, u64 c, u64 d, u64 first, Stream& g) {
  const int P = 320;
  mpz_class one = mpz_class(1) << P, x = (abs(a) << (P - 12)) / b, term = one, sum = one;  // exp(|a|/b / 2^12)
  for (int i = 1; term != 0; i++) { term = (term * x >> P) / i; sum += term; }
  for (int i = 0; i < 12; i++) sum = sum * sum >> P;
  mpz_class p = a >= 0 ? mpz_class((one << P) / sum) : sum, u = first;
  for (int i = 0; i < 4; i++) u = (u << 64) + mpz_class(g.next());
  return u * d < p * c;
}

struct Gauss {
  u64 var; int step, shift;          // samples lie in par + step Z; bins hold 2^shift magnitudes
  std::vector<uint16_t> bin;         // 2^12 equally likely slots, each naming a bin
  std::vector<u32> count; u64 scale; // a candidate is kept with probability exp(-x^2/2var) * scale / (2^20 count)
  Gauss(u64 v, int st = 1) : var(v), step(st) {
    double sd = std::sqrt(double(v));
    shift = 0; while (double(step) * (2 << shift) <= sd / 3) shift++;
    int nb = int(16 * sd / (double(step) * (1 << shift))) + 1;
    std::vector<double> w(nb); double total = 0;
    for (int k = 0; k < nb; k++) { double x = double(step) * (i64(k) << shift); total += w[k] = std::exp(-x * x / 2 / v); }
    double unit = (4096 - nb) / total;
    for (int k = 0; k < nb; k++) { count.push_back(u32(unit * w[k]) + 1); bin.insert(bin.end(), count[k], k); }
    scale = u64(unit * (1 << 20) * (1 - 1e-9));
    bin.resize(4096, 0xffff);
  }
  i64 operator()(Stream& g, int par = 0) const {
    for (;;) {
      u64 r = g.next(); int k = bin[r & 4095];
      if (k == 0xffff) continue;
      i64 x = step * ((i64(k) << shift) + i64(r >> 13 & ((1ULL << shift) - 1))) + par;
      bool neg = r >> 12 & 1;
      if (neg && x == 0) continue;
      u64 first = g.next();
      double p = std::exp(-double(x) * double(x) / (2.0 * var)) * scale / (double(count[k]) * (1 << 20)), u = first * 0x1p-64;
      bool keep = u < p - coin_margin ||
        (u < p + coin_margin && exp_coin_exact(mpz_class(x) * x, mpz_class(var) * 2, scale, u64(count[k]) << 20, first, g));
      if (keep) return neg ? -x : x;
    }
  }
};
