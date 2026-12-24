// Discrete Gaussians of width 64 and more: a table for the high part, uniform low bits
// and a rejection step in double precision.
#pragma once
#include "base.h"
struct Gauss {
  int shift = 0, n = 0;
  double inv2s2;
  u64 cdt[64];
  explicit Gauss(double sigma) {
    while (sigma / (2 << shift) >= 2) shift++;
    long double base = sigma / (1 << shift), sum = 0, acc = 0;
    n = 10 * base + 1;
    for (int k = 0; k < n; k++) sum += expl(-(long double)k * k / (2 * base * base));
    for (int k = 0; k < n; k++) {
      acc += expl(-(long double)k * k / (2 * base * base));
      cdt[k] = k + 1 < n ? (u64)(acc / sum * 0x1p63L) : ~0ULL;
    }
    inv2s2 = 1 / (2 * sigma * sigma);
  }
  void fill(Oracle& g, int* out, int count) const {
    static u64 r[2 * 512];
    for (int have = 0; have < count;) {
      g.get(r, sizeof r);
      for (int i = 0; i < 512 && have < count; i++) {
        u64 a = r[2 * i] >> 1, b = r[2 * i + 1];
        int y = 0;
        while (a >= cdt[y]) y++;
        i64 low = b & ((1 << shift) - 1), x = ((i64)y << shift) + low;
        double p = exp(-(double)(low * (low + 2 * ((i64)y << shift))) * inv2s2);
        bool minus = r[2 * i] & 1;
        if ((double)(b >> 14) * 0x1p-50 < p && (x || !minus)) out[have++] = minus ? -x : x;
      }
    }
  }
};
