// Compares commit and commitT with the commitment computed in integers, on random columns and on columns aligned with the key.
#include "kernels.h"

static void exact(const i8 *x, u64 *out) {
  for (int r = 0; r < KA; r++) {
    __int128 w[2 * D] = {};
    for (int j = 0; j < NJ; j++) {
      i64 t[2 * D] = {}, y[D];  // 162 products of 36 and 8 bits fit in 64 bits
      for (int b = 0; b < D; b++) y[b] = x[b * NS + j];
      for (int a = 0; a < D; a++)
        for (int b = 0; b < D; b++) t[a + b] += (i64)A0[((size_t)r * NJ + j) * D + a] * y[b];
      for (int a = 0; a < 2 * D; a++) w[a] += t[a];
    }
    for (int a = 2 * D - 1; a >= D; a--) w[a - 81] -= w[a], w[a - D] -= w[a];
    for (int a = 0; a < D; a++) out[r * D + a] = md((i64)(w[a] % (i64)Q));
  }
}

// the weight of entry (b, j) of a column in the constant coefficient of the first row: X^243 = 1 and X^162 = -X^81 - 1
static double weight(int b, int j) {
  auto k = [&](int a) { return a >= 0 && a < D ? cen(A0[(size_t)j * D + a]) : 0.; };
  return (b ? k(243 - b) : k(0)) - k(D - b);
}

int main() {
  setup();
  __float128 pi = 3.14159265358979323846264338327950288Q, mu = 0;
  for (int i = 0; i < 243; i++) {  // exp(2 pi i / 243) by its series
    __float128 t = 2 * pi * i / 243, re = 0, im = 0, a = 1, b = 0;
    for (int n = 1; n < 80; n++) {
      re += a, im += b;
      __float128 c = -b * t / n;
      b = a * t / n, a = c;
    }
    re -= tw[i].real(), im -= tw[i].imag();
    if (re * re + im * im > mu) mu = re * re + im * im;
  }
  double m = sqrt((double)mu) * 0x1p53;
  printf("LIMB=%d: twiddles within %s21 u\n", LIMB, m <= 21 ? "" : "NOT ");
  i8 *x = al<i8>(CS);
  vector<u64> want(KA * D), got(KA * D);
  struct { int lo, hi; } range[] = {{-1, 2}, {-8, 8}, {-128, 127}};
  for (auto [lo, hi] : range)
    for (int aligned = 0; aligned < 2; aligned++) {
      for (int b = 0; b < D; b++)
        for (int j = 0; j < NJ; j++) x[b * NS + j] = aligned ? (weight(b, j) > 0 ? hi : lo) : lo + (int)((rnd() >> 9) % (hi - lo + 1));
      exact(x, want.data());
      printf("entries %4d to %3d, %-7s", lo, hi, aligned ? "aligned" : "random");
      for (int t = 0; t < 2; t++) {
        maxerr = maxerr2 = 0;
        if (t) commitT<1>(&x, got.data(), NJ); else commit(&x, 1, got.data());
        printf("  %s %-5s (distance to an integer %.0e)", t ? "commitT" : "commit", got == want ? "exact" : "WRONG", t ? maxerr2 : maxerr);
      }
      puts("");
    }
}
