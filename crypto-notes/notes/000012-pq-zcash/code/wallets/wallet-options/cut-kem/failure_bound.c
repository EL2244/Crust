// The bound of Lemma 1.1 on the mean failure rate of the cut KEM: a Chernoff bound for each
// set of four noise coefficients with signs, summed over all such sets.
// Arguments: k P Pv [k2 P2], where k2 of the k polynomials of u are rounded to P2 levels in place of P.
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#define Q 3329.0
#define TILTS 16 // values of tau tried for each set

static double re[256][128], im[256][128]; // omega^i, for one root omega of each conjugate pair

// Variance proxy of e1 + eps_u: the error, the offset j, what decompression drops, what rounding drops.
static double proxy_u(double P) { return 1 + 1. / 12 + 1. / 12 + (Q * Q - 1) / (12 * P * P); }

// Bits lost because n dithers below m are reduced from 32-bit words.
static double uneven(double n, double m) { return n * log2(ceil(0x1p32 / m) / (0x1p32 / m)); }

int main(int argc, char **argv) {
  if (argc != 4 && argc != 6) return fputs("usage: failure_bound k P Pv [k2 P2]\n", stderr), 2;
  int k = atoi(argv[1]), k2 = argc > 5 ? atoi(argv[4]) : 0;
  double P = atof(argv[2]), Pv = atof(argv[3]), P2 = k2 ? atof(argv[5]) : P;
  double Vu = proxy_u(P), Vu2 = proxy_u(P2), Vmax = fmax(Vu, Vu2);
  double theta = Q - 4, var = 256 * (k + (k - k2) * Vu + k2 * Vu2);

  for (int i = 0; i < 256; i++)
    for (int w = 0; w < 128; w++) {
      re[i][w] = cos(M_PI * (2 * w + 1) * i / 256);
      im[i][w] = sin(M_PI * (2 * w + 1) * i / 256);
    }

  // The factors that do not depend on the set: the threshold, e2 with the offset j, and the rounding of v.
  double linear[TILTS], tau2[TILTS];
  for (int t = 0; t < TILTS; t++) {
    double tau = theta / (4 * var) * pow(.93, t), x = tau * Q / (2 * Pv);
    linear[t] = -tau * theta + 2 * tau * tau * (1 + 1. / 12) + 4 * log(sinh(x) / x);
    tau2[t] = tau * tau;
  }

  double total = 0, shift = 200; // the shift keeps the terms within range
#pragma omp parallel for schedule(dynamic) reduction(+ : total)
  for (int i = 1; i < 254; i++)
    for (int j = i + 1; j < 255; j++)
      for (int l = j + 1; l < 256; l++)
        for (int s = 0; s < 8; s++) {
          double si = s & 1 ? -1 : 1, sj = s & 2 ? -1 : 1, sl = s & 4 ? -1 : 1;
          double L[128], Lmax = 0, best = 0; // L = |kappa(omega)|^2
          for (int w = 0; w < 128; w++) {
            double x = 1 + si * re[i][w] + sj * re[j][w] + sl * re[l][w];
            double y = si * im[i][w] + sj * im[j][w] + sl * im[l][w];
            L[w] = x * x + y * y;
            Lmax = fmax(Lmax, L[w]);
          }
          for (int t = 0; t < TILTS; t++) {
            if (tau2[t] * Vmax * Lmax >= .999) continue;
            double a[8], b[8], c[8], A = 1, B = 1, C = 1;
            for (int z = 0; z < 8; z++) a[z] = b[z] = c[z] = 1;
            for (int w = 0; w < 128; w += 8)
              for (int z = 0; z < 8; z++) {
                a[z] *= 1 - tau2[t] * Vu * L[w + z];
                b[z] *= 1 - tau2[t] * Vu2 * L[w + z];
                c[z] *= 1 - tau2[t] * L[w + z];
              }
            for (int z = 0; z < 8; z++) A *= a[z], B *= b[z], C *= c[z];
            best = fmin(best, linear[t] - (k - k2) * log(A) - k2 * log(B) - k * log(C));
          }
          total += exp(best + shift);
        }

  double bits = (log(total) - shift) / log(2) + 7; // 128 rotations of each set
  double lost = uneven(256 * (k - k2), P * Q) + uneven(256 * k2, P2 * Q) + uneven(256, Q);
  printf("k %d P %.0f (%d at %.0f) Pv %.0f bytes %.0f: log2 delta <= %.2f, of which uneven dithers %.2f\n", k, P,
         k2, P2, Pv, 32 * ((k - k2) * log2(P) + k2 * log2(P2) + log2(Pv)), bits + lost, lost);
}
