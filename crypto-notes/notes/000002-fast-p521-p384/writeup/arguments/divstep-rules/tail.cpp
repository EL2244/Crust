// How often do N steps of the rule of period three leave |f| != 1, from (f, g) = (n, random) on P-384?
// usage: tail N SAMPLES SEED
#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
int main(int, char **v) {
  int N = atoi(v[1]); long n = atol(v[2]), late = 0;
  mpz_class M("ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973", 16), f, g;
  gmp_randclass R(gmp_randinit_default); R.seed(atol(v[3]));
  for (long i = 0; i < n; i++) {
    f = M; g = R.get_z_range(M); int c = 0;
    for (int j = 0; j < N; j++) {
      int a = j % 3 > 0;
      if (mpz_odd_p(g.get_mpz_t())) {
        bool swap = c >= 0;
        if (swap) { mpz_swap(f.get_mpz_t(), g.get_mpz_t()); if (j % 3 < 2) g = f - g; else g += f; c = -c; }
        else { if (j % 3 < 2) g -= f; else g += f; c += a; }
      } else c += a;
      g >>= 1;
    }
    late += abs(f) != 1;
  }
  printf("%ld of %ld\n", late, n);
}
