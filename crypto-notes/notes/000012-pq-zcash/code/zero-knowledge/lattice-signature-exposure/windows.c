/* Lemma 4(b): the lattices of windows have no short vector.
 *
 * For one set S of s roots from each orbit, reduce a basis of Lambda_S with LLL
 * until its least Gram-Schmidt norm reaches Gamma. The search is in double
 * precision, and the result is checked in integers: the recurrence, the
 * determinant and the bound on each norm.
 *
 * Usage: windows s [part parts]
 */
#include <assert.h>
#include <gmp.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#define Q 8380417L
static const int WINDOW[] = {0, 4, 8, 10, 16};
static const double LOG_GAMMA[] = {0, 17.20, 16.03, 14.83, 16.01};
static int s, L, part = 0, parts = 1;
static long power[512], orbits, checked, failed;
static double b[16][16], mu[16][16], norm[16], least = 99; /* b holds integers */

static void gram_schmidt(void) {
    double v[16][16];
    for (int i = 0; i < L; i++) {
        for (int t = 0; t < 16; t++) v[i][t] = b[i][t], mu[i][t] = i == t;
        for (int j = 0; j <= i; j++) {
            double dot = 0;
            for (int t = 0; t < 16; t++) dot += v[i][t] * v[j][t];
            if (j == i) {
                norm[i] = dot;
                break;
            }
            mu[i][j] = dot / norm[j];
            for (int t = 0; t < 16; t++) v[i][t] -= mu[i][j] * v[j][t];
        }
    }
}

static inline void reduce(int i, int j) {
    double r = rint(mu[i][j]);
    for (int t = 0; t < 16; t++) b[i][t] -= r * b[j][t], mu[i][t] -= r * mu[j][t];
}

static void lll(double delta) {
    for (int i = 1; i < L;) {
        double m = mu[i][i - 1] - rint(mu[i][i - 1]), n = norm[i] + m * m * norm[i - 1], x;
        if (n >= delta * norm[i - 1]) {
            for (int j = i - 1; j >= 0; j--)
                if (fabs(mu[i][j]) > 8) reduce(i, j);
            i++;
            continue;
        }
        reduce(i, i - 1);
        for (int t = 0; t < 16; t++) {
            x = b[i][t], b[i][t] = b[i - 1][t], b[i - 1][t] = x;
            x = mu[i][t], mu[i][t] = mu[i - 1][t], mu[i - 1][t] = x;
        }
        double m2 = m * norm[i - 1] / n;
        mu[i - 1][i - 1] = mu[i][i] = 1, mu[i - 1][i] = 0, mu[i][i - 1] = m2;
        norm[i] *= norm[i - 1] / n, norm[i - 1] = n;
        for (int j = i + 1; j < L; j++) x = mu[j][i], mu[j][i] = mu[j][i - 1] - m * x, mu[j][i - 1] = x + m2 * mu[j][i];
        if (i > 1) i--;
    }
    for (int i = 1; i < L; i++)
        for (int j = i - 1; j >= 0; j--) reduce(i, j);
    gram_schmidt();
}

/* Fraction-free elimination on the Gram matrix leaves the leading minors d_i on
 * its diagonal, and the i-th squared Gram-Schmidt norm is d_i / d_(i-1). Returns
 * whether all of them reach Gamma^2. L vectors of the lattice whose Gram
 * determinant is the lattice's, q^(2(L-s)), are a basis. */
static int exact_norms_pass(void) {
    static mpz_t g[16][16], previous, x;
    static int ready;
    if (!ready++) {
        for (int i = 0; i < 256; i++) mpz_init(g[i / 16][i % 16]);
        mpz_inits(previous, x, NULL);
    }
    for (int i = 0; i < L; i++)
        for (int j = 0; j <= i; j++) {
            long dot = 0;
            for (int t = 0; t < L; t++) {
                assert(b[i][t] == rint(b[i][t]) && fabs(b[i][t]) < 1 << 28);
                dot += (long)b[i][t] * (long)b[j][t];
            }
            mpz_set_si(g[i][j], dot);
        }
    unsigned long gamma2 = exp2(2 * LOG_GAMMA[s]) + 2; /* above Gamma^2 */
    mpz_set_ui(previous, 1);
    for (int k = 0; k < L; k++) {
        mpz_mul_ui(x, previous, gamma2);
        if (mpz_cmp(g[k][k], x) < 0) return 0;
        for (int i = k + 1; i < L; i++)
            for (int j = k + 1; j <= i; j++) {
                mpz_mul(x, g[i][j], g[k][k]);
                mpz_submul(x, g[i][k], g[j][k]);
                mpz_divexact(g[i][j], x, previous);
            }
        mpz_set(previous, g[k][k]);
    }
    mpz_ui_pow_ui(x, Q, 2 * (L - s));
    assert(mpz_cmp(previous, x) == 0);
    return 1;
}

static void check(const int *S) {
    long f[5] = {1}; /* the product of Y - zeta, constant term first */
    for (int i = 0; i < s; i++)
        for (int j = i + 1; j >= 0; j--) f[j] = ((j ? f[j - 1] : 0) - power[S[i]] * f[j]) % Q;
    for (int i = 0; i < L; i++) {
        long x[16] = {0};
        x[L - 1 - i] = i < L - s ? Q : 1;
        for (int t = s; i >= L - s && t < L; t++)
            for (int j = 0; j < s; j++) x[t] = (x[t] - f[j] * x[t - s + j]) % Q;
        for (int t = 0; t < 16; t++) b[i][t] = x[t];
    }
    double low = 0;
    for (int attempt = 0; attempt < 1000 && low < LOG_GAMMA[s] + 1e-6; attempt++) {
        for (int step = 0; attempt && step < 4 * L; step++) { /* start from another basis */
            int i = rand() % L, j = (i + 1 + rand() % (L - 1)) % L, sign = rand() % 2 * 2 - 1;
            for (int t = 0; t < L; t++) b[i][t] += sign * b[j][t];
        }
        gram_schmidt(), lll(0.5), lll(0.99);
        low = norm[0];
        for (int i = 1; i < L; i++) low = fmin(low, norm[i]);
        low = log2(low) / 2;
    }
    failed += !exact_norms_pass();
    for (int i = 0; i < L; i++)
        for (int t = 0; t + s < L; t++) {
            long sum = 0;
            for (int j = 0; j <= s; j++) sum += f[j] * (long)b[i][t + j];
            assert(sum % Q == 0);
        }
    checked++, least = fmin(least, low);
}

/* Roots are odd exponents mod 512. A set is its orbit's representative if it
 * comes first among the multiples of it that contain 1. */
static int inverse[512];
static void sets(int *S, int size) {
    if (size < s) {
        for (S[size] = S[size - 1] + 2; S[size] < 512; S[size] += 2) sets(S, size + 1);
        return;
    }
    for (int i = 1; i < s; i++) {
        int T[4], j, t;
        for (j = 0; j < s; j++) {
            int x = S[j] * inverse[S[i]] % 512;
            for (t = j; t && T[t - 1] > x; t--) T[t] = T[t - 1];
            T[t] = x;
        }
        for (j = 0; j < s && T[j] == S[j];) j++;
        if (j < s && T[j] < S[j]) return;
    }
    if (orbits++ % parts == part) check(S);
}

int main(int argc, char **argv) {
    s = atoi(argv[1]), L = WINDOW[s];
    if (argc > 3) part = atoi(argv[2]), parts = atoi(argv[3]);
    power[0] = 1;
    for (int i = 1; i < 512; i++) power[i] = power[i - 1] * 1753 % Q;
    assert(power[256] == Q - 1);
    for (int i = 1; i < 512; i += 2)
        for (int j = 1; j < 512; j += 2)
            if (i * j % 512 == 1) inverse[i] = j;
    int S[5] = {1};
    sets(S, 1);
    printf("s = %d, window %d: %ld of %ld orbits, least norm 2^%.4f, %ld below 2^%.2f\n", s, L, checked, orbits, least,
           failed, LOG_GAMMA[s]);
    return failed != 0;
}
