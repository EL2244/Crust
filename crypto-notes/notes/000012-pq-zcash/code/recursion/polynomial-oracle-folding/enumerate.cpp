// Checks the hypothesis of Lemma 2(b): the ideal has no nonzero element of norm at most 27.
// All decisions are made in exact integer arithmetic.
//
//   g++ -O3 enumerate.cpp -o enumerate -lgmpxx -lgmp && ./enumerate < ideal_basis.txt
//
// "./enumerate K Q" searches the lattice of the first K basis vectors up to squared norm Q instead.
// constants.py checks that ideal_basis.txt is a basis of the ideal.
//
// Let G be the Gram matrix of the basis, so that the lattice vector with integer coordinates x has
// squared norm x^T G x. The program
//   1. guesses an upper triangular integer matrix R with R^T R slightly below S G, where S = 2^40;
//   2. proves that S G - R^T R is positive definite, by the signs of its leading minors;
//   3. lists every integer x with |R x|^2 <= S Q, coordinate by coordinate from the last.
// By step 2, every x with x^T G x <= Q is on the list. Floating point is used only for the guess.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <gmpxx.h>

typedef long long i64;
const int D = 64, SCALE_BITS = 20;
const i64 LIMIT_R = 1LL << 30, LIMIT_X = 1LL << 20;  // then every partial sum is below 2^56

int rank;
i64 basis[D][D], gram[D][D], R[D][D];
i64 x[D];               // coordinates of the current vector
i64 partial[D][D + 1];  // partial[i][t] = sum of R[i][j] x[j] over j >= t
int stale[D];           // partial[i][t] must be recomputed for t <= stale[i]
i64 limit;              // Q
__int128 bound;         // S Q
unsigned long long nodes, candidates, found;

void fail(const char *why) {
    printf("failed: %s\n", why);
    exit(1);
}

// Step 1: a Cholesky factor of G, shrunk by a small fraction, scaled and rounded.
void guess_factor() {
    static long double c[D][D];
    for (int i = 0; i < rank; i++)
        for (int j = i; j < rank; j++) {
            long double s = gram[i][j];
            for (int t = 0; t < i; t++) s -= c[t][i] * c[t][j];
            c[i][j] = i == j ? sqrtl(s) : s / c[i][i];
            R[i][j] = llroundl(ldexpl(c[i][j] * (1 - 1e-4L), SCALE_BITS));
            if (std::llabs(R[i][j]) >= LIMIT_R || R[i][i] <= 0) fail("the factor is out of range");
        }
}

// Step 2: Sylvester's criterion. After step k of Bareiss's elimination, the pivot is a leading minor.
void certify_factor() {
    static mpz_class m[D][D];
    for (int i = 0; i < rank; i++)
        for (int j = 0; j < rank; j++) {
            m[i][j] = mpz_class((long)gram[i][j]) << (2 * SCALE_BITS);
            for (int t = 0; t <= std::min(i, j); t++) m[i][j] -= mpz_class((long)R[t][i]) * (long)R[t][j];
        }
    mpz_class last = 1;
    for (int k = 0; k < rank; k++) {
        if (m[k][k] <= 0) fail("S G - R^T R is not positive definite");
        for (int i = k + 1; i < rank; i++)
            for (int j = k + 1; j < rank; j++) m[i][j] = (m[k][k] * m[i][j] - m[i][k] * m[k][j]) / last;
        last = m[k][k];
    }
}

void search(int i, __int128 length, bool zero);

// Tries x[i] = value. Returns false if the sum of squares of rows i and up exceeds the bound.
bool visit(int i, i64 value, __int128 length, bool zero) {
    i64 entry = R[i][i] * value + partial[i][i + 1];  // row i of R x
    __int128 next = length + (__int128)entry * entry;
    if (next > bound) return false;
    if (std::llabs(value) >= LIMIT_X) fail("a coordinate is out of range");
    nodes++;
    x[i] = value;
    zero = zero && value == 0;
    if (i > 0) {
        stale[i - 1] = std::max(stale[i - 1], i);
        search(i - 1, next, zero);
    } else if (!zero) {
        candidates++;
        __int128 norm = 0;
        for (int a = 0; a < rank; a++)
            for (int b = 0; b < rank; b++) norm += (__int128)gram[a][b] * x[a] * x[b];
        found += norm <= limit;
    }
    return true;
}

// Step 3. Row i of R x grows in absolute value on each side of its root, so each loop may stop
// at its first failure. "zero" says that all later coordinates vanish; then, up to sign, x[i] >= 0.
void search(int i, __int128 length, bool zero) {
    for (int t = stale[i]; t > i; t--) partial[i][t] = partial[i][t + 1] + R[i][t] * x[t];
    if (i > 0) stale[i - 1] = std::max(stale[i - 1], stale[i]);
    stale[i] = i;
    i64 sum = partial[i][i + 1];
    i64 above = -sum / R[i][i];  // with the next line, the least value at which row i is nonnegative
    if (R[i][i] * above + sum < 0) above++;
    for (i64 value = above; visit(i, value, length, zero);) value++;
    if (!zero)
        for (i64 value = above - 1; visit(i, value, length, zero);) value--;
}

int main(int argc, char **argv) {
    rank = argc > 2 ? atoi(argv[1]) : D;
    limit = argc > 2 ? atoi(argv[2]) : 27 * 27;
    if (rank < 1 || rank > D || limit < 0) fail("bad arguments");
    for (auto &row : basis)
        for (i64 &entry : row)
            if (scanf("%lld", &entry) != 1 || std::llabs(entry) > 1000) fail("bad basis");
    for (int i = 0; i < rank; i++)
        for (int j = 0; j < rank; j++)
            for (int t = 0; t < D; t++) gram[i][j] += basis[i][t] * basis[j][t];
    guess_factor();
    certify_factor();
    bound = (__int128)limit << (2 * SCALE_BITS);
    for (int i = 0; i < rank; i++) stale[i] = i;
    search(rank - 1, 0, true);
    printf("rank %d, squared norm at most %lld: %llu nonzero vectors up to sign, %llu candidates, "
           "%llu nodes (2^%.1f)\n", rank, limit, found, candidates, nodes, std::log2((double)nodes));
}
