// Times the passes of the open step (Section D) at rank 4, and the digests of Sections E and F.
// Commitments, folds and evaluations borrow the kernels of the lattice-node design, which has the same
// ring, key shape and challenges. Each time is the median of 21 runs on one core, in milliseconds.
//
//   M=../../systems/lattice-node-design/node
//   g++ -O3 -march=native -w -DFASTMUL -I../../shared/wide-field -I$M kernels.cpp $M/kernels.cpp \
//       -o kernels -lcrypto -lgmpxx -lgmp
#include "kernels.h"
#include "vectors.h"
#include <algorithm>
#include <functional>
#include <random>

const int D = 134, OUTPUTS = 1198, DIGITS = 22, RANGE_ROWS = 512;  // 1198 * 22 cells fit in 512 rows
static std::mt19937_64 rng(1);

static double median(const std::function<void()> &work) {
    std::vector<double> times;
    for (int i = 0; i < 21; i++) {
        double start = now();
        work();
        times.push_back(1e3 * (now() - start));
    }
    std::sort(times.begin(), times.end());
    return times[10];
}

// The test of Lemma 4(b) on 2^18 cells z[t3][t2][t1]. bits[level][t][j] is a coefficient of a test polynomial.
static int8_t bits[3][64][D];

static void shortness_test(const int16_t *z, i64 *y) {
    alignas(64) static int16_t first[64][144];  // first[t1][j], padded with zeros
    for (int t = 0; t < 64; t++)
        for (int j = 0; j < D; j++) first[t][j] = bits[0][t][j];
    std::fill(y, y + OUTPUTS, 0);
    for (int t3 = 0; t3 < 64; t3++) {
        // Stride 2 never mixes even and odd exponents, so v is kept as two halves.
        alignas(64) i64 v[400] = {};
        alignas(64) int32_t low[2][224] = {}, high[2][224] = {};
        for (int t2 = 0; t2 < 64; t2++) {
            alignas(64) int32_t u[144] = {}, part[2][2][80] = {};
            const int16_t *cells = z + 64 * (64 * t3 + t2);
            for (int t1 = 0; t1 < 64; t1++)
                for (int j = 0; j < 144; j++) u[j] += cells[t1] * first[t1][j];
            for (int j = 0; j < D; j++) {  // |u| < 2^21 is cut in two, so that 32-bit sums suffice
                part[0][j & 1][j >> 1] = u[j] & 1023;
                part[1][j & 1][j >> 1] = u[j] >> 10;
            }
            for (int j = 0; j < D; j++)
                if (bits[1][t2][j])
                    for (int parity = 0; parity < 2; parity++)
                        for (int i = 0; i < 80; i++) {
                            low[parity][j + i] += part[0][parity][i];
                            high[parity][j + i] += part[1][parity][i];
                        }
        }
        for (int l = 0; l < 400; l++) v[l] = low[l & 1][l >> 1] + 1024LL * high[l & 1][l >> 1];
        for (int j = 0; j < D; j++)
            if (bits[2][t3][j])
                for (int l = 0; l < 400; l++) y[6 * j + l] += v[l];
    }
}

// Compares y(theta) with the sum of psi(theta) z, at a random point of the field.
static bool test_is_right(const int16_t *z, const i64 *y) {
    F theta = hashF("theta", 0), zeta[3][64], left = F0, right = F0;
    int stride[3] = {1, 2, 6};
    for (int level = 0; level < 3; level++)
        for (int t = 0; t < 64; t++) {
            F step = fpow(theta, stride[level]), sum = F0;
            for (int j = D - 1; j >= 0; j--) sum = sum * step + fu(bits[level][t][j]);
            zeta[level][t] = sum;
        }
    for (int l = OUTPUTS - 1; l >= 0; l--) left = left * theta + fi(y[l]);
    for (int i = 0; i < 2 * NC; i++) right += zeta[0][i & 63] * zeta[1][i >> 6 & 63] * zeta[2][i >> 12] * fi(z[i]);
    return left == right;
}

// The range defect's share of the sumcheck. With w = x^2 - x we have Rng(x) = w^2 - 2w. Each round sums
// the coefficients of Rng along the lines through pairs of rows, weighted by cell and by row.
static F range_rounds(const int8_t *digits) {
    static std::vector<F> x(RANGE_ROWS * 64);
    F small[4] = {fi(-1), F0, F1, fu(2)}, weight[64], sink = F0;
    for (int i = 0; i < RANGE_ROWS * 64; i++) x[i] = small[digits[i] + 1];
    for (int u = 0; u < 64; u++) weight[u] = hashF("omega", u);
    for (int rows = RANGE_ROWS / 2; rows >= 1; rows /= 2) {
        F r = hashF("r", rows), round[5] = {};
        for (int i = 0; i < rows; i++) {
            Acc c[5];
            for (int u = 0; u < 64; u++) {
                F a = x[128 * i + u], b = x[128 * i + 64 + u] - a;
                F ab = a * b, w0 = sqr(a) - a, w1 = ab + ab - b, w2 = sqr(b);
                F v0 = w0 * weight[u], v1 = w1 * weight[u], v2 = w2 * weight[u], shifted = w0 - F1 - F1;
                c[0].mac(v0, shifted);
                c[1].mac(v1, shifted + w0);
                c[2].mac(v2, shifted + w0);
                c[2].mac(v1, w1);
                c[3].mac(v1, w2 + w2);
                c[4].mac(v2, w2);
                x[64 * i + u] = a + r * b;
            }
            for (int e = 0; e < 5; e++) round[e] += c[e].red() * weight[i & 63];
        }
        for (F c : round) sink += c;
    }
    return sink;
}

// One pass over a matrix B of "Rows" rows and "width" columns of 256-bit entries, against base-4 digits.
// The entries and digits are filler, so only the time is meaningful.
template <int Rows> static double digest(int width) {
    uint32_t *B = al<uint32_t>((size_t)Rows * width * 8);
    std::vector<uint8_t> digit(width);
    for (size_t i = 0; i < (size_t)Rows * width * 8; i++) B[i] = rng();
    for (auto &d : digit) d = rng() & 3;
    static volatile u64 sink;
    return median([&] {
        __m512i sum[Rows] = {};
        for (int j = 0; j < width; j++) {
            __m512i d = _mm512_set1_epi64(digit[j]);
            const uint32_t *column = B + (size_t)j * Rows * 8;
            for (int r = 0; r < Rows; r++) {
                __m512i limbs = _mm512_cvtepu32_epi64(_mm256_load_si256((const __m256i *)(column + 8 * r)));
                sum[r] = _mm512_add_epi64(sum[r], _mm512_mul_epu32(d, limbs));
            }
        }
        for (int r = 0; r < Rows; r++) sink += _mm512_reduce_add_epi64(sum[r]);
    });
}

int main() {
    keygen();
    chkinit();
    const int K = 16;
    int8_t *cells = al<int8_t>((size_t)K * NC), challenges[K * 64];
    int16_t *z = al<int16_t>(2 * NC);
    int32_t *folded = al<int32_t>(NC);
    Col columns[K];
    for (size_t i = 0; i < (size_t)K * NC; i++) cells[i] = rng();
    for (int j = 0; j < K; j++) columns[j] = cells + (size_t)j * NC;
    for (auto &c : challenges) c = rng() % 5 - 2;
    for (int i = 0; i < 2 * NC; i++) z[i] = rng() % 20001 - 10000;
    for (auto &level : bits)
        for (auto &polynomial : level)
            for (auto &b : polynomial) b = rng() & 1;
    static F U[K * 256], V[K * 64], weights[NR], rows[NR];
    for (int i = 0; i < NR; i++) weights[i] = hashF("w", i);
    static i64 y[OUTPUTS];
    static int8_t digits[RANGE_ROWS * 64];
    for (int i = 0; i < OUTPUTS * DIGITS; i++) digits[i] = rng() % 4 - 1;
    static SqSC norms;

    auto committing = [&](int k) { return median([&] { commit(columns, k, U); }); };
    double commit1 = committing(1), commit4 = committing(4), commit16 = committing(16);
    double test = median([&] { shortness_test(z, y); });
    double range = median([&] { range_rounds(digits); });
    double norm = median([&] {
        F c[3];
        norms.init(z, weights);
        for (int b = 0; b < LN; b++) {
            norms.round(c);
            norms.bind(weights[b]);
        }
    });
    double forms = median([&] {  // per child, one linear form in each row for xi and one for theta
        for (int i = 0; i < 4; i++) lanes16(z + (i & 1) * NC, weights + 64 * i, rows);
    });
    double values = median([&] { evalV(columns, 11, weights, V); });
    double folding = median([&] { fold(columns, 11, challenges, folded); });

    int right = test_is_right(z, y);
    printf("the shortness test is computed correctly: %d\n", right);
    if (!right) return 1;
    printf("commit 1, 4, 16 columns in one pass: %.1f, %.1f, %.1f; each further column %.2f\n",
           commit1, commit4, commit16, (commit16 - commit1) / 15);
    printf("shortness test on two children %.1f\n", test);
    printf("sumcheck: range defect %.1f, norm defects %.1f, row forms of the children %.1f\n", range, norm, forms);
    printf("11 columns: values V_j %.1f, fold %.1f\n", values, folding);
    printf("sum for two children and three sets: %.1f\n",
           commit4 + test + commit1 + range + norm + forms + values + folding);
    for (int rank : {4, 5})  // a commitment has 64 * rank elements of 127 digits, padded to 128
        printf("digest at rank %d: 24 rows on one commitment %.1f, 32 rows on two %.1f\n",
               rank, digest<24>(rank * 8192), digest<32>(rank * 16384));
}
