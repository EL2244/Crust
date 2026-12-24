// Counts the products of random P-521 elements (limbs of 58 bits) whose recombination has a negative limb, for the multiples 0 p to 4 p.
// g++ -O2 random.cpp -o random; ./random [LOG2]
#include <cstdint>
#include <cstdio>
#include <cstdlib>
typedef unsigned __int128 u128;
static uint64_t s = 1;
static uint64_t next() {
    uint64_t z = s += 0x9e3779b97f4a7c15; /* SplitMix64 */
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
    z = (z ^ z >> 27) * 0x94d049bb133111eb;
    return z ^ z >> 31;
}
int main(int argc, char **argv) {
    const int64_t L = (1ll << 58) - 1;
    const int pairs[6][2] = {{0, -1}, {1, -1}, {2, -1}, {0, 1}, {1, 2}, {0, 2}};
    const int sign[5][6] = {{1, 0, 0, 0, 0, 0}, {-1, -1, 0, 1, 0, 0}, {-1, 1, -1, 0, 0, 1}, {0, -1, -1, 0, 1, 0}, {0, 0, 1, 0, 0, 0}};
    int log2 = argc > 1 ? atoi(argv[1]) : 30;
    long bad[5] = {};
    for (long n = 0; n >> log2 == 0; n++) {
        uint64_t a[9], b[9];
        for (int i = 0; i < 9; i++) a[i] = next() >> (6 + (i == 8)), b[i] = next() >> (6 + (i == 8));
        int64_t t[9] = {};
        for (int q = 0; q < 6; q++) {
            uint64_t x[3], y[3];
            for (int c = 0, u = pairs[q][0], v = pairs[q][1]; c < 3; c++) {
                x[c] = a[u + 3 * c] + (v < 0 ? 0 : a[v + 3 * c]);
                y[c] = b[u + 3 * c] + (v < 0 ? 0 : b[v + 3 * c]);
            }
            for (int c = 0; c < 3; c++) {
                u128 col = 0;
                for (int i = 0; i < 3; i++) col += (u128)(x[i] << (i > c)) * y[(c - i + 3) % 3];
                for (int e = 0; e < 5; e++) {
                    int i = e + 3 * c;
                    t[i % 9] += sign[e][q] * (1 + i / 9) * (int64_t)(col & L);
                    t[(i + 1) % 9] += sign[e][q] * (1 + (i + 1) / 9) * (int64_t)(col >> 58);
                }
            }
        }
        for (int k = 0; k < 5; k++) {
            bool negative = false;
            for (int i = 0; i < 9; i++) negative |= t[i] + k * (L >> (i == 8)) < 0;
            bad[k] += negative;
        }
    }
    for (int k = 0; k < 5; k++) printf("k = %d: %ld of 2^%d products have a negative limb\n", k, bad[k], log2);
}
