// build: gcc -O2 hash_miss.c -o hash_miss -lm
// Monte Carlo of the chance that a 4k-wise independent h misses kL points
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned short F;
static F EXP[131072], TB[65536];
static int LOG[65536];
static inline F mul(F a, F b) { return (a && b) ? EXP[LOG[a] + LOG[b]] : 0; }
static unsigned long long s = 88172645463325252ULL;
static unsigned rnd() {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return s >> 32;
}
int main() {
    unsigned x = 1;
    for (int i = 0; i < 65535; i++) {
        EXP[i] = EXP[i + 65535] = x;
        LOG[x] = i;
        x <<= 1;
        if (x & 65536) x ^= 0x1100B;
    }
    static char tr[65536];
    for (int z = 0; z < 65536; z++) {
        F r = 0, y = z;
        for (int i = 0; i < 16; i++) {
            r ^= y;
            y = mul(y, y);
        }
        tr[z] = r;
    }
    for (int z = 0; z < 65536; z++) {
        F r = 0;
        for (int i = 0; i < 16; i++) r |= tr[mul(1 << i, z)] << i;
        TB[z] = r;
    }
    for (int lam = 3; lam <= 5; lam += 2)
        for (int k = 1; k <= 6; k++)
            for (int per = 1; per <= 2; per++)
                for (int aff = 0; aff < 2; aff++) {
                    int L = 1 << lam, kap = aff ? 2 : 4 * k, n = k * L / per;
                    long T = 200000, ms = 0;
                    for (long t = 0; t < T; t++) {
                        F P[32];
                        for (int i = 0; i < kap; i++) P[i] = rnd();
                        int hit = 0;
                        for (int y = 0; y < n && !hit; y++) {
                            F z = 0;
                            for (int i = kap - 1; i >= 0; i--) z = mul(z, y) ^ P[i];
                            hit = (TB[z] & (L - 1)) < per;
                        }
                        ms += !hit;
                    }
                    printf("L %d k %d per-fibre %d kap %d miss %.4f indep %.4f bound %.4f 2^-k %.4f\n", L, k, per, kap,
                           (double)ms / T, pow(1 - (double)per / L, n), pow(.37, k) + pow(.22, k), pow(.5, k));
                }
}
