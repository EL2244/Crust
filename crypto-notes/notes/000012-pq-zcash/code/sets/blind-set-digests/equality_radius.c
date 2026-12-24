// gcc -O3 equality_radius.c -o equality_radius -lm && ./equality_radius
// least norm over all multipliers u of the doubling ladder 1,2,..,2^12 on two sides, for odd q in (n,60000], n=8192
#include <stdio.h>
#include <math.h>
int main() {
    double best = 1e30;
    long bq = 0;
    for (long q = 8193; q <= 60000; q += 2) {
        long lim = (long)(0.68 * 8192.0 * 8192 / 2);
        long mn = lim;
        for (long u = 1; u <= q / 2; u++) {
            long a = u, s = 0;
            int i;
            for (i = 0; i < 13; i++) {
                s += a * a;
                if (s >= mn) break;
                a *= 2;
                if (2 * a > q) a = q - a;
            }
            if (i == 13) mn = s;
        }
        if (mn < best) {
            best = mn;
            bq = q;
        }
    }
    printf("q %ld beta/n %.5f\n", bq, sqrt(2 * best) / 8192);
    printf("least squared norm %.0f, 2(n^2-1)/3 = %ld\n", 2 * best, 2 * (8192L * 8192 - 1) / 3);
}
