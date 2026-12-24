// samplers: tables (for samplers.py), fast path = slow path, moments; times on stderr
#include "arith.h"
int main() {
    init();
    gini();
    u32 k[8] = {5};
    for (int h = 0; h < 2; h++)
        for (int i = 0; i < (h ? 130 : 412); i += h ? 43 : 137) {
            printf("T %d %d ", h, i);
            for (int j = 7; j >= 0; j--) printf("%08x", TB[h][i].w[j]);
            puts("");
        }
    printf("last fast entries %016lx %016lx\n", CD[0][CT - 1], CD[1][CF_ - 1]);
    static i16 a[N], b[N];
    static i64 f[N], g[N];
    long d = 0;
    double sd = 805 * 0x1p29;
    for (int r = 0; r < 4; r++) {
        FRC = 0;
        gau(a, k, 1, r);
        flood(f, sd, k, 1, r);
        FRC = 1;
        gau(b, k, 1, r);
        flood(g, sd, k, 1, r);
        d += !!memcmp(a, b, 2 * N) + !!memcmp(f, g, 8 * N);
    }
    printf("fast != slow: %ld of 8 blocks\n", d);
    FRC = SLOW = 0;
    double m[2][4] = {0}, t0 = now();
    long h[9] = {0};
    int R = 4096;
    for (int r = 0; r < R; r++) {
        gau(a, k, 2, r);
        for (int i = 0; i < N; i++) {
            double x = a[i] / sqrt(655.5);
            m[0][0] += x;
            m[0][1] += x * x;
            m[0][2] += x * x * x * x;
            m[0][3] += !a[i];
        }
    }
    double t1 = now();
    for (int r = 0; r < R; r++) {
        flood(f, sd, k, 2, r);
        for (int i = 0; i < N; i++) {
            double x = f[i] / sd;
            m[1][0] += x;
            m[1][1] += x * x;
            m[1][2] += x * x * x * x;
            h[(int)(fmod(fabs(x) * 8, 1) * 8)]++;
        }
    }
    double t2 = now(), n = R * (double)N;
    printf("errors mean %.5f var %.5f kurt %.4f P0 %.6f (%.6f); flood %.5f %.5f %.4f; slow %ld; eighths of a cell",
           m[0][0] / n, m[0][1] / n, m[0][2] / n, m[0][3] / n, 1 / sqrt(M_PI * 1311), m[1][0] / n, m[1][1] / n,
           m[1][2] / n, SLOW);
    for (int i = 0; i < 8; i++) {
        double e = 0;
        for (int y = 0; y < 80; y++) e += erf((y + (i + 1) / 8.) / 8 / M_SQRT2) - erf((y + i / 8.) / 8 / M_SQRT2);
        printf(" %.1f", (h[i] - n * e) / sqrt(n * e));
    }
    puts(" sd");
    fprintf(stderr, "ns a draw: errors %.1f, flood %.1f\n", (t1 - t0) / n * 1e9, (t2 - t1) / n * 1e9);
}
