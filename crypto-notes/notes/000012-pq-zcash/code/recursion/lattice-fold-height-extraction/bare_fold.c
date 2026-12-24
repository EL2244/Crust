// Build: gcc -O3 -march=native bare_fold.c -o bare_fold -lm
// The witness fold sum_i c_i w_i over Z[X]/(X^256+1), for f inputs of 2^23 coefficients and rounded Gaussian
// challenges of deviation 7.5. It is over the integers: the modulus and the rank of the commitment do not enter.
// Inputs have the norm bound of the level below the root in the ternary variant of a tree of arity f and depth D.
// Products use a double-precision transform, eight rows at a time. Results go to stdout, times to stderr.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
enum { DEG = 256, H = 128, ROWS = 1 << 15, BLK = ROWS / 8, FMAX = 16 };
typedef double vd __attribute__((vector_size(64)));
typedef int32_t vi __attribute__((vector_size(32)));
typedef int64_t vl __attribute__((vector_size(64)));
static uint64_t s = 1;
static uint64_t rnd(void) {
    uint64_t z = s += 0x9e3779b97f4a7c15;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
    z = (z ^ z >> 27) * 0x94d049bb133111eb;
    return z ^ z >> 31;
}
static double unit(void) { return ((rnd() >> 11) + 0.5) / 9007199254740992.0; }
static double gauss(void) { return sqrt(-2 * log(unit())) * cos(2 * M_PI * unit()); }
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static double wr[H], wi[H]; // root of each node of the splitting tree of X^128 - i
static void roots(int node, double angle) {
    if (node >= H) return;
    wr[node] = cos(angle / 2);
    wi[node] = sin(angle / 2);
    roots(2 * node, angle / 2);
    roots(2 * node + 1, angle / 2 + M_PI);
}
static void forward(vd *a, vd *b) {
    for (int h = H / 2, n = 1; h; h /= 2)
        for (int o = 0; o < H; o += 2 * h, n++)
            for (int k = o; k < o + h; k++) {
                vd x = a[k + h] * wr[n] - b[k + h] * wi[n], y = a[k + h] * wi[n] + b[k + h] * wr[n];
                a[k + h] = a[k] - x;
                b[k + h] = b[k] - y;
                a[k] += x;
                b[k] += y;
            }
}
static void inverse(vd *a, vd *b) {
    for (int h = 1; h < H; h *= 2)
        for (int o = 0, n = H / 2 / h; o < H; o += 2 * h, n++)
            for (int k = o; k < o + h; k++) {
                vd x = a[k] - a[k + h], y = b[k] - b[k + h];
                a[k] += a[k + h];
                b[k] += b[k + h];
                a[k + h] = x * wr[n] + y * wi[n];
                b[k + h] = y * wr[n] - x * wi[n];
            }
}
static int c[FMAX][DEG];
static double ch[FMAX][DEG], worst;
static vi *w[FMAX]; // [block of 8 rows][coefficient][row]
static vl *z;
static void fold(int f, int watch) {
    static vd t[DEG], acc[DEG];
    for (int i = 0; i < f; i++) {
        for (int k = 0; k < DEG; k++) t[k] = (vd){0} + c[i][k];
        forward(t, t + H);
        for (int k = 0; k < DEG; k++) ch[i][k] = t[k][0] / H;
    }
    for (int b = 0; b < BLK; b++) {
        for (int k = 0; k < DEG; k++) acc[k] = (vd){0};
        for (int i = 0; i < f; i++) {
            for (int k = 0; k < DEG; k++) t[k] = __builtin_convertvector(w[i][(size_t)b * DEG + k], vd);
            forward(t, t + H);
            for (int k = 0; k < H; k++) {
                acc[k] += t[k] * ch[i][k] - t[k + H] * ch[i][k + H];
                acc[k + H] += t[k] * ch[i][k + H] + t[k + H] * ch[i][k];
            }
        }
        inverse(acc, acc + H);
        for (int k = 0; k < DEG; k++) {
            vd r = (acc[k] + 0x1.8p52) - 0x1.8p52;
            z[(size_t)b * DEG + k] = __builtin_convertvector(r, vl);
            if (watch)
                for (int l = 0; l < 8; l++) worst = fmax(worst, fabs(acc[k][l] - r[l]));
        }
    }
}
int main(void) {
    roots(1, M_PI / 2);
    for (int i = 0; i < FMAX; i++) w[i] = aligned_alloc(64, (size_t)BLK * DEG * 32);
    z = aligned_alloc(64, (size_t)BLK * DEG * 64);
    int shape[2][2] = {{2, 3}, {16, 3}};
    for (int q = 0; q < 2; q++) {
        int f = shape[q][0], D = shape[q][1];
        double step = sqrt(1.1 * f) * 120, in = sqrt(35.2 * f) * pow(step, D - 2); // per coefficient
        int half = (int)(in * sqrt(3));
        double sw = 0, sz = 0;
        for (int i = 0; i < f; i++) {
            for (int k = 0; k < DEG; k++) c[i][k] = (int)lround(7.5 * gauss());
            for (size_t k = 0; k < (size_t)ROWS * DEG; k++) {
                int v = (int)(rnd() % (2 * half - 1)) - half + 1;
                ((int32_t *)w[i])[k] = v;
                if (!i) sw += (double)v * v;
            }
        }
        for (int r = 0; r < 7; r++) {
            double t = now();
            fold(f, 0);
            fprintf(stderr, "f %d: %.4f s\n", f, now() - t);
        }
        worst = 0;
        fold(f, 1);
        int bad = 0, rows = 0;
        for (int r = 0; r < ROWS; r += 331, rows++)
            for (int k = 0; k < DEG; k++) {
                int64_t v = 0;
                for (int i = 0; i < f; i++)
                    for (int n = 0; n < DEG; n++) {
                        int64_t p = (int64_t)c[i][n] * w[i][(size_t)(r / 8) * DEG + ((k - n) & (DEG - 1))][r % 8];
                        v += n <= k ? p : -p;
                    }
                bad += v != z[(size_t)(r / 8) * DEG + k][r % 8];
            }
        for (size_t k = 0; k < (size_t)ROWS * DEG; k++) {
            double v = ((int64_t *)z)[k];
            sz += v * v;
        }
        printf(
            "f %d, D %d: lg input norm %.2f, lg output norm %.2f, lg bound %.2f, rounding error below 2^%d, rows compared %d, coefficients that differ %d\n",
            f, D, log2(sw) / 2, log2(sz) / 2, log2(in * step) + 11.5, (int)ceil(log2(worst)), rows, bad);
    }
}
