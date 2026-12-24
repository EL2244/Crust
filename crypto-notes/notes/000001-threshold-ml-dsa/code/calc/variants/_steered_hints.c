/* The chance that a steered commitment needs no more hints than a signature carries, for one key of the model in steered_hints.py.
   Use: hints KEY ATTEMPTS LOG2_SHIFTS FLIPS FIVE ROW STRETCH PARTS SEED
   FIVE     deviation of the hidden noise on all rows but the first; ROW the same on the first row
   STRETCH  0 centres nothing. At f > 0, 256 f places are centred, with residuals of deviation 400000 * 2^(-(0.04 / f)(j + 10 f)).
   PARTS    how many such residuals add up: one for the commitment, and one or two for the stored shifts
   Prints the sums over the attempts of the chance, of its square, of the mean count of hints, and of this count on the first row.
   ROWS, TAU, OMEGA and FILTER set the format: rows of w, weight of a challenge, hints allowed, bound on the squared autocorrelation over 255 lags. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N (256 * ROWS)
#define G2 261888
#define W (2 * G2)
#define BINS 2048

static uint64_t state;
/* SplitMix64. */
static uint64_t next(void) { uint64_t z = state += 0x9E3779B97F4A7C15; z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9; z = (z ^ z >> 27) * 0x94D049BB133111EB; return z ^ z >> 31; }
static double uniform(void) { return ((next() >> 11) + 0.5) / 9007199254740992.0; }
static double normal(void) {
    double r = sqrt(-2 * log(uniform()));
    return r * cos(6.283185307179586 * uniform());
}
static double tail(double x) { return 0.5 * erfc(x / sqrt(2.0)); }
/* The chance of a hint at the place r of a cell with centre 0, under noise of deviation s. */
static double hint(double r, double s) { return tail((G2 - r) / s) + tail((G2 + r) / s); }
/* A place in [0, W): uniform, or a residual of deviation s around the centre. */
static int place(double s, double factor) {
    if (s < 0) return next() % W;
    long v = lround(s * factor * normal()) % W;
    return v < 0 ? v + W : v;
}
static double few(const double *p) {
    double d[OMEGA + 2] = {1}, sum = 0;
    for (int i = 0; i < N; i++) {
        if (p[i] < 1e-9) continue;
        for (int k = OMEGA + 1; k > 0; k--) d[k] = d[k] * (1 - p[i]) + d[k - 1] * p[i];
        d[0] *= 1 - p[i];
    }
    for (int k = 0; k <= OMEGA; k++) sum += d[k];
    return sum;
}

int main(int count, char **v) {
    if (count != 10) return 2;
    int key = atoi(v[1]), attempts = atoi(v[2]), bits = atoi(v[3]), flips = atoi(v[4]), parts = atoi(v[8]);
    double five = atof(v[5]), first = atof(v[6]), f = atof(v[7]), residual[N], noise[ROWS];
    if (flips < 0 || flips > 16 || bits < 0 || bits > 24 || !(f >= 0 && f <= ROWS)) { fputs("bad arguments\n", stderr); return 2; }
    int centred = (int)lround(256 * f), low = 1 << ((bits + 1) / 2), high = 1 << (bits / 2);
    for (int i = 0; i < N; i++) residual[i] = -1;
    for (int j = 0; j < centred; j++) residual[centred - 1 - j] = 400000 * pow(2, -(0.04 / f) * (j + 10 * f));
    /* The score of a shift is the mean count of hints, with c t0 taken as normal noise. */
    static float table[ROWS][BINS];
    for (int r = 0; r < ROWS; r++) {
        noise[r] = r ? five : first;
        double s = sqrt(noise[r] * noise[r] + SPREAD * SPREAD);
        for (int k = 0; k < BINS; k++) {
            double x = (k + 0.5) * W / BINS;
            table[r][k] = hint(x > G2 ? x - W : x, s);
        }
    }
    state = strtoull(v[9], 0, 10) * 1000003 + key * 7919 + 1;
    int *a = malloc(sizeof(int) * low * N), *b = malloc(sizeof(int) * high * N), t0[N];
    double stored = sqrt((parts - 1) / 2.0), sum = 0, squares = 0, hints = 0, hints_first = 0;
    if (!a || !b) { fputs("out of memory\n", stderr); return 2; }
    for (int i = 0; i < low * N; i++) a[i] = place(residual[i % N], stored);
    for (int i = 0; i < high * N; i++) b[i] = place(residual[i % N], stored);
    for (int i = 0; i < N; i++) t0[i] = (int)(next() % 8192) - 4095;
    for (int attempt = 0; attempt < attempts; attempt++) {
        int w[N], u[N], best_a = 0, best_b = 0, near[16], found = 0;
        double r0[N], p[N], kept[N], least = 1e9;
        float best = 1e9;
        for (int i = 0; i < N; i++) w[i] = place(residual[i], 1);
        for (int k = 0; k < low; k++) {
            for (int i = 0; i < N; i++) u[i] = (w[i] + a[k * N + i]) % W;
            for (int j = 0; j < high; j++) {
                float score = 0;
                for (int i = 0; i < N; i++) {
                    int x = u[i] + b[j * N + i];
                    score += table[i / 256][(int64_t)(x >= W ? x - W : x) * BINS / W];
                }
                if (score < best) best = score, best_a = k, best_b = j;
            }
        }
        for (int i = 0; i < N; i++) {
            long x = ((long)w[i] + a[best_a * N + i] + b[best_b * N + i]) % W;
            r0[i] = x > G2 ? x - W : x;
        }
        for (int k = 0; k < flips; k++) {
            near[k] = -1;
            for (int i = 0; i < N; i++) {
                int used = 0;
                for (int j = 0; j < k; j++) used |= near[j] == i;
                if (!used && (near[k] < 0 || fabs(r0[i]) > fabs(r0[near[k]]))) near[k] = i;
            }
        }
        for (int choice = 0; choice < 1 << flips; choice++) {
            int at[TAU], sign[TAU], taken[256] = {0}, lag[256] = {0};
            long energy = 0;
            for (int k = 0; k < TAU; k++) {
                do at[k] = next() & 255; while (taken[at[k]]);
                taken[at[k]] = sign[k] = next() & 1 ? 1 : -1;
            }
            for (int k = 0; k < TAU; k++)
                for (int j = 0; j < TAU; j++) {
                    int d = at[k] - at[j];
                    lag[d < 0 ? d + 256 : d] += d < 0 ? -sign[k] * sign[j] : sign[k] * sign[j];
                }
            for (int d = 1; d < 256; d++) energy += lag[d] * lag[d];
            if (energy > FILTER) continue;
            double score = 0;
            for (int r = 0; r < ROWS; r++) {
                long product[256] = {0};
                for (int k = 0; k < TAU; k++)
                    for (int i = 0; i < 256; i++) product[(i + at[k]) & 255] += (i + at[k] < 256 ? sign[k] : -sign[k]) * t0[256 * r + i];
                for (int i = 256 * r; i < 256 * r + 256; i++) {
                    double x = r0[i];
                    for (int k = 0; k < flips; k++)
                        if ((choice >> k & 1) && near[k] == i) x += x > 0 ? -W : W;
                    score += p[i] = hint(x + product[i & 255], noise[r]);
                }
            }
            if (score < least) least = score, found = 1, memcpy(kept, p, sizeof p);
        }
        if (!found) continue;
        double chance = few(kept);
        sum += chance, squares += chance * chance, hints += least;
        for (int i = 0; i < 256; i++) hints_first += kept[i];
    }
    printf("%.17g %.17g %.17g %.17g\n", sum, squares, hints, hints_first);
    return 0;
}
