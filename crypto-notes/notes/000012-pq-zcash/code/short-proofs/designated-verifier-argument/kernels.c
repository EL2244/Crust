// Three kernels of the server, each checked against a direct computation: the scan that a cohort shares, a pass over
// the trace in the clear, and the zero check of the inner protocol. usage: kernels [LOG_GATES]. Times go to standard
// error.
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "gf148.h"

typedef double v8 __attribute__((vector_size(64)));
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static void *alloc(size_t n) { return memset(aligned_alloc(64, (n + 63) & ~(size_t)63), 0, n); }

// ---- The scan. At each of the 4,736 embeddings, a complex matrix of plaintexts times 64 columns: two for each of 32
// validators. ----

enum { ROWS = 1020, COLS = 256, WIDTH = 64, FREQS = 24, TILE = 6 };
typedef struct {
    double re[TILE], im[TILE];
} tile_entry;
typedef struct {
    v8 re[2], im[2];
} sixteen;

static void scan_tile(sixteen out[TILE], const tile_entry *d, const sixteen *s) {
    v8 x[TILE][4];
    for (int i = 0; i < TILE; i++)
        x[i][0] = out[i].re[0], x[i][1] = out[i].re[1], x[i][2] = out[i].im[0], x[i][3] = out[i].im[1];
    for (int c = 0; c < COLS; c++) {
        v8 r0 = s[c].re[0], r1 = s[c].re[1], i0 = s[c].im[0], i1 = s[c].im[1];
#pragma GCC unroll 6
        for (int i = 0; i < TILE; i++) {
            double p = d[c].re[i], q = d[c].im[i];
            x[i][0] += p * r0, x[i][1] += p * r1, x[i][2] += p * i0, x[i][3] += p * i1;
            x[i][0] -= q * i0, x[i][1] -= q * i1, x[i][2] += q * r0, x[i][3] += q * r1;
        }
    }
    for (int i = 0; i < TILE; i++)
        out[i].re[0] = x[i][0], out[i].re[1] = x[i][1], out[i].im[0] = x[i][2], out[i].im[1] = x[i][3];
}

static int scan(rng *r) {
    enum { TILES = ROWS / TILE, GROUPS = WIDTH / 16, REPS = 5 };
    tile_entry(*d)[TILES][COLS] = alloc(FREQS * sizeof *d);
    sixteen(*s)[GROUPS][COLS] = alloc(FREQS * sizeof *s), (*o)[TILES][GROUPS][TILE] = alloc(FREQS * sizeof *o);
    for (size_t i = 0; i < FREQS * sizeof *d / 8; i++) ((double *)d)[i] = (int)(rnd(r) % 256) - 128;
    for (size_t i = 0; i < FREQS * sizeof *s / 8; i++) ((double *)s)[i] = (int)(rnd(r) % 65536) - 32768;
    double t = now();
    for (int rep = 0; rep < REPS; rep++)
        for (int f = 0; f < FREQS; f++)
            for (int i = 0; i < TILES; i++)
                for (int g = 0; g < GROUPS; g++) scan_tile(o[f][i][g], d[f][i], s[f][g]);
    t = now() - t;
    fprintf(stderr, "scan_shared_us %.3f\n",
            t / REPS / FREQS / ROWS / COLS / (WIDTH / 2) * 4736 * 1e6); // per plaintext and validator
    int ok = 1;
    for (int n = 0; n < 1000; n++) {
        int f = rnd(r) % FREQS, i = rnd(r) % TILES, g = rnd(r) % GROUPS, row = rnd(r) % TILE, l = rnd(r) % 16;
        double re = 0, im = 0;
        for (int c = 0; c < COLS; c++) {
            double p = d[f][i][c].re[row], q = d[f][i][c].im[row], x = s[f][g][c].re[l / 8][l % 8],
                   y = s[f][g][c].im[l / 8][l % 8];
            re += p * x - q * y, im += p * y + q * x;
        }
        ok &= o[f][i][g][row].re[l / 8][l % 8] == REPS * re && o[f][i][g][row].im[l / 8][l % 8] == REPS * im;
    }
    free(d), free(s), free(o);
    return ok;
}

// ---- A pass in the clear: the trace as a matrix, times a table of weights. Also plain products. ----

static gf fold_all(gf *t, const gf *z, int n) {
    for (int i = 0; i < n; i++)
        for (long w = 0; w < 1L << (n - 1 - i); w++)
            t[w] = gf_add(t[2 * w], gf_mul(z[i], gf_add(t[2 * w], t[2 * w + 1])));
    return t[0];
}

static int pass(rng *r) {
    enum { L = 12, N = 1 << L };
    gf *d = alloc(sizeof(gf) * N * N), *e = alloc(sizeof(gf) * N), *out = alloc(sizeof(gf) * N), z[2 * L];
    for (long i = 0; i < (long)N * N; i++) d[i] = gf_random(r);
    for (int i = 0; i < 2 * L; i++) z[i] = gf_random(r);
    gf_eq_table(e, z, L);
    double t = now();
    for (long i = 0; i < N; i++) {
        gf_wide s;
        gf_wide_zero(&s);
        for (long c = 0; c < N; c++) gf_mac(&s, d[i * N + c], e[c]);
        out[i] = gf_reduce(&s);
    }
    fprintf(stderr, "pass_ns %.3f\n", (now() - t) / N / N * 1e9);
    gf a = fold_all(out, z + L, L);
    t = now();
    gf b = fold_all(d, z, 2 * L);
    fprintf(stderr, "product_ns %.3f\n", (now() - t) / N / N * 1e9);
    free(d), free(e), free(out);
    return gf_eq(a, b);
}

// ---- The zero check on tables of bits. The first five rounds come from the values on the grid {0, 1, infinity}^5,
// which are bits. ----

enum { K = 5, CUBE = 1 << K, GRID = 243 };
typedef uint64_t
    block[CUBE]; // block[y] holds the gates (y, x) for 64 values of x; the digits of y are the first variables

// Digit i of a grid point, in base 3, is 0, 1 or 2 for infinity, where a line takes its slope
static void extend(uint64_t g[GRID], const block t) {
    uint64_t u[2][GRID];
    memcpy(u[0], t, sizeof(block));
    for (int i = 0, done = 1, rest = CUBE / 2; i < K; i++, done *= 3, rest /= 2) {
        const uint64_t *in = u[i & 1];
        uint64_t *out = i == K - 1 ? g : u[~i & 1];
        for (int h = 0; h < rest; h++)
            for (int l = 0; l < done; l++) {
                uint64_t v0 = in[2 * h * done + l], v1 = in[(2 * h + 1) * done + l];
                out[3 * h * done + l] = v0, out[(3 * h + 1) * done + l] = v1, out[(3 * h + 2) * done + l] = v0 ^ v1;
            }
    }
}

// table[p][byte] is the sum of the weights 8 p + i over the bits i of the byte
static void byte_tables(__m256i (*table)[256], const gf *weight, int bytes) {
    for (int p = 0; p < bytes; p++) {
        table[p][0] = _mm256_setzero_si256();
        for (int v = 1; v < 256; v++) {
            gf w = weight[8 * p + __builtin_ctz(v)];
            table[p][v] = table[p][v & (v - 1)] ^ _mm256_set_epi64x(0, w.w[2], w.w[1], w.w[0]);
        }
    }
}
static inline gf look_up(__m256i (*table)[256], uint64_t x, int bytes) {
    __m256i s = table[0][x & 255];
    for (int p = 1; p < bytes; p++) s ^= table[p][x >> 8 * p & 255];
    return (gf){{s[0], s[1], s[2]}};
}

// out[x] = the 32 bits t[y] >> x & 1
static void transpose(uint32_t out[64], const block t) {
    __m512i v[4];
    for (int i = 0; i < 4; i++) v[i] = _mm512_loadu_si512(t + 8 * i);
    for (int x = 63; x >= 0; x--) {
        out[x] = _mm512_movepi64_mask(v[0]) | _mm512_movepi64_mask(v[1]) << 8 | _mm512_movepi64_mask(v[2]) << 16 |
                 (uint32_t)_mm512_movepi64_mask(v[3]) << 24;
        for (int i = 0; i < 4; i++) v[i] = _mm512_add_epi64(v[i], v[i]);
    }
}

// The verifier's step on the message (g1, g2)
static gf step(gf claim, gf g1, gf g2, gf r, gf s) {
    return gf_add(claim, gf_add(gf_mul(gf_add(r, s), g1), gf_mul(gf_add(r, gf_mul(s, s)), g2)));
}

// Runs prover and verifier on tables with c = a b, or with one gate flipped. Returns whether the last claim is true.
static int zero_check(int nu, int fault, rng *rg, double time[2]) {
    long blocks = 1L << (nu - K - 6), n = blocks * 64;
    block *t[3];
    for (int i = 0; i < 3; i++) t[i] = alloc(blocks * sizeof(block));
    for (long b = 0; b < blocks; b++)
        for (int y = 0; y < CUBE; y++) t[0][b][y] = rnd(rg), t[1][b][y] = rnd(rg), t[2][b][y] = t[0][b][y] & t[1][b][y];
    t[2][blocks / 3][11] ^= (uint64_t)fault << 17;
    gf r[64], s[64], claim = {}, *f[3], *high = alloc(blocks * sizeof(gf)), low[4096], grid[GRID];
    for (int i = 0; i < nu; i++) r[i] = gf_random(rg), s[i] = gf_random(rg);
    for (int i = 0; i < 3; i++) f[i] = alloc(n * sizeof(gf));
    static __m256i table[8][256];
    static gf_wide sum[GRID];
    int corner[GRID]; // the vertex of the cube at a grid point, or -1
    for (int g = 0; g < GRID; g++) {
        corner[g] = 0;
        for (int i = 0, v = g; i < K; i++, v /= 3)
            corner[g] = v % 3 == 2 || corner[g] < 0 ? -1 : corner[g] | v % 3 << i;
        gf_wide_zero(&sum[g]);
    }

    double t0 = now();
    gf_eq_table(low, r + K, 6), gf_eq_table(high, r + K + 6, nu - K - 6);
    byte_tables(table, low, 8);
    for (long b = 0; b < blocks; b++) {
        uint64_t x[GRID], y[GRID];
        extend(x, t[0][b]), extend(y, t[1][b]);
        for (int g = 0; g < GRID; g++) {
            uint64_t e = (x[g] & y[g]) ^ (corner[g] < 0 ? 0 : t[2][b][corner[g]]);
            if (e) gf_mac(&sum[g], look_up(table, e, 8), high[b]);
        }
    }
    for (int g = 0; g < GRID; g++) grid[g] = gf_reduce(&sum[g]);
    for (int i = 0, size = GRID / 3; i < K; i++, size /= 3) {
        gf v[3] = {}, e[CUBE];
        gf_eq_table(e, r + i + 1, K - 1 - i);
        for (int y = 0; y < 1 << (K - 1 - i); y++) {
            int g = 0;
            for (int j = 0, p = 1; j < K; j++, p *= 3) g += (y >> j & 1) * p;
            for (int d = 0; d < 3; d++) v[d] = gf_add(v[d], gf_mul(e[y], grid[3 * g + d]));
        }
        claim = step(claim, gf_add(gf_add(v[0], v[1]), v[2]), v[2], r[i], s[i]);
        gf q = gf_add(s[i], gf_mul(s[i], s[i]));
        for (int g = 0; g < size; g++)
            grid[g] = gf_add(gf_add(grid[3 * g], gf_mul(s[i], gf_add(grid[3 * g], grid[3 * g + 1]))),
                             gf_mul(q, grid[3 * g + 2]));
    }
    double t1 = now();
    gf_eq_table(low, s, K);
    byte_tables(table, low, CUBE / 8);
    for (int i = 0; i < 3; i++)
        for (long b = 0; b < blocks; b++) {
            uint32_t bits[64];
            transpose(bits, t[i][b]);
            for (int x = 0; x < 64; x++) f[i][64 * b + x] = look_up(table, bits[x], CUBE / 8);
        }
    time[1] = now() - t1;
    for (int i = K; i < nu; i++) {
        int rest = nu - 1 - i, inner = rest < 10 ? rest : 10;
        gf_eq_table(low, r + i + 1, inner), gf_eq_table(high, r + i + 1 + inner, rest - inner);
        gf g1 = {}, g2 = {};
        for (long h = 0; h < 1L << (rest - inner); h++) {
            gf_wide s1, s2;
            gf_wide_zero(&s1), gf_wide_zero(&s2);
            for (long l = 0; l < 1L << inner; l++) {
                const gf *a = f[0] + 2 * (h << inner | l), *b = f[1] + 2 * (h << inner | l),
                         *c = f[2] + 2 * (h << inner | l);
                gf_wide m; // g1 = a0 b1 + a1 b0 + c0 + c1, and g2 is the product of the slopes
                gf_wide_zero(&m);
                gf_mac(&m, a[0], b[1]), gf_mac(&m, a[1], b[0]);
                gf_mac(&s1, gf_add(gf_reduce(&m), gf_add(c[0], c[1])), low[l]);
                gf_mac(&s2, gf_mul(gf_add(a[0], a[1]), gf_add(b[0], b[1])), low[l]);
            }
            g1 = gf_add(g1, gf_mul(gf_reduce(&s1), high[h])), g2 = gf_add(g2, gf_mul(gf_reduce(&s2), high[h]));
        }
        claim = step(claim, g1, g2, r[i], s[i]);
        for (int j = 0; j < 3; j++)
            for (long w = 0; w < 1L << rest; w++)
                f[j][w] = gf_add(f[j][2 * w], gf_mul(s[i], gf_add(f[j][2 * w], f[j][2 * w + 1])));
    }
    time[0] = now() - t0;
    int ok = gf_eq(claim, gf_add(gf_mul(f[0][0], f[1][0]), f[2][0]));
    for (int i = 0; i < 3; i++) free(t[i]), free(f[i]);
    free(high);
    return ok;
}

int main(int argc, char **argv) {
    int nu = argc > 1 ? atoi(argv[1]) : 28;
    assert(nu >= 12 && nu <= 34);
    rng r = {1};
    double time[2], unused[2];
    int a = scan(&r), b = pass(&r), c = zero_check(nu, 0, &r, time), d = zero_check(16, 1, &r, unused);
    fprintf(stderr, "zero_check_ns %.3f\nbit_sum_ns %.3f\n", time[0] / (1L << nu) * 1e9,
            time[1] / (3L << nu) * 1e9); // per gate, per bit
    printf("shared scan agrees with direct sums: %d\npass agrees with folding: %d\n", a, b);
    printf("zero check on 2^%d true gates ends in a true claim: %d; with one false gate among 2^16: %d\n", nu, c, d);
    return !(a && b && c && !d);
}
