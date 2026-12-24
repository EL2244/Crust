// The ring Z[zeta_149][X]/(X^64 + 1), in the basis zeta^k X^j with 1 <= k <= 148 and j < 64.
// Products go through the complex embeddings. Long coefficients are cut into limbs, so that each limb product is exact
// in doubles.
#pragma once
#include <assert.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include "gf148.h"

enum { NX = 64, NZ = 148, HALF = 74, PAD = 80, NV = PAD / 8, DIM = NX * NZ, LIMB = 19 };
typedef double v8 __attribute__((vector_size(64)));
typedef __int128 i128;
typedef struct {
    i128 c[NX][NZ];
} poly; // c[j][k - 1] belongs to zeta^k X^j
typedef struct {
    double c[NX][NZ];
} real_poly;
typedef struct {
    v8 re[NX][NV], im[NX][NV];
} freq; // 64 x 74 embeddings, one from each conjugate pair
typedef struct {
    double c[NX][PAD];
} half_table;

static v8 COS[HALF][NV], SIN[HALF][NV];
static double TW_RE[2 * NX], TW_IM[2 * NX];
static double worst_rounding; // the largest distance from an integer seen where a result must be exact

static void *alloc(size_t n) {
    void *p = aligned_alloc(64, (n + 63) & ~(size_t)63);
    assert(p);
    return p;
}

static void ring_init(void) {
    for (int k = 0; k < HALF; k++)
        for (int t = 0; t < PAD; t++) {
            long double x = 2 * M_PIl * ((k + 1) * (t + 1) % 149) / 149;
            COS[k][t / 8][t % 8] = t < HALF ? cosl(x) : 0;
            SIN[k][t / 8][t % 8] = t < HALF ? sinl(x) : 0;
        }
    for (int j = 0; j < 2 * NX; j++) TW_RE[j] = cosl(M_PIl * j / NX), TW_IM[j] = sinl(M_PIl * j / NX);
}

// out = in * table, for a 64 x 74 input and a 74 x 74 table
static void matmul(v8 out[NX][NV], const double (*in)[PAD], v8 table[HALF][NV]) {
    for (int j = 0; j < NX; j += 4)
        for (int h = 0; h < NV; h += 5) {
            v8 s[4][5] = {};
            for (int k = 0; k < HALF; k++) {
#pragma GCC unroll 4
                for (int r = 0; r < 4; r++)
#pragma GCC unroll 5
                    for (int v = 0; v < 5; v++) s[r][v] += in[j + r][k] * table[k][h + v];
            }
            for (int r = 0; r < 4; r++)
                for (int v = 0; v < 5; v++) out[j + r][h + v] = s[r][v];
        }
}

static inline void rotate(v8 *re, v8 *im, double c, double s) {
    v8 x = *re, y = *im;
    *re = x * c - y * s, *im = x * s + y * c;
}

// From the sums and differences of the coefficients of zeta^k and zeta^-k, and the coefficient of zeta^0 if there is
// one. The output is in bit-reversed order in j.
static void forward_folded(freq *f, const half_table *sum, const half_table *diff, const double *c0) {
    matmul(f->re, sum->c, COS);
    matmul(f->im, diff->c, SIN);
    static const v8 last = {1, 1, 0, 0, 0, 0, 0, 0};
    for (int j = 0; j < NX; j++)
        for (int v = 0; v < NV; v++) {
            if (c0) f->re[j][v] += v < NV - 1 ? c0[j] + (v8){} : c0[j] * last;
            rotate(&f->re[j][v], &f->im[j][v], TW_RE[j], TW_IM[j]);
        }
    for (int h = NX / 2; h; h /= 2)
        for (int b = 0; b < NX; b += 2 * h)
            for (int i = 0; i < h; i++)
                for (int v = 0; v < NV; v++) {
                    v8 *ar = &f->re[b + i][v], *ai = &f->im[b + i][v], *br = &f->re[b + i + h][v],
                       *bi = &f->im[b + i + h][v];
                    v8 dr = *ar - *br, di = *ai - *bi;
                    *ar += *br, *ai += *bi;
                    rotate(&dr, &di, TW_RE[i * NX / h], TW_IM[i * NX / h]);
                    *br = dr, *bi = di;
                }
}

static void forward(freq *f, const real_poly *u) {
    half_table sum, diff;
    for (int j = 0; j < NX; j++)
        for (int k = 0; k < HALF; k++) {
            sum.c[j][k] = u->c[j][k] + u->c[j][NZ - 1 - k];
            diff.c[j][k] = u->c[j][k] - u->c[j][NZ - 1 - k];
        }
    forward_folded(f, &sum, &diff, NULL);
}

// Destroys f.
static void backward(real_poly *u, freq *f) {
    for (int h = 1; h < NX; h *= 2)
        for (int b = 0; b < NX; b += 2 * h)
            for (int i = 0; i < h; i++)
                for (int v = 0; v < NV; v++) {
                    v8 *ar = &f->re[b + i][v], *ai = &f->im[b + i][v], *br = &f->re[b + i + h][v],
                       *bi = &f->im[b + i + h][v];
                    v8 tr = *br, ti = *bi;
                    rotate(&tr, &ti, TW_RE[i * NX / h], -TW_IM[i * NX / h]);
                    *br = *ar - tr, *bi = *ai - ti, *ar += tr, *ai += ti;
                }
    const double scale = 2.0 / (149 * NX);
    for (int j = 0; j < NX; j++)
        for (int v = 0; v < NV; v++) rotate(&f->re[j][v], &f->im[j][v], scale * TW_RE[j], -scale * TW_IM[j]);
    v8 even[NX][NV], odd[NX][NV];
    matmul(even, (const double(*)[PAD])f->re, COS);
    matmul(odd, (const double(*)[PAD])f->im, SIN);
    for (int j = 0; j < NX; j++) {
        const double *re = (const double *)f->re[j], *e = (const double *)even[j], *o = (const double *)odd[j];
        double c0 = 0;
        for (int t = 0; t < HALF; t++) c0 += re[t];
        for (int k = 0; k < HALF; k++) u->c[j][k] = e[k] + o[k] - c0, u->c[j][NZ - 1 - k] = e[k] - o[k] - c0;
    }
}

static inline void freq_mac(freq *restrict s, const freq *restrict a, const freq *restrict b) {
    for (int j = 0; j < NX; j++)
        for (int v = 0; v < NV; v++) {
            s->re[j][v] += a->re[j][v] * b->re[j][v] - a->im[j][v] * b->im[j][v];
            s->im[j][v] += a->re[j][v] * b->im[j][v] + a->im[j][v] * b->re[j][v];
        }
}

static inline void freq_axpy(freq *restrict s, double c, const freq *restrict a) {
    for (int j = 0; j < NX; j++)
        for (int v = 0; v < NV; v++) s->re[j][v] += c * a->re[j][v], s->im[j][v] += c * a->im[j][v];
}

// The representative of x modulo 2^bits in [-2^(bits-1), 2^(bits-1))
static inline i128 center(i128 x, int bits) { return (i128)((unsigned __int128)x << (128 - bits)) >> (128 - bits); }
static inline i128 shift_round(i128 x, int s) {
    return s > 0 ? (x + ((i128)1 << (s - 1))) >> s : (i128)((unsigned __int128)x << -s);
}
static inline int limbs(int bits) { return (bits + LIMB - 1) / LIMB; }

// Takes the low 'bits' bits off every coefficient of x, centered, into d. The last digit takes what is left.
static void take_digit(poly *d, poly *x, int bits, int last) {
    for (int j = 0; j < NX; j++)
        for (int k = 0; k < NZ; k++) {
            i128 v = last ? x->c[j][k] : center(x->c[j][k], bits);
            d->c[j][k] = v, x->c[j][k] = (x->c[j][k] - v) >> bits;
        }
}

// The transforms of the n limbs of x
static void forward_limbs(freq *f, const poly *x, int n) {
    real_poly u[n];
    for (int j = 0; j < NX; j++)
        for (int k = 0; k < NZ; k++) {
            i128 v = x->c[j][k];
            for (int l = 0; l < n - 1; l++) {
                int64_t d = (int64_t)((uint64_t)v << (64 - LIMB)) >> (64 - LIMB);
                u[l].c[j][k] = d, v = (v - d) >> LIMB;
            }
            u[n - 1].c[j][k] = (int64_t)v;
        }
    for (int l = 0; l < n; l++) forward(&f[l], &u[l]);
}

// Whether limb l of a sum matters after a division by 2^shift and a reduction modulo 2^bits
static inline int limb_counts(int l, int shift, int bits) {
    return LIMB * l - shift < bits && LIMB * l - shift > -3 * LIMB;
}

// out = round(sum_l s[l] 2^(LIMB l - shift)) modulo 2^bits. Destroys s.
static void backward_limbs(poly *out, freq *s, int n, int shift, int bits) {
    real_poly u;
    freq low;
    memset(&low, 0, sizeof low);
    int l = 0;
    for (; l < n && LIMB * l - shift <= 2; l++)
        if (limb_counts(l, shift, bits)) freq_axpy(&low, ldexp(1, LIMB * l - shift), &s[l]);
    backward(&u, &low);
    for (int j = 0; j < NX; j++)
        for (int k = 0; k < NZ; k++) out->c[j][k] = (int64_t)nearbyint(u.c[j][k]);
    double worst = 0;
    for (; l < n && LIMB * l - shift < bits; l++) {
        backward(&u, &s[l]);
        for (int j = 0; j < NX; j++)
            for (int k = 0; k < NZ; k++) {
                double r = nearbyint(u.c[j][k]);
                worst = fmax(worst, fabs(u.c[j][k] - r));
                out->c[j][k] = (unsigned __int128)out->c[j][k] + ((unsigned __int128)(int64_t)r << (LIMB * l - shift));
            }
    }
#pragma omp critical(rounding)
    if (worst > worst_rounding) worst_rounding = worst;
    for (int j = 0; j < NX; j++)
        for (int k = 0; k < NZ; k++) out->c[j][k] = center(out->c[j][k], bits);
}

// s[i + l] += a[i] b[l], where it matters
static void limbs_mac(freq *s, const freq *a, int na, const freq *b, int nb, int shift, int bits) {
    for (int i = 0; i < na; i++)
        for (int l = 0; l < nb; l++)
            if (limb_counts(i + l, shift, bits)) freq_mac(&s[i + l], &a[i], &b[l]);
}

// out = x(zeta, X^k) X^e, for odd k
static void automorphism(poly *out, const poly *x, int k, int e) {
    for (int j = 0; j < NX; j++) {
        int t = (j * k + e + 2 * NX * NX) % (2 * NX);
        for (int i = 0; i < NZ; i++) out->c[t % NX][i] = t < NX ? x->c[j][i] : -x->c[j][i];
    }
}
