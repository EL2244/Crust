/* Kernels of the edge prototype: two triangular samplers in double precision and an entropy coder. */
#include <math.h>
#include <stdint.h>
#include <string.h>

static double dot(const double *a, const double *b, long n) {
    double s = 0;
#pragma omp simd reduction(+ : s)
    for (long j = 0; j < n; j++) s += a[j] * b[j];
    return s;
}

/* Covariance L L^T, centre 0. All conditional widths L[i][i] are above 1,000: a coordinate is a rounded normal
   and the acceptance factor is 1 in double precision. g holds standard normals and is overwritten. */
void klein_wide(const double *L, long n, double *g, int64_t *out) {
    for (long i = 0; i < n; i++) {
        const double *row = L + i * n;
        double c = dot(row, g, i), x = nearbyint(c + row[i] * g[i]);
        out[i] = (int64_t)x;
        g[i] = (x - c) / row[i];
    }
}

/* One draw from the discrete Gaussian of width s and centre c by inversion of u; *mass is rho_s(Z - c). */
static int64_t draw(double s, double c, double u, double *mass) {
    double w[160], tot = 0, f = floor(c), h = -0.5 / (s * s);
    int r = (int)(13 * s) + 1;
    for (int j = -r; j <= r + 1; j++) {
        double x = f + j - c;
        tot += exp(h * x * x);
        w[j + r] = tot;
    }
    *mass = tot;
    int j = 0;
    while (j < 2 * r + 1 && w[j] <= u * tot) j++;
    return (int64_t)f + j - r;
}

void draw_many(double s, const double *c, const double *u, long n, int64_t *out) {
    double m;
    for (long i = 0; i < n; i++) out[i] = draw(s, c[i], u[i], &m);
}

/* Gram matrix L L^T of the basis under the form; t holds the inner products of the basis with the centre.
   Returns the logarithm of the product of rho(Z - c_i). */
double klein_narrow(const double *L, long n, double *t, const double *u, int64_t *out) {
    double lg = 0, m;
    for (long i = 0; i < n; i++) t[i] = (t[i] - dot(L + i * n, t, i)) / L[i * n + i];
    for (long i = n - 1; i >= 0; i--) {
        const double *row = L + i * n;
        int64_t k = draw(1 / row[i], t[i] / row[i], u[i], &m);
        out[i] = k;
        lg += log(m);
        if (k)
            for (long j = 0; j < i; j++) t[j] -= row[j] * k;
    }
    return lg;
}

/* Asymmetric numeral system: 24-bit frequencies, 40-bit state, byte output. */
#define LOW (1ULL << 32)
long ans_encode(const int64_t *start, const int64_t *freq, long n, uint8_t *buf, long cap) {
    uint64_t x = LOW;
    long p = cap;
    for (long i = n - 1; i >= 0; i--) {
        uint64_t f = freq[i];
        while (x >= f << 16) buf[--p] = x & 255, x >>= 8;
        x = (x / f << 24) + x % f + start[i];
    }
    for (int j = 0; j < 5; j++) buf[--p] = x & 255, x >>= 8;
    memmove(buf, buf + p, cap - p);
    return cap - p;
}

/* Symbol i is uniform with frequency step[i] if that is positive, and follows the table cum[off[i]..off[i]+len[i]]
   otherwise. Returns 1 if every symbol is below len[i] and the stream ends in the start state. */
int ans_decode(const uint8_t *buf, long bytes, const int64_t *step, const int64_t *off, const int64_t *len,
               const int64_t *cum, long n, int64_t *out) {
    uint64_t x = 0;
    long p = 0;
    if (bytes < 5) return 0;
    for (; p < 5; p++) x = x << 8 | buf[p];
    for (long i = 0; i < n; i++) {
        int64_t slot = x & 0xffffff, s, st, f;
        if (step[i] > 0) {
            f = step[i], s = slot / f, st = s * f;
            if (s >= len[i]) return 0;
        } else {
            const int64_t *c = cum + off[i];
            int64_t lo = 0, hi = len[i];
            while (hi - lo > 1) {
                int64_t m = (lo + hi) / 2;
                if (c[m] <= slot) lo = m; else hi = m;
            }
            s = lo, st = c[s], f = c[s + 1] - st;
        }
        out[i] = s;
        x = f * (x >> 24) + slot - st;
        while (x < LOW) {
            if (p >= bytes) return 0;
            x = x << 8 | buf[p++];
        }
    }
    return x == LOW && p == bytes;
}
