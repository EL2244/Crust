/* Kernels for lasting_modules_run.py: residues modulo Q = 2^132 - 10239 in three words, transforms, draws and projections. Nothing here runs in fixed time. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef __int128 i128;
typedef struct { u64 a[3]; } fe;
static const fe QQ = {{0ULL - 10239, ~0ULL, 15}}, ZERO = {{0, 0, 0}};
long long muls = 0;

static inline int geq(fe x, fe y) { return x.a[2] != y.a[2] ? x.a[2] > y.a[2] : x.a[1] != y.a[1] ? x.a[1] > y.a[1] : x.a[0] >= y.a[0]; }
static inline fe raw_sub(fe x, fe y) {
    fe r; u128 t = (u128)x.a[0] - y.a[0]; r.a[0] = t; t = (u128)x.a[1] - y.a[1] - ((t >> 64) & 1); r.a[1] = t; r.a[2] = x.a[2] - y.a[2] - ((t >> 64) & 1); return r;
}
static inline fe raw_add(fe x, fe y) {
    fe r; u128 t = (u128)x.a[0] + y.a[0]; r.a[0] = t; t = (u128)x.a[1] + y.a[1] + (t >> 64); r.a[1] = t; r.a[2] = x.a[2] + y.a[2] + (u64)(t >> 64); return r;
}
static inline fe add(fe x, fe y) { fe r = raw_add(x, y); return geq(r, QQ) ? raw_sub(r, QQ) : r; }
static inline fe sub(fe x, fe y) { return geq(x, y) ? raw_sub(x, y) : raw_sub(raw_add(x, QQ), y); }
static inline fe mul(fe x, fe y) {
    u64 r[5]; u128 t = (u128)x.a[0] * y.a[0], c; r[0] = t;
    u128 p = (u128)x.a[0] * y.a[1], s = (u128)x.a[1] * y.a[0];
    c = (t >> 64) + (u64)p + (u64)s; r[1] = c;
    u128 m = (u128)x.a[1] * y.a[1], e = (u128)x.a[0] * y.a[2] + (u128)x.a[2] * y.a[0];
    c = (c >> 64) + (p >> 64) + (s >> 64) + (u64)m + (u64)e; r[2] = c;
    c = (c >> 64) + (m >> 64) + (e >> 64) + (u128)x.a[1] * y.a[2] + (u128)x.a[2] * y.a[1]; r[3] = c;
    r[4] = (u64)(c >> 64) + x.a[2] * y.a[2];
    u64 h0 = r[2] >> 4 | r[3] << 60, h1 = r[3] >> 4 | r[4] << 60, h2 = r[4] >> 4;
    fe o; c = (u128)h0 * 10239 + r[0]; o.a[0] = c; c = (c >> 64) + (u128)h1 * 10239 + r[1]; o.a[1] = c; o.a[2] = (u64)(c >> 64) + h2 * 10239 + (r[2] & 15);
    fe k = {{(o.a[2] >> 4) * 10239, 0, 0}}; o.a[2] &= 15; o = raw_add(o, k);
    return geq(o, QQ) ? raw_sub(o, QQ) : o;
}
static inline fe of(i128 x) { u128 m = x < 0 ? -(u128)x : (u128)x; fe r = {{(u64)m, (u64)(m >> 64), 0}}; return x < 0 ? raw_sub(QQ, r) : r; }

void v_add(const fe *x, const fe *y, fe *o, long n) { for (long i = 0; i < n; i++) o[i] = add(x[i], y[i]); }
void v_sub(const fe *x, const fe *y, fe *o, long n) { for (long i = 0; i < n; i++) o[i] = sub(x[i], y[i]); }
void v_mul(const fe *x, const fe *y, fe *o, long n) { for (long i = 0; i < n; i++) o[i] = mul(x[i], y[i]); muls += n; }
void v_axpy(const fe *c, const fe *x, fe *o, long n) { for (long i = 0; i < n; i++) o[i] = add(o[i], mul(*c, x[i])); muls += n; }
void v_fma(const fe *x, const fe *y, fe *o, long n) { for (long i = 0; i < n; i++) o[i] = add(o[i], mul(x[i], y[i])); muls += n; }
void v_dot(const fe *x, const fe *y, fe *o, long n) { fe s = ZERO; for (long i = 0; i < n; i++) s = add(s, mul(x[i], y[i])); *o = s; muls += n; }
void v_of(const i128 *x, fe *o, long n) { for (long i = 0; i < n; i++) o[i] = of(x[i]); }
void v_of64(const int64_t *x, fe *o, long n) { for (long i = 0; i < n; i++) o[i] = of(x[i]); }
void w_add(const i128 *x, const i128 *y, i128 *o, long n) { for (long i = 0; i < n; i++) o[i] = x[i] + y[i]; }
void w_sub(const i128 *x, const i128 *y, i128 *o, long n) { for (long i = 0; i < n; i++) o[i] = x[i] - y[i]; }
void w_float(const i128 *x, double *o, long n) { for (long i = 0; i < n; i++) o[i] = (double)x[i]; }

/* The quotient by 2^c, for 64 <= c < 128. */
void v_cut(const fe *x, int c, i128 *o, long n) { for (long i = 0; i < n; i++) o[i] = (i128)((((u128)x[i].a[2] << 64) | x[i].a[1]) >> (c - 64)); }
/* A sum of count cut values, as read. */
void v_read(const i128 *x, int c, int count, fe *o, long n) {
    fe s = of((i128)1 << (c - 1));
    for (long i = 0; i < n; i++) o[i] = mul(of(2 * x[i] + count), s);
}
/* The centred residue, where it has under 127 bits; else the flag rises. */
int v_centre(const fe *x, i128 *o, long n) {
    int far = 0;
    for (long i = 0; i < n; i++) {
        int neg = x[i].a[2] >= 8; fe m = neg ? raw_sub(QQ, x[i]) : x[i];
        far |= m.a[2] || m.a[1] >> 63; i128 v = (i128)(((u128)m.a[1] << 64) | m.a[0]); o[i] = neg ? -v : v;
    }
    return far;
}
/* Centre, divide by 2^c and round. rest gets what is dropped, over 2^c. */
void v_round(const fe *x, int c, int64_t *o, double *rest, long n) {
    for (long i = 0; i < n; i++) {
        int neg = x[i].a[2] >= 8; fe m = neg ? raw_sub(QQ, x[i]) : x[i];
        u128 top = ((u128)m.a[2] << 64) | m.a[1]; u64 k = (u64)((top + ((u128)1 << (c - 65))) >> (c - 64));
        double d = (double)((i128)top - ((i128)k << (c - 64))) / pow(2, c - 64);
        o[i] = neg ? -(int64_t)k : (int64_t)k; rest[i] = neg ? -d : d;
    }
}

/* Cyclic transforms of length n on powers pw[i] = root^i, in natural order. */
static void cyc(fe *a, const fe *pw, int n) {
    for (int i = 1, j = 0; i < n; i++) { int b = n >> 1; for (; j & b; b >>= 1) j ^= b; j ^= b; if (i < j) { fe t = a[i]; a[i] = a[j]; a[j] = t; } }
    for (int h = 1; h < n; h <<= 1) for (int s = 0; s < n; s += 2 * h) for (int k = 0; k < h; k++) {
        fe u = a[s + k], v = mul(a[s + k + h], pw[k * (n / (2 * h))]); a[s + k] = add(u, v); a[s + k + h] = sub(u, v);
    }
}
long long transforms = 0;
/* Scale by before (if given), transform, scale by after (if given). */
void v_ntt(fe *a, long count, int n, const fe *pw, const fe *before, const fe *after) {
    for (long b = 0; b < count; b++) {
        fe *x = a + b * n;
        if (before) for (int i = 0; i < n; i++) x[i] = mul(x[i], before[i]);
        cyc(x, pw, n);
        if (after) for (int i = 0; i < n; i++) x[i] = mul(x[i], after[i]);
    }
    int lg = __builtin_ctz(n); muls += count * ((long)n / 2 * lg + n); if (n == 256) transforms += count;
}
long long products = 0;
/* o[b][i] = sum_j B[i][j] x[b][j], or with B turned, on values at the roots. */
void v_matvec(const fe *B, int r, int turned, const fe *x, fe *o, long count) {
    for (long b = 0; b < count; b++) for (int i = 0; i < r; i++) {
        fe *y = o + (b * r + i) * 256; memset(y, 0, 256 * sizeof(fe));
        for (int j = 0; j < r; j++) { const fe *m = B + (turned ? j * r + i : i * r + j) * 256, *z = x + (b * r + j) * 256; for (int k = 0; k < 256; k++) y[k] = add(y[k], mul(m[k], z[k])); }
    }
    muls += count * r * r * 256; products += count * r * r;
}
/* o[e] = <L[a_e], Y[b_e]> - <X[a_e], R[b_e]>. A null pointer leaves its term out. */
void v_pairs(const fe *L, const fe *Y, const fe *X, const fe *R, int r, const int *a, const int *b, long count, fe *o) {
    for (long e = 0; e < count; e++) {
        fe *y = o + e * 256; memset(y, 0, 256 * sizeof(fe));
        for (int j = 0; j < r; j++) {
            long u = ((long)a[e] * r + j) * 256, v = ((long)b[e] * r + j) * 256;
            if (L) for (int k = 0; k < 256; k++) y[k] = add(y[k], mul(L[u + k], Y[v + k]));
            if (X) for (int k = 0; k < 256; k++) y[k] = sub(y[k], mul(X[u + k], R[v + k]));
        }
    }
    long t = count * r * ((L != 0) + (X != 0)); muls += t * 256; products += t;
}

typedef struct { u64 s[4]; } gen;
static inline u64 rotl(u64 x, int k) { return x << k | x >> (64 - k); }
static inline u64 next(gen *g) { u64 r = rotl(g->s[1] * 5, 7) * 9, t = g->s[1] << 17; g->s[2] ^= g->s[0]; g->s[3] ^= g->s[1]; g->s[1] ^= g->s[2]; g->s[0] ^= g->s[3]; g->s[2] ^= t; g->s[3] = rotl(g->s[3], 45); return r; }
typedef struct { double cdf[311]; int top, guide[4096]; } table;
static void make(table *t, double w, int top) {
    double s = 0; t->top = top;
    for (int i = 0; i <= 2 * top; i++) t->cdf[i] = s += exp(-(double)(i - top) * (i - top) / (2 * w * w));
    for (int i = 0; i <= 2 * top; i++) t->cdf[i] /= s;
    for (int k = 0, i = 0; k < 4096; k++) { while (t->cdf[i] < k / 4096.0) i++; t->guide[k] = i; }
}
static inline int draw(const table *t, gen *g) { u64 x = next(g) >> 11; double u = x * 0x1p-53; int i = t->guide[x >> 41]; while (i < 2 * t->top && t->cdf[i] < u) i++; return i - t->top; }
long long draws = 0;
void d_chain(const u64 *seed, int m, const i128 *last, i128 *o, long n) {
    static table t; if (!t.top) make(&t, 13.2, 155);
    gen g; memcpy(g.s, seed, 32); i128 a[64] = {1, 6}; for (int i = 2; i < m; i++) a[i] = 7 * a[i - 1] - a[i - 2]; a[m] = *last;
    for (long i = 0; i < n; i++) { i128 s = 0; for (int j = 0; j <= m; j++) s += a[j] * draw(&t, &g); o[i] = s; }
    draws += n * (m + 1);
}
void d_small(const u64 *seed, int64_t *o, long n) { static table t; if (!t.top) make(&t, 4.2, 48); gen g; memcpy(g.s, seed, 32); for (long i = 0; i < n; i++) o[i] = draw(&t, &g); draws += n; }
/* o += sign times a stream of residues, by rejection. */
void d_stream(const u64 *seed, int sign, fe *o, long n) {
    gen g; memcpy(g.s, seed, 32);
    for (long i = 0; i < n; i++) { fe x; do { x.a[0] = next(&g); x.a[1] = next(&g); x.a[2] = next(&g) >> 60; } while (geq(x, QQ)); o[i] = sign > 0 ? add(o[i], x) : sub(o[i], x); }
}
void d_signs(const u64 *seed, int8_t *o, long n) { gen g; memcpy(g.s, seed, 32); for (long i = 0; i < n; i += 32) { u64 x = next(&g); for (int j = 0; j < 32 && i + j < n; j++) o[i + j] = (x >> 2 * j & 1) - (x >> (2 * j + 1) & 1); } }

/* z = Pi x on the first n of width columns, for signed integers in parts of 24 bits. */
void p_project(const int8_t *pi, long width, const i128 *x, long n, int parts, i128 *z) {
    int32_t *l = malloc(sizeof(int32_t) * 2048 * parts); memset(z, 0, 256 * sizeof(i128));
    for (long s = 0; s < n; s += 2048) {
        int c = n - s < 2048 ? n - s : 2048;
        for (int i = 0; i < c; i++) for (int p = 0; p < parts; p++) l[p * 2048 + i] = p + 1 < parts ? (int32_t)((x[s + i] >> 24 * p) & 0xffffff) : (int32_t)(x[s + i] >> 24 * p);
        for (int r = 0; r < 256; r++) for (int p = 0; p < parts; p++) {
            const int8_t *row = pi + r * width + s; const int32_t *y = l + p * 2048; int64_t t = 0;
            for (int b = 0; b < c; b += 64) { int32_t u = 0; int e = c - b < 64 ? c : b + 64; for (int i = b; i < e; i++) u += row[i] * y[i]; t += u; }
            z[r] += (i128)t * ((i128)1 << 24 * p);
        }
    }
    free(l);
}
/* g = Pi^T chi on the first n columns. */
void p_back(const int8_t *pi, long width, const fe *chi, long n, fe *g) {
    static int32_t acc[6][2048]; fe w[6]; for (int p = 0; p < 6; p++) w[p] = of((i128)1 << 22 * p);
    for (long s = 0; s < n; s += 2048) {
        int c = n - s < 2048 ? n - s : 2048; memset(acc, 0, sizeof acc);
        for (int r = 0; r < 256; r++) for (int p = 0; p < 6; p++) {
            int b = 22 * p; u128 lo = ((u128)chi[r].a[1] << 64) | chi[r].a[0]; int32_t v = (int32_t)(((lo >> b) | (b > 100 ? (u128)chi[r].a[2] << (128 - b) : 0)) & 0x3fffff);
            const int8_t *row = pi + r * width + s; for (int i = 0; i < c; i++) acc[p][i] += row[i] * v;
        }
        for (int i = 0; i < c; i++) { fe t = ZERO; for (int p = 0; p < 6; p++) t = add(t, mul(of(acc[p][i]), w[p])); g[s + i] = t; }
    }
}
/* Pi Pi^T from masks of the entries 1 and -1. */
void p_gram(const u64 *up, const u64 *down, long words, int64_t *o) {
    for (int a = 0; a < 256; a++) for (int b = 0; b <= a; b++) {
        int64_t t = 0; const u64 *p = up + a * words, *m = down + a * words, *q = up + b * words, *k = down + b * words;
        for (long i = 0; i < words; i++) t += __builtin_popcountll((p[i] & q[i]) | (m[i] & k[i])) - __builtin_popcountll((p[i] & k[i]) | (m[i] & q[i]));
        o[a * 256 + b] = o[b * 256 + a] = t;
    }
}
/* The leaf of each place: the values of all lines in 132 bits each, two to 33 bytes. */
void m_pack(const fe *v, long lines, long places, uint8_t *o) {
    long size = (lines * 33 + 1) / 2;
    for (long c = 0; c < places; c++) {
        uint8_t *y = o + c * size; memset(y, 0, size);
        for (long l = 0; l < lines; l++) {
            fe x = v[l * places + c]; uint8_t *z = y + l * 33 / 2;
            if (l & 1) { u64 w[3] = {x.a[0] << 4, x.a[1] << 4 | x.a[0] >> 60, x.a[2] << 4 | x.a[1] >> 60}; uint8_t k = z[0]; memcpy(z, w, 17); z[0] |= k; }
            else memcpy(z, x.a, 17);
        }
    }
}
long long count_of(int k) { return k == 0 ? muls : k == 1 ? products : k == 2 ? transforms : draws; }
