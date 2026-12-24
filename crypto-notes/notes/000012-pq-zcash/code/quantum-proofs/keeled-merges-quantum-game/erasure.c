// gcc -O2 erasure.c -o erasure;  ./erasure log2n log2(1/rate) erased-fraction
// Erasure extractor at size: p=15*2^27+1, counts products
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u;
typedef unsigned w;
const u P = 2013265921;
u cnt = 0;
static inline w M(u a, u b) {
    cnt++;
    return a * b % P;
}
u pw(u a, u e) {
    u r = 1;
    for (; e; e /= 2, a = a * a % P)
        if (e & 1) r = r * a % P;
    return r;
}
w *tw;
int LN, N;
void fft(w *a, int n, int inv) {
    for (int i = 1, j = 0; i < n; i++) {
        int b = n >> 1;
        for (; j & b; b >>= 1) j ^= b;
        j ^= b;
        if (i < j) {
            w t = a[i];
            a[i] = a[j];
            a[j] = t;
        }
    }
    for (int l = 2; l <= n; l *= 2) {
        int s = N / l;
        for (int i = 0; i < n; i += l)
            for (int j = 0; j < l / 2; j++) {
                u x = a[i + j], y = M(a[i + j + l / 2], tw[j * s]);
                a[i + j] = (x + y) % P;
                a[i + j + l / 2] = (x + P - y) % P;
            }
    }
    if (inv) {
        u ni = pw(n, P - 2);
        for (int i = 1; i < n / 2; i++) {
            w t = a[i];
            a[i] = a[n - i];
            a[n - i] = t;
        }
        for (int i = 0; i < n; i++) a[i] = M(a[i], ni);
    }
}
w *tree(w *r, int c) {
    w *o = calloc(c + 1, 4);
    if (c <= 8) {
        o[0] = 1;
        for (int i = 0; i < c; i++) {
            for (int j = i + 1; j > 0; j--) o[j] = (o[j - 1] + P - M(o[j], r[i])) % P;
            o[0] = (P - M(o[0], r[i])) % P;
        }
        return o;
    }
    int h = c / 2, n = 1;
    while (n < c + 1) n *= 2;
    w *a = tree(r, h), *b = tree(r + h, c - h), *A = calloc(n, 4), *B = calloc(n, 4);
    memcpy(A, a, 4 * (h + 1));
    memcpy(B, b, 4 * (c - h + 1));
    fft(A, n, 0);
    fft(B, n, 0);
    for (int i = 0; i < n; i++) A[i] = M(A[i], B[i]);
    fft(A, n, 1);
    memcpy(o, A, 4 * (c + 1));
    free(a);
    free(b);
    free(A);
    free(B);
    return o;
}
int main(int c, char **v) {
    LN = atoi(v[1]);
    N = 1 << LN;
    int m = 16, k = N >> atoi(v[2]);
    double er = atof(v[3]);
    tw = malloc(4 * N);
    u g = pw(31, (P - 1) >> LN);
    tw[0] = 1;
    for (int i = 1; i < N; i++) tw[i] = tw[i - 1] * g % P;
    w *Ms = malloc(4L * m * k), *f = calloc((long)m * N, 4);
    for (long i = 0; i < (long)m * k; i++) Ms[i] = random() % P;
    for (int r = 0; r < m; r++) {
        memcpy(f + (long)r * N, Ms + (long)r * k, 4 * k);
        fft(f + (long)r * N, N, 0);
    }
    u ce = cnt;
    w *R = malloc(4 * N);
    int e = 0;
    for (int j = 0; j < N; j++)
        if (random() < er * 2147483647.0) {
            R[e++] = tw[j];
            for (int r = 0; r < m; r++) f[(long)r * N + j] = random() % P;
        }
    cnt = 0;
    w *z = tree(R, e);
    u cz = cnt;
    w *zl = calloc(N, 4), *zc = calloc(N, 4), *gp = malloc(4 * N), *gi = malloc(4 * N), *pre = malloc(4 * N);
    gp[0] = gi[0] = 1;
    u i31 = pw(31, P - 2);
    for (int i = 1; i < N; i++) {
        gp[i] = M(gp[i - 1], 31);
        gi[i] = M(gi[i - 1], i31);
    }
    memcpy(zl, z, 4 * (e + 1));
    for (int i = 0; i <= e; i++) zc[i] = M(z[i], gp[i]);
    fft(zl, N, 0);
    fft(zc, N, 0);
    u a = 1;
    for (int i = 0; i < N; i++) {
        pre[i] = a;
        a = M(a, zc[i]);
    }
    a = pw(a, P - 2);
    for (int i = N - 1; i >= 0; i--) {
        w t = zc[i];
        zc[i] = M(a, pre[i]);
        a = M(a, t);
    }
    long bad = 0;
    for (int r = 0; r < m; r++) {
        w *x = f + (long)r * N;
        for (int i = 0; i < N; i++) x[i] = M(x[i], zl[i]);
        fft(x, N, 1);
        for (int i = 0; i < N; i++) x[i] = M(x[i], gp[i]);
        fft(x, N, 0);
        for (int i = 0; i < N; i++) x[i] = M(x[i], zc[i]);
        fft(x, N, 1);
        for (int i = 0; i < k; i++) bad += M(x[i], gi[i]) != Ms[(long)r * k + i];
    }
    printf("lgn %d rate 1/%d erased %.3f wrong %ld prod/sym enc %.1f dec %.1f (Z %.1f = %.1f FFT)\n", LN, N / k,
           e / (double)N, bad, ce / 16. / N, cnt / 16. / N, cz / 16. / N, cz / (N * LN / 2.));
}
