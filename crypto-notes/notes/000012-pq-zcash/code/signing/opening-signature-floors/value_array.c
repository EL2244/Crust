/* cc -O2 -shared -fPIC -o value_array.so value_array.c -lm */
/* Tuner for the weights and exponents of the value array used by union_floors.py. */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#define MG 4000
static int G;
static double gr[MG], P[32][MG], W[80][MG], K[82];
static double wa(double i, double a) { return (log2(a * exp2(-i) + (1 - a)) + i) / a - (1 - a) * i / a; }
static void grid(double st, double sig) {
    G = 0;
    double x = 0;
    while (x < sig) {
        gr[G++] = x;
        x += x < 14 ? st : (x < 40 ? .5 : 8);
    }
    gr[G++] = sig;
    for (int j = 0; j < 32; j++)
        for (int t = 0; t + 1 < G; t++) P[j][t] = exp2(-fmin(1000, j * gr[t + 1]));
}
static void setW(int i, double a) {
    for (int t = 0; t + 1 < G; t++) {
        double w = wa(gr[t], a);
        W[i][t] = w > 0 ? w : 0;
    }
}
static double dp(int q, int m, double *z, double *a, double sig, double Lam, double ab) {
    double v[32], n[32];
    for (int j = 0; j <= q; j++) v[j] = z[m] * exp2(-fmin(1000, j * sig));
    for (int i = m - 1; i >= 0; i--) {
        n[0] = v[0] + z[i];
        for (int j = 1; j <= q; j++) {
            double f = log2(v[j - 1]) + Lam + log2(m * q) + ab;
            if (f < 0) f = 0;
            double A = K[i] + f / a[i], c = j / A, d = v[j - 1] - v[j], b = 1e9;
            for (int t = 0; t + 1 < G; t++) {
                double p = c * W[i][t];
                if (p > 1) p = 1;
                double u = z[i] * P[j][t] + p * d;
                if (u < b) b = u;
                if (p * d > b) break;
            }
            n[j] = v[j] + b;
        }
        memcpy(v, n, sizeof v);
    }
    return -log2(v[q]);
}
/* survival of sum z_i Exp_i, i<m, by RK4; the last phase stops uniformly */
static double xof(int m, double *z, double tau) {
    double mn = 1;
    for (int i = 0; i < m; i++)
        if (z[i] < mn) mn = z[i];
    double h = fmin(.002, mn / 2);
    int n = (int)(3.0 / h);
    if (n > 19000) return 99;
    static double S[20001], C[20001];
    double y[82] = {0}, k1[82], k2[82], k3[82], k4[82], u[82];
    y[0] = 1;
    S[0] = 1;
    C[0] = 0;
#define F(o, s) \
    for (int i = 0; i < m; i++) o[i] = -s[i] / z[i] + (i ? s[i - 1] / z[i - 1] : 0);
    for (int t = 1; t <= n; t++) {
        F(k1, y) for (int i = 0; i < m; i++) u[i] = y[i] + h / 2 * k1[i];
        F(k2, u) for (int i = 0; i < m; i++) u[i] = y[i] + h / 2 * k2[i];
        F(k3, u) for (int i = 0; i < m; i++) u[i] = y[i] + h * k3[i];
        F(k4, u)
        double s = 0;
        for (int i = 0; i < m; i++) {
            y[i] += h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]);
            s += y[i];
        }
        S[t] = s;
        C[t] = C[t - 1] + h * S[t - 1];
        double x = t * h, lo = x - z[m], I;
        if (lo < 0)
            I = C[t] - lo;
        else
            I = C[t] - C[(int)(lo / h)];
        if (I / z[m] <= tau) return x;
    }
    return 99;
}
static void nz(int m, double *y, double *z) {
    double s = 0;
    for (int i = 0; i <= m; i++) s += z[i] = exp(y[i]);
    for (int i = 0; i <= m; i++) z[i] /= s;
}
void opt(int q, int m, double l, double bp, double sig, double Lam, double tau, double ab, double *out) {
    K[0] = l;
    for (int i = 0; i < m; i++) K[i + 1] = K[i] + bp - log2(1 - 1. / 256) + fmin(0, log2(sig / K[i]));
    double y[82], z[82], a[82];
    grid(.05, sig);
    for (int i = 0; i < m; i++) {
        y[i] = 0;
        a[i] = .25;
        setW(i, a[i]);
    }
    y[m] = log(m * 1.2);
    nz(m, y, z);
    double lx = log2(xof(m, z, tau)), best = dp(q, m, z, a, sig, Lam, ab) + lx;
    double st[] = {.5, .5, .25, .12};
    for (int it = 0; it < 4; it++) {
        for (int i = 0; i < m; i++)
            for (int s = -1; s <= 1; s += 2) {
                double o = a[i];
                a[i] = fmin(.9, o * exp(s * st[it] * .7));
                setW(i, a[i]);
                double r = dp(q, m, z, a, sig, Lam, ab) + lx;
                if (r < best) {
                    best = r;
                    break;
                }
                a[i] = o;
                setW(i, o);
            }
        for (int i = m; i >= 0; i--)
            for (int s = -1; s <= 1; s += 2) {
                double o = y[i];
                y[i] += s * st[it];
                nz(m, y, z);
                double l2 = log2(xof(m, z, tau)), r = dp(q, m, z, a, sig, Lam, ab) + l2;
                if (r < best) {
                    best = r;
                    lx = l2;
                    break;
                }
                y[i] = o;
                nz(m, y, z);
            }
    }
    grid(.005, sig);
    for (int i = 0; i < m; i++) setW(i, a[i]);
    nz(m, y, z);
    out[0] = dp(q, m, z, a, sig, Lam, ab);
    out[1] = xof(m, z, tau);
    out[2] = K[m];
    for (int i = 0; i <= m; i++) out[3 + i] = z[i];
    for (int i = 0; i < m; i++) out[90 + i] = a[i];
}
