// gcc -O3 -o anneal anneal.c -lm
// usage: [QU=1] ./anneal b log2(n) L log2(Nmax) tagcap l steps log2(T) taumin q...
// QU: quantum bound; elements have 256 bits; l: digest-input bits less the slack (61, quantum 60)
// example: ./anneal 768 13 263 14 0.75 707 60000 128 8 63
// annealing over (N_j,tau_j); the objective approximates the bounds that classical.py and quantum.py evaluate
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define NM 104
#define NN 20
#define G (NM * NN)
#define NI 110
int TA[] = {3,  4,  5,  6,  7,  8,  9,  10, 11,  12,  14,  16,  18,  20, 24,
            28, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160, 192, 256};
#define NT 29
float *T1, *T2, *W1, *W2;
double MU[NM], NU[NN], NS[NI];
int ni;
double lc(double n, double k) { return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2); }
double b, k, L, l, tagcap, sq;
int tmin = 0;
int quant = 0;
void tab() {
    for (int i = 0; i < ni; i++)
        for (int t = 0; t < NT; t++) {
            double N = NS[i], tau = TA[t], p = pow(2, -tau);
            float *o1 = T1 + ((long)i * NT + t) * G, *o2 = T2 + ((long)i * NT + t) * G,
                  *w1 = W1 + ((long)i * NT + t) * G, *w2 = W2 + ((long)i * NT + t) * G;
            double nm1 = log2(N + 1);
            if (quant) { // operator bound: x^a, y^m, n(x,y)=norm of 2x2 block, sin^2=2p-p^2
#define XG 90
                static double lx[XG], ly[XG], Ln[XG][XG], Hh[NN][XG];
                double s2 = 2 * p - p * p, c2 = 1 - s2, cs = sqrt(s2 * c2);
                for (int a = 0; a < XG; a++) {
                    lx[a] = a ? pow(2, -22 + a * .33) : 0;
                    ly[a] = lx[a];
                }
                for (int a = 0; a < XG; a++)
                    for (int c = 0; c < XG; c++) {
                        long double X = expm1l(lx[a] * logl(2)), y = exp2l(-ly[c]);
                        long double m11 = (1 + X * c2) * y, m12 = X * cs, m21 = X * cs * y, m22 = 1 + X * s2,
                                    A = m11 * m11 + m21 * m21, D = m12 * m12 + m22 * m22, B = m11 * m12 + m21 * m22;
                        long double l2 = (A + D + sqrtl((A - D) * (A - D) + 4 * B * B)) / 2;
                        double v = .5 * log2l(l2);
                        v = fmax(v, fmax(0, lx[a] - ly[c]));
                        Ln[a][c] = v;
                    }
                for (int n = 0; n < NN; n++) {
                    double Aa[XG];
                    for (int a = 0; a < XG; a++) {
                        double w = 2 * NU[n] * lx[a], aa = w > 0 ? 1.442695 / w : N;
                        aa = fmin(N, fmax(1, aa));
                        Aa[a] = -log2(aa / N) + w * aa;
                    }
                    for (int c = 0; c < XG; c++) {
                        double m = -1e30;
                        for (int a = 0; a < XG; a++) {
                            double v = Aa[a] - 2 * NU[n] * N * Ln[a][c];
                            if (v > m) m = v;
                        }
                        Hh[n][c] = m;
                    }
                }
                double cost = b - sq;
                for (int u = 0; u < NM; u++)
                    for (int n = 0; n < NN; n++) {
                        double b1 = -1e30, b2 = -1e30, u1 = 0, u2 = 0;
                        for (int c = 0; c < XG; c++) {
                            double w = 2 * NU[n] * ly[c];
                            double v = Hh[n][c] - MU[u] * (N * tau + nm1) + fmin(0, N * (MU[u] * (cost + tau) - w));
                            if (v - .05 * w > b1 - .05 * u1) {
                                b1 = v;
                                u1 = w;
                            }
                            double z = w / MU[u] - tau;
                            v = Hh[n][c] - MU[u] * (nm1 + N * (tau + (z > 40 ? z : log2(1 + pow(2, z)))));
                            if (v - .05 * w > b2 - .05 * u2) {
                                b2 = v;
                                u2 = w;
                            }
                        }
                        o1[u * NN + n] = b1;
                        o2[u * NN + n] = b2;
                        w1[u * NN + n] = u1;
                        w2[u * NN + n] = u2;
                    }
                continue;
            }
            static double ms[700];
            int nm = 0;
            for (double m = 0; m < N;) {
                ms[nm++] = m;
                double s = fmax(1, floor(fmin(m, N - m) * .06));
                m += s;
            }
            ms[nm++] = N;
            static double g[700][NN];
            for (int a = 0; a < nm; a++) {
                double m = ms[a], R = N - m; // g=-nu log E[((m+Bin(R,p))/N)^(1/nu)]
                for (int n = 0; n < NN; n++) {
                    double th = 1 / NU[n], best;
                    if (R <= 48) {
                        long double z = 0;
                        for (int e = 0; e <= R; e++) {
                            if (m + e == 0) continue;
                            z += exp2l(th * log2((m + e) / N) + lc(R, e) - e * tau + (R - e) * log2(1 - p));
                        }
                        best = log2l(z);
                    } else {
                        best = 0;
                        for (double ls = -14; ls < 8; ls += .25) {
                            double s = pow(2, ls), aa = fmin(N, fmax(fmax(m, 1), th / s)); // (a/N)^th<=C e^{sa}
                            double v = th * log(aa / N) - s * (aa - m) + R * log1p(p * expm1(s));
                            v /= log(2);
                            if (v < best) best = v;
                        }
                    }
                    g[a][n] = -NU[n] * best;
                }
            }
            for (int x = 0; x < G; x++) o1[x] = o2[x] = 1e9;
            for (int a = 0; a < nm; a++) {
                double ml = a ? ms[a - 1] + 1 : 0; // pay for ml, get m
                double s = ml > 3 ? sq + 1.44 - log2(ml) : sq;
                double cost = b - s;
                double c1 = ml * cost - (N - ml) * tau - nm1, c2 = -fmin(N * tau, (N - ml) * tau + lc(N, ml)) - nm1;
                for (int u = 0; u < NM; u++)
                    for (int n = 0; n < NN; n++) {
                        float w = g[a][n] + MU[u] * c1;
                        if (w < o1[u * NN + n]) o1[u * NN + n] = w;
                        w = g[a][n] + MU[u] * c2;
                        if (w < o2[u * NN + n]) o2[u * NN + n] = w;
                    }
            }
        }
}
float S0[G], KK[G];
double sc(int q, int *I, int *Tt, double beta, double *mn, double *v) {
    float S[G], Wm[G];
    memcpy(S, S0, sizeof S);
    memset(Wm, 0, sizeof Wm);
    double tg = 0;
    for (int j = 0; j < q; j++) {
        float *a = T1 + ((long)I[j] * NT + Tt[j]) * G, *c = T2 + ((long)I[j] * NT + Tt[j]) * G,
              *a1 = W1 + ((long)I[j] * NT + Tt[j]) * G, *c1 = W2 + ((long)I[j] * NT + Tt[j]) * G;
        float m = -1e30;
        for (int x = 0; x < G; x++) {
            float w = S[x] + c[x] - (Wm[x] > c1[x] ? Wm[x] : c1[x]);
            m = w > m ? w : m;
            S[x] += a[x];
            Wm[x] = Wm[x] > a1[x] ? Wm[x] : a1[x];
        }
        v[j] = m;
        tg += NS[I[j]] * TA[Tt[j]];
    }
    float m = -1e30;
    for (int x = 0; x < G; x++) {
        float w = S[x] - KK[x] - Wm[x];
        m = w > m ? w : m;
    }
    v[q] = m;
    double mm = 1e30;
    for (int j = 0; j <= q; j++)
        if (v[j] < mm) mm = v[j];
    double z = 0;
    for (int j = 0; j <= q; j++) z += exp(-beta * (v[j] - mm));
    double pen = fmax(0, tg / k - tagcap) * 300;
    *mn = mm - pen;
    return mm - log(z) / beta - pen;
}
int main(int c, char **v) {
    b = atof(v[1]);
    double logn = atof(v[2]);
    L = atof(v[3]);
    double lmax = atof(v[4]);
    tagcap = atof(v[5]);
    l = atof(v[6]);
    int it = atoi(v[7]);
    sq = atof(v[8]);
    tmin = atoi(v[9]);
    if (getenv("QU")) quant = 1;
    k = 256 * pow(2, logn);
    double top = log2(k) + 5;
    for (int u = 0; u < NM; u++) MU[u] = pow(2, -top * (NM - 1 - u) / (NM - 1));
    for (int n = 0; n < NN; n++) NU[n] = pow(2, -(NN - n) * .45);
    ni = 0;
    for (double x = 0; x <= lmax && ni < NI; x += (logn > 15 ? .34 : .2)) {
        double N = round(pow(2, x));
        if (ni && N == NS[ni - 1]) continue;
        NS[ni++] = N;
    }
    T1 = malloc(4L * ni * NT * G);
    T2 = malloc(4L * ni * NT * G);
    W1 = calloc(4L * ni * NT, G);
    W2 = calloc(4L * ni * NT, G);
    tab();
    for (int u = 0; u < NM; u++)
        for (int n = 0; n < NN; n++) {
            S0[u * NN + n] = MU[u] * l - NU[n] * L;
            KK[u * NN + n] = MU[u] * k;
        }
    int t0 = 0;
    while (TA[t0] < tmin) t0++;
    for (int z = 10; z < c; z++) {
        int q = atoi(v[z]);
        int I[400], Tt[400], J[400], U[400], BI[400], BT[400];
        double vv[401], mn, best = -1e9;
        srand(q);
        double x0 = l > 2000 ? log2(l / 300) : 0, x1 = fmin(lmax, log2(k / b * 2));
        for (int j = 0; j < q; j++) {
            double x = x0 + (x1 - x0) * fmin(1, fmax(0, (j - q * .1) / (q * .75)));
            int i = 0;
            while (i < ni - 1 && log2(NS[i]) < x) i++;
            I[j] = i;
            double tt = fmax(9, 200 / pow(2, x));
            int t = t0;
            while (t < NT - 1 && TA[t] < tt) t++;
            Tt[j] = t;
        }
        double bs[] = {.1, .2, .4, .8, 1.6, 4};
        for (int ph = 0; ph < 6; ph++) {
            double cur = sc(q, I, Tt, bs[ph], &mn, vv);
            for (int s = 0; s < it / 6; s++) {
                memcpy(J, I, sizeof I);
                memcpy(U, Tt, sizeof I);
                int j = rand() % q, ws[] = {1, 1, 1, 2, 3, 5, 9, q}, w = ws[rand() % 8], d = rand() % 2 ? 1 : -1,
                    ty = rand() % 12;
                if (ty == 10) {
                    int a = rand() % q, bb = rand() % q;
                    if (a < bb) {
                        for (int y = a; y < bb; y++) {
                            J[y] = I[y + 1];
                            U[y] = Tt[y + 1];
                        }
                    } else {
                        for (int y = a; y > bb; y--) {
                            J[y] = I[y - 1];
                            U[y] = Tt[y - 1];
                        }
                    }
                } else if (ty == 11) {
                    int a = rand() % q;
                    J[j] += d;
                    J[a] -= d;
                } else
                    for (int y = j; y < q && y < j + w; y++) {
                        if (ty < 5)
                            J[y] += d;
                        else if (ty < 7)
                            U[y] += d;
                        else {
                            U[y] += d;
                            J[y] -= d;
                        }
                    }
                for (int y = 0; y < q; y++) {
                    if (J[y] < 0) J[y] = 0;
                    if (J[y] >= ni) J[y] = ni - 1;
                    if (U[y] < t0) U[y] = t0;
                    if (U[y] >= NT) U[y] = NT - 1;
                }
                double n = sc(q, J, U, bs[ph], &mn, vv);
                double tmp = .05 / (1 + ph * ph);
                if (n >= cur || exp((n - cur) / tmp) > rand() / (double)RAND_MAX) {
                    cur = n;
                    memcpy(I, J, sizeof I);
                    memcpy(Tt, U, sizeof I);
                }
                if (mn > best) {
                    best = mn;
                    memcpy(BI, J, sizeof I);
                    memcpy(BT, U, sizeof I);
                }
            }
        }
        double N = 0, tg = 0;
        for (int j = 0; j < q; j++) {
            N += NS[BI[j]];
            tg += NS[BI[j]] * TA[BT[j]];
        }
        printf("b %g logn %g L %g l %g q %d bits %.1f N %.0f B %.1f tags/k %.2f :", b, logn, L, l, q, best, N,
               N * b / k, tg / k);
        for (int j = 0; j < q; j++) printf(" %.0fx%d", NS[BI[j]], TA[BT[j]]);
        printf("\n");
        fflush(stdout);
    }
}
