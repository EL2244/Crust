// gcc -O2 quantum_bits.c -lm -o quantum_bits ; ./quantum_bits a|b none|lift|piles [lg groups, proofs a block, load
// factor, zero bits fewer]
// A second computation of the figures of ../quantum_bits.py, from the same formulas and round errors (sources and
// output format are given there). It optimizes by random search, and has its own minor terms and loads.
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef double D;
static D P(D x) { return exp2(x); }
static D mn(D a, D b) { return a < b ? a : b; }
static D mx(D a, D b) { return a > b ? a : b; }
typedef struct {
    D lN, d, om, n1, rp, w, na;
} O;
typedef struct {
    int r;
    D e[13], b[13], t, l, lb, l0, l1, sk;
} S;
static D col(D t, D s, int r) {
    if (r == 'D') t *= 2;
    D lt = 3 * log2(t + 2);
    return r == 'M' || r == 'D' ? P(mn(50, lt + log2(1.34 * (P(-s) + P(-512))))) : P(mn(50, lt + log2(4. / 3) - s));
}
// M: short form
static D clp(D a, D b, D s, int r) {
    D be, u;
    if (r == 'R') return P(mn(50, 1.5 * log2(a + b) - s / 2));
    if (r == 'D') a = b = 2 * (a + b);
    if (r == 'Y')
        be = sqrt(col(a, s, 'Y') + 2 * P(-s)), u = 3.03 * (b + 1) * P(-s / 2);
    else
        be = sqrt(col(a, s, 'M')), u = 1.74 * (b + 1) * sqrt(P(-s) + (a + b + 1) * P(-512));
    return be * be + 6 * be * u + 3 * u * u;
}
static D X3, LM = 1, L1, X2 = 2, NA = 16; // X2, X3: finders; LM: load factor; NA: approvals searched
#define ENV                                                                                                     \
    D q = P(x), N = P(o->lN), T = 8 * (q + LM * N * P(26) + P(40) + (X3 ? P(44) : 0)), Tp = T + 8 * LM * P(70), \
      Q = q + LM * N * P(22.5), tK = 8 * M_PI / 2 * P(128) + 5 * Tp;
static D lv(D y, D t, D s, int r) {
    D v = 9e9;
    for (D m = 1; m < 300; m *= 2) {
        D b = (4 * m * m - 1) / 3 / y;
        if (b <= .25) v = mn(v, col((2 * m - 1) * t, s, r) / (b * (1 - 1.1 * b)));
    }
    return v;
}
static D rest(D x, O *o, int r) {
    ENV D l3 = 3 * log2(Q), k = (2 * q + sqrt(LM * N * P(22.5))) * P(-66.5) + 8 * sqrt(P(l3 + o->n1 - 256));
    return k * k + 29 * P(l3 - o->rp) + 4 * Q * P(-256) + col(Tp, 255, r) + X3 * lv(N, tK, 8 * o->om, r) +
           (X3 ? col(Tp, 496, r) : 0) + lv(4 * N, X2 * tK, 8 * o->om, r) + lv(16 * N, 2 * tK, 512, r) +
           mn(lv(N * N / 2, 2 * tK, 512, r), lv(4 * sqrt(N), 2.5 * sqrt(N) * tK, 512, r));
}
static D MAIN; // rt 0 key, 1 read, 2 approvals
static D eng(D x, O *o, S *s, int r, int rt, D *p, D M) {
    ENV D X = P(p[0]), l = p[1], e = p[2], de = p[3], z = p[4], J = round(p[5]), ld = p[6], C = round(p[7]), lb = p[8],
          j = round(p[9]);
    if (l <= 0 || e <= 0 || de <= 0 || z <= 0 || J < 2 || C < 1 || j < 1 || p[0] < 40 || ld < 1 || lb > -2 ||
        1 + e / l > 4)
        return 9e9;
    D g[13], eb = 0, tm = 9, tM = 0, xb = 0, gm = 0, sd = 0, sl = 0;
    for (int i = 0; i < s->r; i++) {
        D v = P(-s->e[i]), a = sqrt(v) + sqrt((1 + l) / X);
        g[i] = 1 + sqrt(X * v / (1 + l));
        eb = mx(eb, P(-s->b[i]) * (a * a + (rt == 1 && i == s->r - 2) / X));
        xb = mx(xb, sqrt(X * v * (1 + l)));
        gm = mx(gm, g[i]);
        sd += g[i];
        sl += g[i] * (s->l0 * (i + 1) + s->l1 + (rt < 2 && i == 0 ? L1 : 0));
    }
    for (int i = 0; i < s->r; i++) {
        D t = P(s->b[i]) * eb / g[i];
        tm = mn(tm, t);
        tM = mx(tM, t);
    }
    xb += X + 4 + (rt == 1);
    D z1 = s->t * pow(1.63, -J), e1 = e + P(-10), e2 = e1 + de, z0 = 1 - e2 - z1 - z - P(-9),
      L = mx(s->l, z * 1000 * pow(1.63, J) / 2.25 / J);
    if (z0 <= 0 || tM > P(-20)) return 9e9;
    D dl = P(-ld), n = log(36 / dl) * sqrt(xb) / (sqrt(e2) - sqrt(e1)) + 16, tx = 2 * T * sqrt(xb),
      tF = (3.55 * J * J * L / z + 4096 * (J + 2)) * tx, tC = (9 * n / 8 + 4) * T, lp = 1 + e / l,
      K0 = 1.25 / sqrt(tm) + 3, N0 = rt == 2 ? NA : N, kj = rt == 2 ? 1 - pow(.75, j) : 1;
    D la = 2 * q + sqrt(LM * N * (6 * P(18) + P(20) + P(16)) + 10 * N), m0 = 1.002 * 1.0274 * la * la * eb / e / kj,
      res = 1.0274 * 64 * P(3 * log2(Q) - o->w) * gm, a = 2 * Tp, b = (2 * K0 + 2) * T,
      ent = N0 * (sd * clp(a, b, 8 * o->d, r) + sl * clp(a, b, 512, r));
    D y = N0 * (rt == 1 ? lp : 1),
      m = mx(1, rt == 2 ? round(sqrt((3 * P(lb) * y + 1) / 4)) : floor(sqrt((3 * P(lb) * y + 1) / 4)));
    y = mx(y, 4 * (4 * m * m - 1) / 3);
    D bb = (4 * m * m - 1) / 3 / y, W = -expm1(C * log1p(-bb * (1 - 1.1 * bb))), t2 = 12.7 * J * L * tx / z,
      f = 1.63 * J * s->lb, T2, ph;
    if (rt == 1)
        T2 = 2 * C * m * (tC + 2 * Tp) + tF,
        ph = (f * clp(T2, t2, 512, r) + col(T2 + Tp, 512, r) + C * bb * y * dl) / (1 - dl) / z0 / W;
    else if (!rt)
        T2 = 2 * C * m * s->sk * tK + tC + tF,
        ph = lp * (f * clp(T2, t2, 512, r) + 4 * col(T2 + tK, 512, r) + dl) / (1 - dl) / z0 / W;
    else
        T2 = 2 * C * m * (j * 4 * 8 * M_PI / 2 * P(128) + 5 * Tp) + tC + tF,
        ph = lp * (f * clp(T2, t2, 512, r) + col(T2 + Tp, 512, r) + P(30 - 119) + dl) / (1 - dl) / z0 / W;
    MAIN = m0;
    return mx(m0, M) + (1.002 * (res + ent) / e + ph) / kj;
}
static D ga() {
    D u = 0;
    for (int i = 0; i < 4; i++) u += drand48();
    return (u - 2) * 1.73;
}
static D opt(D x, O *o, S *s, int r, int rt, D M) {
    static D st[3][5] = {{1, .8, .04, .06, 19}, {.4, .55, .05, .25, 16}, {.5, .3, .1, .3, 14}},
             sc[] = {1, .5, .25, .1, .05, .25, .05, .02};
    D B = 9e99, bp[10];
    srand48(1);
    for (int k = 0; k < 3; k++) {
        D v = 9e99, p[10];
        for (D lx = 44; lx < 136; lx += 4)
            for (D lb = -2; lb > (rt == 1 ? -3 : rt ? -15 : -40); lb -= (rt == 2 ? 4 : 12))
                for (D C = 1; C < 12; C += 4) {
                    D u[10] = {lx, st[k][0], st[k][1], st[k][2], st[k][3], st[k][4], 80, C, lb, 12},
                      w = eng(x, o, s, r, rt, u, M);
                    if (w < v) v = w, memcpy(p, u, 80);
                }
        for (int c = 0; c < 8; c++)
            for (int it = 0; it < 500; it++) {
                D u[10];
                memcpy(u, p, 80);
                int i = lrand48() % 10;
                if (i == 0 || i == 6 || i == 8)
                    u[i] += ga() * 4 * sc[c];
                else if (i == 5 || i == 7 || i == 9)
                    u[i] += (lrand48() & 1 ? 1 : -1) * (1 + lrand48() % 3);
                else {
                    u[i] *= exp(ga() * .5 * sc[c]);
                    int h = 2 + lrand48() % 3;
                    if (drand48() < .4 && h != i && i != 1) u[h] -= u[i] - p[i];
                }
                u[8] = mn(u[8], -2);
                D w = eng(x, o, s, r, rt, u, M);
                if (w < v) v = w, memcpy(p, u, 80);
            }
        if (v < B) B = v, memcpy(bp, p, 80);
    }
    eng(x, o, s, r, rt, bp, M);
    return B;
}
static D lf(D x, O *o, S *s, int r, D M) {
    D a = opt(x, o, s, r, 0, M), ma = MAIN;
    D b = opt(x, o, s, r, 1, M);
    if (a < b) {
        MAIN = ma;
        return a;
    }
    return b;
}
static D tot(D x, O *o, S *s, S *A, int r) {
    D v = rest(x, o, r);
    if (v > 1) return v;
    D vl = lf(x, o, s, r, 0), ml = MAIN;
    if (!A) return v + vl;
    ENV D t = T * (1 + (r == 'D')), pf = 4 * t * t * P(-256), na = P(o->na), U = P(30);
    D hop = 4 * Q * Q * (64 * U * P(-256) + t * P(-290)) + 29 * P(3 * log2(Q) - 320) +
            2 * sqrt(3 * na) * (sqrt(3 * P(11 - 240) * t + pf) + P(7) * sqrt(t) * P(-160)) + pf * (na * 1025 + U) +
            U * P(-119) + 3 * col(Tp, 8 * o->d, r) + t * t * P(-250) + 128 * P(3 * log2(Q) - o->w);
    D va = opt(x, o, A, r, 2, 0), ma = MAIN, M = mx(ml, ma), u = vl + va - mn(ml, ma),
      w = (ml < M ? lf(x, o, s, r, M) : vl) + (ma < M ? opt(x, o, A, r, 2, M) : va) - M;
    (void)tK;
    return v + hop + mn(u, w);
}
static void row(char *nm, O o, S s, S *A) {
    printf("%s:", nm);
    D tg[] = {.5, P(-10), P(-20), 0};
    for (int k = 0; k < 4; k++) {
        for (char *r = "RYMD"; *r; r++) {
            if (k == 3) {
                printf(" %.2f", log2(mn(tot(20, &o, &s, A, *r), tot(30, &o, &s, A, *r))));
                continue;
            }
            D lo = 34, hi = 66;
            if (tot(lo, &o, &s, A, *r) > tg[k]) {
                printf(" -");
                continue;
            }
            for (int i = 0; i < 11; i++) {
                D m = (lo + hi) / 2;
                if (tot(m, &o, &s, A, *r) > tg[k])
                    hi = m;
                else
                    lo = m;
            }
            printf(" %.2f", floor(lo * 100) / 100);
        }
        printf(k < 3 ? " |" : "\n");
        fflush(stdout);
    }
}
int main(int c, char **v) {
    S G = {7, {119.5, 125, 119.7, 120.7, 115.6, 116, 111.5}, {18, 18, 18, 18, 18, 18, 20}, 40, 65536, 11, 2, 2, 8},
      AP = {3, {133.2, 125.4, 125.8}, {0, 0, 0}, 37, 1024, 5, 2, -1, 1};
    O u = {38.42, 60, 62, 13, 255.98, 253.39, 44};
    char nm[99];
    if (c < 3) return 1;
    int b = v[1][0] == 'b', m = v[2][0];
    if (m != 'n') {
        if (c < 6) return 1;
        X3 = 2;
        L1 = 1;
        u.lN = log2(P(atof(v[3])) + atof(v[4]) * P(25));
        LM = atof(v[5]);
    }
    if (m == 'p') X2 = 3, NA = 8192;
    int f = c > 6 ? atoi(v[6]) : 0;
    for (int i = 0; i < 7; i++) G.b[i] -= f;
    snprintf(nm, sizeof nm, "(%c) %s lg N %.3f load x%.3f zero bits -%d", 'a' + b, v[2], u.lN, LM, f);
    row(nm, u, G, b ? &AP : 0);
}
