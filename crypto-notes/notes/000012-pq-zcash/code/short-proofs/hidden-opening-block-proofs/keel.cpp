// g++ -O2 keel.cpp -o keel
// Chains of linked tag levels and the half-distance opening under h, integer shapes. stdin lines: k words mu p pF rootB
// lam link fmax (most terms of f) | o words mu p lam rho
// HC, BF and TK are assumed unit costs, in seconds, of an oracle query, a butterfly and a Keccak-p call. HC and BF are
// those of ../flat-block-proof/rounds.py. They steer the search, and enter no error bound. GU is the number of grinding
// bits at each challenge u. LQ is a sizing target: e is the least value at which Lemma 3's term J, after grinding, is
// at most 2^-126 for 2^LQ queries.
#include <bits/stdc++.h>
using namespace std;
typedef double D;
typedef long L;
D LAM, LQ = 121.5, HC = 33e-9, BF = .097e-9, TK = 35e-9, GU = 14, mu, p, pF, RB, g;
int LNK, FM;
D lf(D n) { return lgamma(n + 1) / log(2.); }
D nb(D g) { return (max(0., g - 7) + 2.54) / 8; }
D W(D b) { return ceil((b + 8) / 136); }
struct EJ {
    L e;
    int j;
};
L E[20];
void mkE() {
    for (int j = 3; j < 16; j++) {
        L lo = j, hi = 1 << 28;
        while (lo < hi) {
            L m = (lo + hi) / 2;
            if (-GU + j * (LQ - 128) - (lf(m + 1) - lf(m + 1 - j)) <= -126)
                hi = m;
            else
                lo = m + 1;
        }
        E[j] = lo;
    }
}
EJ ej(L k) {
    D bv = 1e9;
    EJ b;
    for (int j = 3; j < 16; j++) {
        D v = (D)E[j] / k + .002 * j + (D)j / k;
        if (v < bv) bv = v, b = {E[j], j};
    }
    return b;
}
L xc[2000];
L xx(D n, int tau) {
    int n8 = ceil(16 * log2(n)), key = n8 * 2 + (tau > 16);
    if (xc[key]) return xc[key];
    D m = pow(2, n8 / 16. - tau);
    L x = m + 1;
    while ((x + 1) * log2(M_E * m / (x + 1)) - m / log(2.) > -(LAM + 1 - GU)) x += 1 + x / 200;
    return xc[key] = x;
}
D pathc(D lv, int t, int &dep, D &cap) {
    D b = 1e18;
    for (int d = 0; d < 30; d++) {
        D s = ceil(lv / ldexp(1, d));
        if (s > 2048) continue;
        D c = W(64 * s) + t * d;
        if (c < b) b = c, dep = d, cap = s;
        if (s == 1) break;
    }
    return b;
}
struct R {
    D v = 1e18, B = 0, C = 0, T = 0, rd = 0;
    int bits = 0, lv = 0;
    string d;
};
map<L, R> M;
R go(L K, int lv) {
    L key = K * 2 + (lv > 0);
    auto it = M.find(key);
    if (it != M.end()) return it->second;
    R b;
    if (lv && K <= FM) {
        D rc = W(16. * K);
        b.B = 64 + 16 + nb(14);
        b.rd = rc;
        b.v = b.B + pF * rc;
        b.d = "f" + to_string(K);
    }
    if (K >= 200)
        for (int c0 = 1; c0 <= 2; c0++)
            for (int c1 = 1; c1 <= 2; c1++)
                for (int nl = 0; nl <= (LNK ? 11 : 0); nl++) {
                    if (!nl && c1 > 1) continue;
                    vector<L> k;
                    vector<int> c, sh;
                    vector<EJ> e;
                    L x = K;
                    int s = 0, bits = 0;
                    bool ok = 1;
                    for (int i = 0; i <= nl; i++) {
                        int ci = i == 0 ? c0 : i == 1 ? c1 : 1;
                        L ki = (x + (1 << ci) - 1) >> ci;
                        if (ki < 100) {
                            ok = 0;
                            break;
                        }
                        if (i) s += ci;
                        bits += ci;
                        k.push_back(ki);
                        c.push_back(ci);
                        sh.push_back(s);
                        e.push_back(ej(ki));
                        x = ki + e.back().j - 1;
                    }
                    if (!ok) continue;
                    R u = go(x, 1);
                    if (u.v > 1e17) continue;
                    D pv = 1e18;
                    int up = 0;
                    for (int t = 130; t >= 7; t--) {
                        D f = pow(2, (LAM - g + .001) / t), N = k[0] * f;
                        if (f < 2) continue;
                        if (N > 6e8 || N * 60e-9 * mu > 12000) break;
                        vector<int> ta(nl + 1);
                        vector<L> xs(nl + 1);
                        for (int r = 0; r < 2; r++) {
                            D n2 = 0;
                            for (int i = 0; i <= nl; i++) {
                                D n = ldexp(N * 1.03, -sh[i]);
                                ta[i] = xx(n, 16) < .015 * k[i] ? 16 : 32;
                                xs[i] = xx(n, ta[i]);
                                n2 = max(n2, ldexp((k[i] + e[i].e + xs[i] - 1) * f, sh[i]));
                            }
                            D G = ldexp(64, s);
                            N = ceil(n2 / G) * G;
                        }
                        D B = 16. * t, C = 0, T = 0;
                        string d;
                        for (int i = 0; i <= nl; i++) {
                            int A = 1 << c[i], dep;
                            D n = ldexp(N, -sh[i]), cap;
                            B += 16. * (A - 1) * t + RB + nb(14);
                            C += t + pathc(n * ta[i] / 1024, t, dep, cap);
                            T += n * (HC + 4 * A * BF * log2(k[i]) + ta[i] / 1024. * 2 * TK) +
                                 k[i] * (A - 1.) * e[i].j * 1e-9 + HC * ldexp(1, GU);
                        }
                        D v = B + p * C + mu * T + u.v;
                        if (v < b.v) {
                            b = u;
                            b.v = v;
                            b.B += B;
                            b.C += C;
                            b.T += T;
                            b.bits += bits;
                            b.lv += nl + 1;
                            char z[99];
                            for (int i = 0; i <= nl; i++) {
                                sprintf(z, "%s%d,%ld,%.0f,%d,%ld,%d,%ld,%d|", i ? "L" : "N", 1 << c[i], k[i],
                                        ldexp(N, -sh[i]), t, e[i].e, e[i].j, xs[i], ta[i]);
                                d += z;
                            }
                            b.d = d + u.d;
                        }
                        if (v > pv && ++up > 3) break;
                        pv = v;
                    }
                }
    return M[key] = b;
}
map<array<L, 3>, R> O;
R op(L Kw, int l, int rho) {
    array<L, 3> key = {Kw, l, rho};
    auto it = O.find(key);
    if (it != O.end()) return it->second;
    R b;
    if (!rho) {
        b.C = W(32. * Kw);
        b.B = 64;
        b.v = b.B + p * b.C;
        b.d = "g" + to_string(Kw);
        return O[key] = b;
    }
    if (l < 4)
        for (int Rr = 2; Rr <= min(rho, l ? 6 : 7); Rr++) {
            D w = (l ? 8 : 4) << Rr;
            L k = (Kw + (1 << Rr) - 1) >> Rr;
            R s = op(k, l + 1, rho - Rr);
            if (s.v > 1e17) continue;
            D fb = 1e18, fB, fC;
            int fr;
            for (int r = 1; r <= 3; r++) {
                int a = Rr / r, x = Rr % r;
                D C = (r - x) * W(32 * (pow(3, a) - 1)) + x * W(32 * (pow(3, a + 1) - 1));
                if (a && a + (x > 0) <= 6 && r * 64 + p * C < fb)
                    fb = r * 64 + p * C, fB = r * (64 + nb(4)), fC = C, fr = r;
            }
            for (D y = 1; y < 9; y += .125) {
                D n = ceil(k * pow(2, y) / 256) * 256, a = ceil((n + k) / 2), bits = log2(n / (a - 1)),
                  gr = l ? 0 : max(9., ceil(log2(n)) - 9),
                  te =
                      n * (w * log2(k) * BF + (W(4 * w) + 1) * TK) + HC * ldexp(1, gr) + (l ? Kw * 12e-9 : Kw * 3.2e-9);
                if (y > 1 && te * mu > 6000) break;
                for (int q = 14; q < 27; q++) {
                    int t = ceil((LAM - q + .002) / bits), dep;
                    D cap, C = t * W(4 * w) + pathc(n, t, dep, cap) + fC, B = 64 + fB + nb(q) + (l ? 0 : nb(gr)),
                           T = te + HC * ldexp(1, q), v = B + p * C + mu * T + s.v;
                    if (v < b.v) {
                        b = s;
                        b.v = v;
                        b.B += B;
                        b.C += C;
                        b.T += T;
                        char u[99];
                        sprintf(u, "%d,%ld,%.0f,%d,%d,%d|", Rr, k, n, t, q, fr);
                        b.d = u + s.d;
                    }
                }
            }
        }
    return O[key] = b;
}
int main() {
    char m;
    D S;
    mkE();
    while (cin >> m >> S >> mu >> p) {
        if (m == 'o') {
            int rho;
            cin >> LAM >> rho;
            O.clear();
            R x = op(S, 0, rho);
            printf("%.0f %.0f 0 %.4f %d 0 %s\n", x.B, x.C, x.T, rho, x.d.c_str());
        } else {
            cin >> pF >> RB >> LAM >> LNK >> FM;
            R best;
            D bg = 0, bv = 1e18;
            for (g = 14; g < 31; g++) {
                D tg = HC * pow(2, g);
                if (tg * mu > 330 || tg * mu < 40) continue;
                M.clear();
                R x = go(S, 0);
                if (x.v + mu * tg < bv) bv = x.v + mu * tg, best = x, bg = g;
            }
            printf("%.0f %.0f %.0f %.4f %d %d g%.0f|%s\n", best.B + nb(bg), best.C, best.rd,
                   best.T + HC * pow(2, bg) + S * 40e-9, best.bits, best.lv, bg, best.d.c_str());
        }
        fflush(stdout);
    }
}
