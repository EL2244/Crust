// g++ -O2 -fopenmp window_fine.cpp -o window_fine
// Window condition on a finer grid: long double moments by pmf recurrence with geometric tail, lgammal Sigma rounded
// up, grid G, cells 0.5%
#include <bits/stdc++.h>
using namespace std;
typedef long double D;
typedef long long I;
const int C = 768 - 128, X = 74, ELL = 133, G = 6000;
I Sg(I n, I s, I c) {
    if (c <= 0) return n * s;
    if (c == n) return 0;
    D b = (lgammal(n + 1) - lgammal(c + 1) - lgammal(n - c + 1)) / logl(2);
    I r = (I)ceill(b + 1e-9L);
    if ((c == 1 || c == n - 1) && (n & (n - 1)) == 0) r = (I)llroundl(b);
    return min(n * s, r + s * (n - c));
}
int main(int ac, char **av) {
    vector<D> TH;
    for (D t = 0.25; t < 200; t *= 1.12) TH.push_back(t);
    TH.push_back(0.02);
    TH.push_back(0.1);
    int nt = TH.size();
    ifstream f("../shapes.txt");
    string ln;
    int checked = 0, failed = 0;
    while (getline(f, ln)) {
        int v, lam;
        if (sscanf(ln.c_str(), "v=%d lam'=%d", &v, &lam) != 2) return 2;
        if (ac > 1 && v != atoi(av[1])) continue;
        stringstream ss(ln.substr(ln.find(':') + 1));
        string w;
        vector<pair<I, I>> d;
        while (ss >> w) {
            I n, s;
            if (sscanf(w.c_str(), "%lldx%lld", &n, &s) != 2) return 2;
            d.push_back({n, s});
        }
        assert((int)d.size() + 1 == v);
        vector<vector<I>> F0(nt, vector<I>(G, C - X)), F1 = F0;
        I worst = 1LL << 60;
        int wj = -1, j = 0;
        for (auto [n, s] : d) {
            I o = 3;
            while ((1LL << (o - 3)) < n + 1) o++;
            vector<I> lo, hi;
            for (I c = 0; c <= n;) {
                I st = max(1LL, (I)(0.005 * min(c, n - c)));
                I h = min(n, c + st - 1);
                lo.push_back(c);
                hi.push_back(h);
                c = h + 1;
            }
            int K = lo.size();
            vector<I> best(nt);
#pragma omp parallel for schedule(dynamic)
            for (int t = 0; t < nt; t++) {
                D th = TH[t], step = (ELL + th * lam) / G, rho = powl(2, -(D)s);
                vector<I> a0(G, 1LL << 60), a1 = a0;
                I mg = 1LL << 60;
                for (int k = 0; k < K; k++) {
                    I c = hi[k], m = n - c;
                    D lp = m * log1pl(-rho), sum = 0; // log terms; long double range suffices with scaling
                    D mx = -1e30;
                    vector<D> lt;
                    for (I x = 0; x <= m; x++) {
                        if (c + x > 0) {
                            D e = lp + th * logl((D)(c + x) / n);
                            lt.push_back(e);
                            if (e > mx) mx = e;
                            D ratio = (D)(m - x) / (x + 1) * rho / (1 - rho) * powl((D)(c + x + 1) / (c + x), th);
                            if (ratio < 0.5 && e < mx - 60) {
                                lt.push_back(e);
                                break;
                            }
                        } // ratios decrease: tail <= term
                        lp += logl((D)(m - x) / (x + 1) * rho / (1 - rho));
                    }
                    for (D e : lt) sum += expl(e - mx);
                    D loss = -(mx + logl(sum)) / logl(2) - 1e-9;
                    if (loss < 0) loss = 0;
                    I l = (I)floorl(loss / step);
                    if (l >= G) continue;
                    I S = Sg(n, s, lo[k]) + o, SX = Sg(n, s, lo[k] - 1) + o;
                    mg = min(mg, min(F1[t][G - 1 - l] - S, F0[t][G - 1 - l] - SX));
                    a0[l] = min(a0[l], C * lo[k] - S);
                    a1[l] = min(a1[l], C * lo[k] - SX);
                }
                vector<I> R0(G, 1LL << 60), R1 = R0;
                for (int l = 0; l < G; l++)
                    if (a0[l] < (1LL << 60))
                        for (int i = l; i < G; i++) {
                            R0[i] = min(R0[i], F0[t][i - l] + a0[l]);
                            R1[i] = min(R1[i], min(F1[t][i - l] + a0[l], F0[t][i - l] + a1[l]));
                        }
                F0[t] = R0;
                F1[t] = R1;
                best[t] = mg;
            }
            I b = *max_element(best.begin(), best.end());
            if (b < worst) {
                worst = b;
                wj = j;
            }
            j++;
        }
        I M = 0;
        for (int t = 0; t < nt; t++) M = max(M, F1[t][G - 1]);
        printf("v %d lam %d least margin %lld at %d  Mmax %lld log2 %.3f\n", v, lam, worst, wj, M, log2((double)M));
        fflush(stdout);
        checked++, failed += worst < 0;
    }
    return !checked || failed;
}
