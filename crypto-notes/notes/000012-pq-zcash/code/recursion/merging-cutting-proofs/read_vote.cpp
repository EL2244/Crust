// g++ -O2 -o read_vote read_vote.cpp ; ./read_vote
// Read by the exactly-one-vote rule on GF(2^8), k1 = k2 = 2, against seven ways of lying (`law`); Monte Carlo. Prints
// miss / bound and draws / n.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned char u8;
int EX[512], LG[256];
inline int mul(int a, int b) { return a && b ? EX[LG[a] + LG[b]] : 0; }
inline int inv(int a) { return EX[255 - LG[a]]; }
mt19937_64 R(1);
double U() { return (R() >> 11) * 0x1p-53; }
int Om[8][4];
int law;
double pt, pf;
int J;
u8 psi[256];
int ev(int *o, int *a) {
    return mul(a[0], mul(o[0], a[2]) ^ mul(o[1], a[3])) ^ mul(a[1], mul(o[2], a[2]) ^ mul(o[3], a[3]));
}
bool sub(int x) { return x == 0 || LG[x] % 17 == 0; } // GF(16)
// returns -1 if not occupied, else the evaluation
int run(int *a) {
    int t = ev(Om[0], a);
    double u = U();
    switch (law) {
    case 0:
        if (u < pt) return t;
        if (u < pt + pf) return ev(Om[1 + R() % J], a);
        return -1; // J false words
    case 1:
        if (u < pt) return t;
        if (u < pt + pf) return t ^ (1 + R() % 255);
        return -1; // random lies
    case 2:
        if (!sub(a[0])) return -1;
        if (u < pt) return t;
        if (u < pt + pf) return t ^ EX[17 * (R() % 15)];
        return -1; // subfield places and errors
    case 3:
        if (!sub(a[2])) return -1;
        return t ^ psi[a[2]]; // function on a subfield
    case 4:
        if (a[2] & 1) {
            if (u < pt) return t;
            if (u < pt + pf) return ev(Om[1], a);
            return -1;
        }
        return u < .02 ? t : -1; // lies on half of the slices
    case 5:
        if (!sub(a[0]) || !sub(a[2])) return -1;
        if (u < pt) return t;
        return t ^ mul(EX[17 * (R() % 15)], 1);
    case 6:
        if (u < pt) return t;
        if (u < pt + pf) {
            int e = mul(a[0] ^ 1, a[0] ^ 1);
            return e ? t ^ e : t;
        }
        return -1; // error a square along lines
    }
    return -1;
}
// decode: polynomial of degree < k from l points with erasures (-1) and errors, by search over k-subsets (small sizes)
bool dec(vector<int> &z, vector<int> &y, int k, int *out) {
    vector<int> I;
    for (size_t i = 0; i < z.size(); i++)
        if (y[i] >= 0) I.push_back(i);
    int n = I.size();
    if (n < k) return 0;
    int e = (n - k) / 2;
    vector<int> m(n, 0);
    fill(m.begin(), m.begin() + k, 1);
    do {
        int c[4] = {0, 0, 0, 0};
        vector<int> S;
        for (int i = 0; i < n; i++)
            if (m[i]) S.push_back(I[i]);
        for (int i : S) {
            int p[5] = {1, 0, 0, 0, 0}, d = 1, dg = 0;
            for (int j : S)
                if (j != i) {
                    for (int q = ++dg; q >= 0; q--) p[q] = mul(p[q], z[j]) ^ (q ? p[q - 1] : 0);
                    d = mul(d, z[i] ^ z[j]);
                }
            int w = mul(y[i], inv(d));
            for (int q = 0; q < k; q++) c[q] ^= mul(w, p[q]);
        }
        int bad = 0;
        for (int i : I) {
            int v = 0;
            for (int q = k - 1; q >= 0; q--) v = mul(v, z[i]) ^ c[q];
            bad += v != y[i];
        }
        if (bad <= e) {
            memcpy(out, c, sizeof c);
            return 1;
        }
    } while (prev_permutation(m.begin(), m.end()));
    return 0;
}
long draws;
bool Read(int *a0, int w0, int nu, int *l, int *res) {
    int o1[4], o2[4];
    for (int st = 0; st < 3; st++) {
        int k = st < 2 ? 2 : 4;
        vector<int> z, y;
        for (int i = 0; i < l[st]; i++) {
            int x = i + 1, u[4] = {0, 0, 0, 0};
            if (st == 0) u[0] = 1, u[1] = x;
            if (st == 1) u[2] = 1, u[3] = x;
            if (st == 2) u[0] = 1, u[1] = mul(x, x), u[2] = 1, u[3] = x;
            int first[256], two[256];
            memset(first, 0, sizeof first);
            memset(two, 0, sizeof two);
            for (int g = 0; g < nu;) {
                int h = R() & 255, a[4];
                for (int q = 0; q < 4; q++) a[q] = a0[q] ^ mul(h, u[q]);
                draws++;
                int w = run(a);
                if (w < 0) continue;
                g++;
                if (!h) continue;
                int v = w ^ w0;
                if (st < 2)
                    v = mul(v, inv(h));
                else
                    v = mul(v ^ mul(h, mul(u[0], o1[0]) ^ mul(u[1], o1[1]) ^ mul(o2[0], u[2]) ^ mul(o2[1], u[3])),
                            inv(mul(h, h)));
                if (!first[v])
                    first[v] = h;
                else if (first[v] != h)
                    two[v] = 1;
            }
            int c = 0, val = -1;
            for (int v = 0; v < 256; v++)
                if (two[v]) c++, val = v;
            z.push_back(x);
            y.push_back(c == 1 ? val : -1);
        }
        int *o = st == 0 ? o1 : st == 1 ? o2 : res;
        if (!dec(z, y, k, o)) {
            o[0] = o[1] = o[2] = o[3] = 0;
            if (st == 2) return 0;
        }
    }
    return 1;
}
int main() {
    int x = 1;
    for (int i = 0; i < 255; i++) {
        EX[i] = EX[i + 255] = x;
        LG[x] = i;
        x = (x << 1) ^ x;
        if (x & 256) x ^= 0x11b;
    }
    double sup = 0;
    for (int nu = 6; nu < 200000; nu += 1 + nu / 50)
        for (int i = 1; i < 4000; i++) {
            double th = min(1.0, i * .002 / (nu - 2));
            sup = max(sup, (nu - 3) * th * pow(1 - th, nu - 2) * (1 + (nu - 1) * th));
        }
    printf("sup (nu-3) factor = %.5f\n", sup);
    for (auto &o : Om)
        for (int &v : o) v = R() & 255;
    double worst = 0, wd = 0;
    int cells = 0;
    for (law = 0; law < 7; law++)
        for (int nu : {6, 8, 12})
            for (double sh : {.05, .12, .2, .35, .6})
                for (int xl : {2, 3}) {
                    J = law ? 1 : 3;
                    pt = .6 * sh;
                    pf = .6 * (1 - sh);
                    for (int i = 0; i < 256; i++) psi[i] = U() < sh ? 0 : EX[17 * (R() % 15)];
                    int l[3] = {2 * xl, 2 * xl, 4 * xl}, k[3] = {2, 2, 4};
                    double al = 0, ze = 0, n = 0;
                    for (int j = 0; j < 3; j++) {
                        double p = l[j] / (l[j] - k[j] + 1.);
                        al += .84 * p / (nu - 3);
                        ze += p * nu * nu / 512;
                        n += l[j] * nu;
                    }
                    long N = law == 5 ? 200000 : law == 2 || law == 3 ? 30000 : 4000, miss = 0, fal = 0;
                    draws = 0;
                    for (long i = 0; i < N; i++) {
                        int a[4], r[4];
                        for (int &v : a) v = R() & 255;
                        int w = run(a);
                        if (w < 0) continue;
                        bool tr = w == ev(Om[0], a);
                        fal += !tr;
                        bool ok = Read(a, w, nu, l, r) && !memcmp(r, Om[0], sizeof r);
                        miss += tr && !ok;
                    }
                    double q = miss / (al * fal + ze * N), q2 = fal ? miss / (al * fal) : 0, d = draws / (n * N);
                    cells++;
                    worst = max(worst, q);
                    wd = max(wd, d);
                    if (xl == 2 && nu == 8)
                        printf(
                            "law %d share %.2f miss %.4f false %.4f miss/bound %.3f miss/(alpha false) %.3f draws/n %.3f\n",
                            law, sh, miss * 1. / N, fal * 1. / N, q, q2, d);
                }
    printf("cells %d worst miss/bound %.3f worst draws/n %.3f\n", cells, worst, wd);
}
