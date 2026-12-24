// test of the tag reference on sample shapes: FFT = Horner, claim identity, the tag reader on thinned logs with solved
// junk
#include "tag_reference.h"
using namespace mt;
mt19937_64 g(7);
F rf() { return (F)g() << 64 | g(); }
V rv(size_t n) {
    V v(n);
    for (F &x : v) x = rf();
    return v;
}
int main() {
    {
        V p = rv(1000), a = p;
        a.resize(1024);
        novel(&a[0], 1024);
        fft(&a[0], 10, 777);
        int ok = 0;
        for (int i = 0; i < 1024; i += 64) ok += a[i + 3] == ev(&p[0], 1000, om(777 * 1024 + i + 3));
        printf("fft = horner %d/16\n", ok);
    }
    for (int zk = 0; zk < 2; zk++) {
        vector<Lv> L =
            zk ? vector<Lv>{{4, 3510, 9, 146, 12, 10, 0}, {3, 1184, 9, 54, 16, 10, 0}, {3, 409, 8, 37, 16, 9, 1}}
               : vector<Lv>{{3, 3167, 10, 141, 12, 0, 0}, {3, 1060, 9, 40, 16, 0, 0}, {3, 359, 7, 57, 14, 0, 0}};
        size_t K1 = zk ? 14000 : 9500;
        V pad = rv(600);
        const F *pp = &pad[0];
        vector<V> f{rv(K1)}, u, ze;
        vector<vector<V>> P;
        vector<vector<u64>> x;
        vector<size_t> po;
        F ro = rf(), r = ro, v = 0;
        for (auto &l : L) {
            po.push_back(pp - &pad[0]);
            P.push_back(rows(l, f.back(), pp));
            int n = l.A + l.R;
            u.push_back(rv((n - 1) * l.j));
            f.push_back(fold(l, P.back(), &u.back()[0]));
            x.push_back({});
            ze.push_back({});
            for (int q = 0; q < l.t; q++) {
                x.back().push_back(1 + g() % 6000000);
                for (int a = 0; a < n; a++, r = mul(r, ro))
                    ze.back().push_back(r), v ^= mul(r, ev(&P.back()[a][0], P.back()[a].size(), om(x.back()[q])));
            }
        }
        V c;
        for (F y : f.back()) c.push_back(r), v ^= mul(r, y), r = mul(r, ro);
        for (int i = L.size(); i--;) {
            V pw;
            c = back(L[i], c, &u[i][0], &x[i][0], &ze[i][0], f[i].size(), pw);
            for (size_t j = 0; j < pw.size(); j++) v ^= mul(pw[j], pad[po[i] + j]);
        }
        for (size_t i = 0; i < K1; i++) v ^= mul(c[i], f[0][i]);
        printf("zk %d: end %zu words, pads %zu, claim identity %d\n", zk, f.back().size(), pp - &pad[0], !v);
        for (int m = 0; m < 5; m++) {
            V h = f.back();
            bool ok = 1;
            for (int i = L.size(); ok && i--;) {
                auto &l = L[i];
                int n = l.A + l.R,
                    e1 = m == 0   ? 0
                         : m == 1 ? l.e
                         : m == 2 ? l.e / 2
                                  : 0,
                    e2 = m == 4 ? 0 : l.e - e1, nt = m == 4 ? l.k - 1 : l.k + l.e - (m == 3);
                set<u64> X;
                while ((int)X.size() < nt + e2) X.insert(1 + g() % 6000000);
                vector<u64> y(X.begin(), X.end());
                shuffle(y.begin(), y.end(), g);
                vector<En> lg;
                for (int q = 0; q < nt + e2; q++) {
                    En z{y[q], {}};
                    F w = om(y[q]);
                    for (int a = 0; a < n; a++) z.s[a] = ev(&P[i][a][0], P[i][a].size(), w);
                    if (q < nt) lg.push_back(z);
                    if (q < e1 || q >= nt) {
                        for (int a = 1; a < n; a++)
                            if (a == 1 + q % (n - 1)) {
                                F d = rf();
                                z.s[a] ^= d;
                                z.s[0] ^= mul(d, ev(&u[i][(a - 1) * l.j], l.j, w));
                            }
                        lg.push_back(z);
                    }
                    if (q % 3 == 0) {
                        z.s[q % n] ^= rf();
                        lg.push_back(z);
                    }
                }
                lg.push_back(En{1ULL << 32, {}});
                V o;
                ok = down(l, h, &u[i][0], lg, f[i].size(), rf(), o);
                h = o;
            }
            printf("  tag reader %s: read %d\n",
                   (const char *[]){"k+e, e false", "k+e, e doubled", "k+e, half and half", "k+e-1, e false", "k-1"}[m],
                   ok && h == f[0]);
        }
    }
}
