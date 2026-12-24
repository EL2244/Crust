// g++ -O3 search.cpp -o search;  ./search strata lambda' seconds [digest cap, demand cap, C, level]; SEED holds a
// starting shape
// Window cascade with ideal maps: local search for shapes that meet the window condition.
#include <bits/stdc++.h>
using namespace std;
static double C = 768 - 128, X = 74;
static double LAM = 133, lamp = 84;
static const int G = 900;
static vector<double> TH = {0.02, 0.3, 0.7, 1.2, 1.8, 2.6, 3.7, 5.2, 7.5, 11, 16, 24, 38, 64, 110};
static double lC(double n, double k) { return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / M_LN2; }
static double supf(long n, int s, long c) {
    if (c <= 0) return (double)s * n;
    return ceil(min((double)s * n, lC(n, c) + (double)s * (n - c)));
}
// log2 E[((c+Bin(n-c,2^-s))/n)^th]
static double gval(long n, int s, long c, double th) {
    if (c >= n) return 0;
    double rho = pow(2.0, -s);
    long m = n - c;
    double mu = m * rho;
    if (m <= 60 || mu < 2) { // exact sum (truncated with tail bound)
        double acc = -1e300;
        long top = min(m, (long)(60 + 2 * th));
        for (long x = (c == 0 ? 1 : 0); x <= top; x++) {
            double l = lC(m, x) - s * (double)x + (m - x) * log2(1 - rho) + th * log2((double)(c + x) / n);
            if (l > acc)
                acc = l + log2(1 + pow(2.0, acc - l));
            else
                acc = acc + log2(1 + pow(2.0, l - acc));
        }
        return min(0.0, acc + 1e-6);
    }
    double lo = 1e-9, hi = 30; // minimise th*ln(th/(e t)) + t c + mu(e^t-1): th/t = c + mu e^t
    for (int i = 0; i < 50; i++) {
        double t = sqrt(lo * hi);
        if (th / t > c + mu * exp(t))
            lo = t;
        else
            hi = t;
    }
    double t = lo;
    double v = (th * log(th / (M_E * t)) + t * c + mu * (exp(t) - 1)) / M_LN2 - th * log2((double)n);
    return min(0.0, v);
}
struct Opt {
    vector<long> lo, hi;
    vector<vector<int>> loss;
    vector<float> dem, sup, supx;
};
static map<pair<long, int>, Opt> cache;
static const Opt &opts(long n, int s) {
    auto it = cache.find({n, s});
    if (it != cache.end()) return it->second;
    if (cache.size() > 30000) cache.clear();
    Opt o;
    long c = 0;
    while (c <= n) {
        long step = max(1L, (long)(0.06 * min(c, n - c)));
        long h = min(n, c + step - 1);
        o.lo.push_back(c);
        o.hi.push_back(h);
        c = h + 1;
    }
    double ov = 3 + ceil(log2(n + 1.0));
    o.loss.resize(TH.size());
    for (size_t k = 0; k < o.lo.size(); k++) {
        double sp = supf(n, s, o.lo[k]) + ov;
        o.sup.push_back(sp);
        o.supx.push_back(supf(n, s, o.lo[k] - 1) + ov);
        o.dem.push_back(C * o.lo[k]);
        for (size_t t = 0; t < TH.size(); t++) {
            double step = (LAM + TH[t] * lamp) / G;
            double l = -gval(n, s, o.hi[k], TH[t]) / step;
            o.loss[t].push_back((int)min((double)G + 1, floor(l)));
        }
    }
    return cache[{n, s}] = o;
}
// state: F[t][flag][l] = least demand with loss <= l (l<G); the demand is C - X + sum(C c_s - Sigma_s - o_s)
struct St {
    vector<float> F;
    St() : F(TH.size() * 2 * G) {}
    float *at(int t, int f) { return &F[(t * 2 + f) * G]; }
};
static St init() {
    St s;
    for (auto &x : s.F) x = C - X;
    return s;
}
static bool feas(St &s, long n, int sg) {
    const Opt &o = opts(n, sg);
    for (size_t t = 0; t < TH.size(); t++) {
        bool ok = true;
        float *F0 = s.at(t, 0), *F1 = s.at(t, 1);
        for (size_t k = 0; k < o.lo.size() && ok; k++) {
            int l = o.loss[t][k];
            if (l >= G) continue;
            if (o.sup[k] > F1[G - 1 - l] || o.supx[k] > F0[G - 1 - l]) ok = false;
        }
        if (ok) return true;
    }
    return false;
}
static void ext(St &s, St &r, long n, int sg, double cap) {
    const Opt &o = opts(n, sg);
    for (size_t t = 0; t < TH.size(); t++) {
        float *F0 = s.at(t, 0), *F1 = s.at(t, 1), *R0 = r.at(t, 0), *R1 = r.at(t, 1);
        for (int i = 0; i < G; i++) {
            R0[i] = 1e30;
            R1[i] = 1e30;
        }
        int last = -1;
        for (size_t k = 0; k < o.lo.size(); k++) {
            int l = o.loss[t][k];
            if (l >= G || l == last) continue;
            last = l;
            float a = o.dem[k] - o.sup[k], ax = o.dem[k] - o.supx[k];
            if (a > cap) break;
            for (int i = l; i < G; i++) {
                R0[i] = min(R0[i], F0[i - l] + a);
                R1[i] = min(R1[i], min(F1[i - l] + a, F0[i - l] + ax));
            }
        }
        for (int i = 0; i < G; i++) {
            R0[i] = min(R0[i], (float)cap * 0.5f);
            R1[i] = min(R1[i], (float)cap * 0.5f);
        }
    }
}
static double Mmax(St &s) {
    double b = 0;
    for (size_t t = 0; t < TH.size(); t++) b = max(b, (double)s.at(t, 1)[G - 1]);
    return b;
}
int main(int c, char **v) {
    int J = c < 4 ? 0 : atoi(v[1]);
    if (J < 1) return fputs("usage: search strata lambda' seconds [digest cap, demand cap, C, level]\n", stderr), 2;
    lamp = atof(v[2]);
    double secs = atof(v[3]);
    double upl = c > 4 ? atof(v[4]) : 1e9; // upl: cap on total digest bits / M
    mt19937 rng(J * 7 + 1);
    vector<long> n(J);
    vector<int> s(J);
    vector<St> S(J + 1), S2(J + 1);
    S[0] = init();
    S2[0] = S[0];
    double CAP = 4e8, best = -1;
    vector<long> bn;
    vector<int> bs;
    auto score = [&](vector<long> &n, vector<int> &s, double M) {
        double tot = 0;
        for (int j = 0; j < J; j++) tot += (double)n[j] * s[j];
        return tot > upl * M ? M * upl * M / tot * 0.9 : M;
    };
    if (c > 5) CAP = atof(v[5]);
    if (c > 6) C = atof(v[6]);
    if (c > 7) LAM = atof(v[7]);
    S[0] = init();
    S2[0] = S[0];
    {
        auto t0 = chrono::steady_clock::now();
        vector<double> P = {6, 40, 1.3, 8, 60, 0.7, 12, 1.08}, BP = P;
        auto U = [&]() { return (rng() % 20001) / 10000.0 - 1; };
        while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() <
               secs * (getenv("SEED") ? 0.0 : 0.4)) {
            vector<double> Q = BP;
            double w = best < 0 ? 1.0 : ((rng() % 3 == 0) ? 0.5 : 0.15);
            Q[0] = max(0.0, Q[0] + 4 * w * U());
            Q[1] *= exp(1.2 * w * U());
            Q[2] = max(1.0, Q[2] * exp(0.2 * w * U()));
            Q[3] = max(2.0, Q[3] + 3 * w * U());
            Q[4] *= exp(1.0 * w * U());
            Q[5] = min(1.2, max(0.2, Q[5] + 0.3 * w * U()));
            Q[6] = max(0.0, Q[6] + 6 * w * U());
            Q[7] = max(0.95, Q[7] * exp(0.1 * w * U()));
            int j0 = (int)Q[0];
            double x = Q[1];
            bool ok = true;
            for (int j = 0; j < J; j++) {
                long m;
                int sg;
                if (j < j0) {
                    m = 1;
                    sg = (int)LAM + 3;
                } else {
                    m = max(1L, (long)x);
                    x *= (j >= J - (int)Q[6] ? Q[7] : Q[2]);
                    sg = (int)min(256.0, round(Q[3] + Q[4] / pow((double)m, Q[5])));
                }
                int tr = 0;
                while (!feas(S[j], m, sg) && tr < 12 && m > 1) {
                    m = m > 20 ? (long)(m * 0.93) : m - 1;
                    tr++;
                }
                if (!feas(S[j], m, sg)) {
                    ok = false;
                    break;
                }
                if (tr > 0 && j >= j0) x = m * Q[2] * 1.05;
                n[j] = m;
                s[j] = sg;
                ext(S[j], S[j + 1], m, sg, CAP);
            }
            if (ok) {
                double M = score(n, s, Mmax(S[J]));
                if (M > best) {
                    best = M;
                    bn = n;
                    bs = s;
                    BP = Q;
                }
            }
        }
        secs *= 0.6;
    }
    if (getenv("SEED")) {
        stringstream ss(getenv("SEED"));
        string w;
        vector<long> sn;
        vector<int> sg;
        while (ss >> w) {
            size_t p = w.find('x');
            sn.push_back(atol(w.substr(0, p).c_str()));
            sg.push_back(atoi(w.substr(p + 1).c_str()));
        }
        for (int s0 : {8, 9})
            for (int tail : {6, 9, 12})
                for (double gr : {1.25, 1.32, 1.4, 1.6}) {
                    bool ok = true;
                    for (int j = 0; j < J; j++) {
                        long m;
                        int q;
                        if (j < (int)sn.size()) {
                            m = sn[j];
                            q = sg[j];
                        } else {
                            m = (long)(n[j - 1] * (j >= J - tail ? 1.06 : gr));
                            q = s0 + (j >= J - tail);
                        }
                        int tr = 0;
                        while (!feas(S[j], m, q) && tr < 25 && m > 1) {
                            m = m > 20 ? (long)(m * 0.96) : m - 1;
                            tr++;
                        }
                        if (!feas(S[j], m, q)) {
                            ok = false;
                            break;
                        }
                        n[j] = m;
                        s[j] = q;
                        ext(S[j], S[j + 1], m, q, CAP);
                    }
                    if (ok) {
                        double M = score(n, s, Mmax(S[J]));
                        if (M > best) {
                            best = M;
                            bn = n;
                            bs = s;
                        }
                    }
                }
    }
    if (best < 0) {
        printf("J=%d no init\n", J);
        return 0;
    }
    n = bn;
    s = bs;
    for (int j = 0; j < J; j++) ext(S[j], S[j + 1], n[j], s[j], CAP);
    auto t0 = chrono::steady_clock::now();
    long ev = 0;
    double cur = best;
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < secs) {
        ev++;
        double fr = chrono::duration<double>(chrono::steady_clock::now() - t0).count() / secs;
        auto n2 = n;
        auto s2 = s;
        int j = rng() % J;
        int ty = rng() % 6;
        double r = exp(((rng() % 2001) / 1000.0 - 1) * 0.2);
        int e = min(J, j + 1 + (int)(rng() % J));
        auto sc = [&](long x, double r) {
            long y = (long)floor(x * r + (rng() % 1000) / 1000.0);
            return max(1L, y);
        };
        if (ty == 0)
            n2[j] = max(1L, n2[j] < 12 ? n2[j] + ((rng() & 1) ? 1 : -1) : sc(n2[j], r));
        else if (ty == 1)
            s2[j] = max(1, min(256, s2[j] < 20 ? s2[j] + ((rng() & 1) ? 1 : -1) : (int)sc(s2[j], r)));
        else if (ty == 2)
            for (int i = j; i < J; i++) n2[i] = sc(n2[i], pow(r, 0.5));
        else if (ty == 3) {
            int d = (rng() & 1) ? 1 : -1;
            for (int i = j; i < e; i++) {
                int o = s2[i];
                s2[i] = max(1, min(256, o < 20 ? o + d : (int)round(o * (1 + 0.06 * d))));
                n2[i] = sc(n2[i], (double)o / s2[i]);
            }
        } else if (ty == 4) {
            for (int i = j; i + 1 < J; i++) {
                n2[i] = n[i + 1];
                s2[i] = s[i + 1];
            }
        } else
            for (int i = j; i < J; i++) n2[i] = sc(n2[i], pow(r, 0.05 * (i - j + 1)));
        bool ok = true;
        St *p = &S[j];
        for (int i = j; i < J; i++) {
            int tr = 0;
            while (!feas(*p, n2[i], s2[i]) && tr < 3 && n2[i] > 1) {
                n2[i] = n2[i] > 20 ? (long)(n2[i] * 0.96) : n2[i] - 1;
                tr++;
            }
            if (!feas(*p, n2[i], s2[i])) {
                ok = false;
                break;
            }
            ext(*p, S2[i + 1], n2[i], s2[i], CAP);
            p = &S2[i + 1];
        }
        if (!ok) continue;
        double M = score(n2, s2, Mmax(S2[J]));
        if (M >= cur * (1 - 0.01 * (1 - fr) * (rng() % 1000) / 1000.0)) {
            cur = M;
            n = n2;
            s = s2;
            for (int i = j + 1; i <= J; i++) swap(S[i], S2[i]);
            if (M > best) {
                best = M;
                bn = n;
                bs = s;
            }
        }
    }
    double tot = 0, pp = 0;
    for (int j = 0; j < J; j++) {
        tot += (double)bn[j] * bs[j];
        pp += bn[j];
    }
    printf("v=%d lam'=%.0f log2M=%.2f digests=%.2fM p=2^%.1f evals=%ld :", J + 1, lamp, log2(best), tot / best,
           log2(pp), ev);
    for (int j = 0; j < J; j++) printf(" %ldx%d", bn[j], bs[j]);
    printf("\n");
}
