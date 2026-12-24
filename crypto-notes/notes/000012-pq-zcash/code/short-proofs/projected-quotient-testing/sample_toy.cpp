// g++ -O2 -std=c++17 sample_toy.cpp -o sample_toy
// Tests of the sample bounds on prime fields B=F_p, K=F_(p^c).  usage: sample_toy mode p c d j w wp l law trials
// samples seed
// law 0 strata, 1 one set; wp<w: packed (row i has exponent i/c', beta = t^(i%c'))
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> V;
typedef vector<V> M;
int p, c, q, iv[64];
V ex, lg;
mt19937_64 g;
int R(int n) { return g() % n; }
vector<short> AD, SB;
int ad0(int a, int b, int s) {
    int r = 0, m = 1;
    for (int i = 0; i < c; i++, m *= p, a /= p, b /= p) r += m * ((a % p + s * (b % p)) % p);
    return r;
}
int ad(int a, int b, int s = 1) { return s == 1 && AD.size() ? AD[a * q + b] : ad0(a, b, s); }
int sb(int a, int b) { return SB.size() ? SB[a * q + b] : ad0(a, b, p - 1); }
int mu(int a, int b) { return a && b ? ex[(lg[a] + lg[b]) % (q - 1)] : 0; }
int pw(int a, long e) { return e ? a ? ex[lg[a] * e % (q - 1)] : 0 : 1; }
void init() {
    q = 1;
    for (int i = 0; i < c; i++) q *= p;
    for (int a = 1; a < p; a++)
        for (int b = 1; b < p; b++)
            if (a * b % p == 1) iv[a] = b;
    for (int m = 1; m < q; m++) {
        ex.assign(q - 1, 0);
        lg.assign(q, -1);
        int x = 1, n = 0;
        while (lg[x] < 0 && x) {
            lg[x] = n;
            ex[n++] = x;
            int t = x / (q / p);
            x = ad(x % (q / p) * p, m, t);
        }
        if (n == q - 1 && x == 1) return;
    }
    exit(9);
}
int rref(M &A, V *pv = 0) {
    int r = 0;
    if (A.empty()) return 0;
    for (size_t k = 0; k < A[0].size() && r < (int)A.size(); k++) {
        int i = r;
        while (i < (int)A.size() && !A[i][k]) i++;
        if (i == (int)A.size()) continue;
        swap(A[i], A[r]);
        int s = iv[A[r][k]];
        for (auto &x : A[r]) x = x * s % p;
        for (i = 0; i < (int)A.size(); i++)
            if (i != r && A[i][k]) {
                int f = p - A[i][k];
                for (size_t u = k; u < A[0].size(); u++) A[i][u] = (A[i][u] + f * A[r][u]) % p;
            }
        if (pv) pv->push_back(k);
        r++;
    }
    A.resize(r);
    return r;
}
int rk(M A) { return rref(A); }
M ker(const M &W, const M &I) {
    int n = W.size();
    if (!n) return {};
    int a = I[0].size();
    M A(n);
    for (int i = 0; i < n; i++) {
        A[i] = I[i];
        A[i].insert(A[i].end(), W[i].begin(), W[i].end());
    }
    V pv;
    rref(A, &pv);
    M o;
    for (size_t i = 0; i < A.size(); i++)
        if (pv[i] >= a) o.push_back(V(A[i].begin() + a, A[i].end()));
    return o;
}
V pm(const V&a,const V&b){
    V r(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); i++)
        for (size_t k = 0; k < b.size(); k++) r[i + k] = (r[i + k] + a[i] * b[k]) % p;
    return r;
}
int dg(const int *a, int n) {
    while (n && !a[n - 1]) n--;
    return n - 1;
}
int evB(const V &a, int x) {
    int r = 0;
    for (int i = a.size(); i--;) r = (r * x + a[i]) % p;
    return r;
}
int d, w, wp, cp; // a vector is (D: j coefs, P_1..P_w: d+j coefs each)
struct Tb {
    int j, N;
    M B;
    Tb(const V &x, const M &U) {
        N = x.size();
        j = N - d;
        V Z{1};
        for (int a : x) Z = pm(Z,{(p-a)%p,1});
        M L;
        for (int a : x) {
            V t(N);
            int r = 0;
            for (int i = N; i; i--) r = (r * a + Z[i]) % p, t[i - 1] = r;
            int s = iv[evB(t, a)];
            for (auto &y : t) y = y * s % p;
            L.push_back(t);
        }
        for (int e = 0; e < j; e++) {
            V v(j + w * N, 0);
            v[e] = 1;
            for (int k = 0; k < N; k++) {
                int m = 1;
                for (int u = 0; u < e; u++) m = m * x[k] % p;
                for (int i = 0; i < w; i++) {
                    int f = m * U[i][k] % p;
                    for (int u = 0; u < N; u++) v[j + i * N + u] = (v[j + i * N + u] + f * L[k][u]) % p;
                }
            }
            B.push_back(v);
        }
    }
    int norm(const V &v) const {
        int n = dg(&v[0], j);
        for (int i = 0; i < w; i++) n = max(n, dg(&v[j + i * N], N) - d);
        return n;
    }
    M cut(const M &W, int io) const {
        if (!io || W.empty()) return W;
        if (io >= j) return {};
        M I;
        for (auto &v : W) {
            V t(v.begin() + j - io, v.begin() + j);
            for (int i = 0; i < w; i++)
                t.insert(t.end(), v.begin() + j + (i + 1) * N - io, v.begin() + j + (i + 1) * N);
            I.push_back(t);
        }
        return ker(W, I);
    }
    int h1(const M &W) const {
        int h = 0;
        while (h < j && !cut(W, h).empty()) h++;
        return h;
    }
    bool dep(const V &a, const V &b) const {
        V da(a.begin(), a.begin() + j), db(b.begin(), b.begin() + j);
        for (int i = 0; i < w; i++)
            if (pm(da,V(b.begin()+j+i*N,b.begin()+j+(i+1)*N))!= pm(db,V(a.begin()+j+i*N,a.begin()+j+(i+1)*N))) return 0;
        return 1;
    }
    bool r2(const M &W) const {
        for (size_t i = 1; i < W.size(); i++)
            if (!dep(W[0], W[i])) return 1;
        return 0;
    }
    int ek(const int *a, int n, int x) const {
        int r = 0;
        for (int i = n; i--;) r = ad(mu(r, x), a[i]);
        return r;
    }
    V ev(const V &v, int x) const {
        V o(1 + wp, 0);
        o[0] = ek(&v[0], j, x);
        for (int i = 0; i < w; i++) o[1 + i / cp] = ad(o[1 + i / cp], mu(ex[i % cp], ek(&v[j + i * N], N, x)));
        return o;
    }
    array<int, 2> th(const V &v, int x, int a) const {
        V e = ev(v, x);
        int s = 0;
        for (int i = wp; i--;) s = ad(mu(s, a), e[1 + i]);
        return {e[0], s};
    }
};
int qrk(const int *v, int n) {
    int b[3], pv[3], r = 0;
    for (int i = 0; i < n && r < c; i++) {
        int a = v[i];
        for (int k = 0; k < r; k++) a = sb(a, mu(a / pv[k] % p, b[k]));
        if (a) {
            int m = 1;
            while (a / m % p == 0) m *= p;
            b[r] = mu(a, iv[a / m % p]);
            pv[r++] = m;
        }
    }
    return r;
}
V co(const V &k) {
    V o;
    for (int a : k)
        for (int i = 0; i < c; i++, a /= p) o.push_back(a % p);
    return o;
}
M table(const V &x) {
    int N = x.size();
    M U(w, V(N));
    int kind = R(7), nj = R(w + 1);
    if (kind > 4) {
        V pi{1};
        for (int i = 1; i < wp; i++) pi = pm(pi,{(p-i+1)%p,1});
        for (int t = kind - 4; t--;) {
            V J(N), m(w);
            for (auto &a : J) a = R(p);
            for (int i = 0; i < w; i++) m[i] = t && cp == 1 ? R(p) : i % cp == t % cp ? pi[i / cp] : 0;
            for (int i = 0; i < w; i++)
                for (int k = 0; k < N; k++) U[i][k] = (U[i][k] + m[i] * J[k]) % p;
        }
        return U;
    }
    V D{1};
    for (int t = R(3); t--;) {
        V f{R(p), R(p), 1};
        bool ok = 1;
        for (int a : x) ok &= evB(f, a) != 0;
        if (ok) D = pm(D,f);
    }
    V part(N);
    int np = 1 + R(3);
    for (auto &a : part) a = R(np);
    V er(N);
    for (auto &a : er) a = R(N) < R(3);
    for (int i = 0; i < w; i++) {
        M f(np);
        for (auto &y : f) {
            y.resize(d + 1 + R(D.size() + 1) * (kind > 1));
            for (auto &a : y) a = R(p);
        }
        if (R(3) == 0)
            for (auto &y : f) y = f[0];
        for (int k = 0; k < N; k++)
            U[i][k] = (kind == 0 || i < nj && kind == 1 || er[k] && kind > 2)
                          ? R(p)
                          : evB(f[part[k]], x[k]) * iv[evB(D, x[k])] % p;
    }
    return U;
}
int l, law;
vector<V> A;
int mp(int x) {
    int m = x;
    for (int i = 1, y = x; i < c; i++) y = pw(y, p), m = min(m, y);
    return m;
}
void sets() {
    map<int, V> o;
    for (int x = 0; x < q; x++) {
        int n = 1, y = pw(x, p);
        while (y != x) y = pw(y, p), n++;
        if (n == c) o[mp(x)].push_back(x);
    }
    A.assign(l, {});
    int i = 0;
    for (auto &e : o) {
        for (int t = 0; t < l; t++)
            if (law || i % l == t) A[t].insert(A[t].end(), e.second.begin(), e.second.end());
        i++;
    }
}
double col(int t0, double de, double y) {
    double r = 1, s = 0;
    if (t0 >= l) return 1;
    if (law) {
        for (int t = t0; t < l; t++) r *= min(1., (de + c * (t - t0)) / A[0].size() + (wp - 1 + y) / q);
        return r;
    }
    for (int t = t0; t < l; t++) s += A[t].size(), r /= A[t].size();
    return r * pow((de + (wp - 1 + y) / q * s) / (l - t0), l - t0);
}
double C(int n, int k) {
    double r = 1;
    if (k < 0 || k > n) return 0;
    for (int i = 0; i < k; i++) r = r * (n - i) / (i + 1);
    return r;
}
long bad[12], cnt[12];
int th;
V xi, al, vv;
const Tb *T;
V best;
int n0, chk;
M img(const M &W, int t0) {
    M I;
    for (auto &v : W) {
        V k;
        for (int t = t0; t < l; t++) {
            auto e = T->th(v, xi[t], al[t]);
            k.push_back(sb(e[1], mu(vv[t], e[0])));
        }
        I.push_back(co(k));
    }
    return I;
}
void replay(M W, M K) {
    int x = max((int)(W.size() - K.size()), 3 * (int)(W.size() - K.size()) - (int)W.size() + th + 1);
    for (int t = 0; t <= l; t++) {
        int nu = W.size() - K.size(), h = T->h1(K);
        cnt[0]++;
        if (!T->r2(K) || max(nu, 3 * nu - (int)W.size() + th + 1) > x && t < l || x < 0) bad[0]++;
        if (t == l) {
            if (nu) bad[0]++;
            return;
        }
        {
            int st = -1;
            for (int io = 1; io < h && st < 0; io++) {
                M I = img(T->cut(W, io), t), J = I;
                for (auto &u : I) {
                    V k;
                    for (int s = t; s < l; s++) {
                        int a = 0;
                        for (int i = c; i--;) a = a * p + u[(s - t) * c + i];
                        k.push_back(mu(a, xi[s]));
                    }
                    J.push_back(co(k));
                }
                if (rk(I) == rk(J)) st = io;
            }
            if (st < 0) {
                cnt[1]++;
                if ((int)(T->cut(W, h - 1).size() - T->cut(K, h - 1).size()) > nu - h + 1) bad[1]++;
            } else
                cnt[2]++;
        }
        if ((int)K.size() - h <= th) {
            cnt[3]++;
            if (2 * nu - max(1, (int)W.size() - nu - th) + 1 > x) bad[3]++;
            return;
        }
        M E, G, G0;
        for (auto &v : W) {
            E.push_back(co(T->ev(v, xi[t])));
            auto e = T->th(v, xi[t], al[t]);
            G.push_back(co({e[0], e[1]}));
            G0.push_back(co({e[0]}));
        }
        bool fresh = 1;
        for (int s = 0; s < t; s++) fresh &= mp(xi[s]) != mp(xi[t]);
        if (fresh && cp == 1) {
            cnt[4]++;
            if (rk(E) < 2 * c) bad[4]++;
        }
        int Rr = rk(G), r0 = Rr - rk(G0), rich = -1, nr = 0;
        for (int y = 0; y < q; y++) {
            M I;
            for (auto &v : W) {
                auto e = T->th(v, xi[t], al[t]);
                I.push_back(co({sb(e[1], mu(y, e[0]))}));
            }
            if (2 * (Rr - rk(I)) > Rr) rich = y, nr++;
        }
        cnt[5]++;
        if (nr > 1) bad[5]++;
        if (rich == vv[t]) {
            M I;
            for (auto &v : W) {
                auto e = T->th(v, xi[t], al[t]);
                I.push_back(co({sb(e[1], mu(rich, e[0]))}));
            }
            W = ker(W, I);
            x -= r0;
            cnt[6]++;
        } else {
            W = ker(W, G);
            x -= r0 + (nr > 0);
            cnt[7]++;
        }
        K = t + 1 < l ? ker(W, img(W, t + 1)) : W;
    }
}
void dfs(const M &W, int t, int nm, const M &W0) {
    if (t == l) {
        int nu = n0 - W.size(), h = T->h1(W);
        for (int i = 1; i <= h; i++) best[i] = min(best[i], nu);
        if (chk && R(chk) == 0) replay(W0, W);
        return;
    }
    vector<array<int, 2>> e;
    bool z = 1;
    for (auto &v : W) e.push_back(T->th(v, xi[t], al[t])), z &= !e.back()[0];
    int tv[32];
    for (int y = 0; y < (z ? 1 : q); y++) {
        int n = 0;
        for (auto &u : e) tv[n++] = sb(u[1], mu(y, u[0]));
        if (n0 - n + qrk(tv, n) > nm) continue;
        M I;
        for (auto &u : e) I.push_back(co({sb(u[1], mu(y, u[0]))}));
        M K = ker(W, I);
        if (n0 - (int)K.size() > nm || !T->r2(K)) continue;
        vv[t] = y;
        dfs(K, t + 1, nm, W0);
    }
}
int usage() {
    fputs("usage: sample_toy replay|sets|sp|thick p c d j w wp l law trials samples seed, with p < 64 (31 for sets), "
          "c <= 3, j <= 32, d + j <= p, wp <= w\n",
          stderr);
    return 1;
}
int main(int argc, char **a) {
    if (argc != 13) return usage();
    string md = a[1];
    p = atoi(a[2]);
    c = atoi(a[3]);
    d = atoi(a[4]);
    int j = atoi(a[5]);
    w = atoi(a[6]);
    wp = atoi(a[7]);
    l = atoi(a[8]);
    law = atoi(a[9]);
    int tr = atoi(a[10]), sm = atoi(a[11]);
    g.seed(atoi(a[12]));
    if (p < 2 || p > 63 || c < 1 || c > 3 || d < 0 || j < 1 || j > 32 || d > p - j || wp < 1 || w < wp || l < 1 ||
        (md == "sets" && p > 30) || !set<string>{"replay", "sets", "sp", "thick"}.count(md))
        return usage();
    cp = (w + wp - 1) / wp;
    th = cp > 1 ? 2 * c * c - 2 * c : 2 * c - 2;
    init();
    if (q < 400) {
        vector<short> x(q * q), y(q * q);
        for (int i = 0; i < q * q; i++) x[i] = ad0(i / q, i % q, 1), y[i] = ad0(i / q, i % q, p - 1);
        AD = x;
        SB = y;
    }
    sets();
    xi = al = vv = V(l);
    double Q = p, u = Q / (Q - 1);
    printf("%s p %d c %d d %d j %d w %d wp %d l %d law %d: ", a[1], p, c, d, j, w, wp, l, law);
    V x(d + j);
    iota(x.begin(), x.end(), 0);
    if (md == "sp") {
        double r1 = 0, r2 = 0, r3 = 0, r4 = 0;
        int k1 = 0, k2 = 0, k3 = 0;
        for (int it = 0; it < tr; it++) {
            Tb t(x, table(x));
            T = &t;
            M W = t.B;
            if (it & 1) {
                M I;
                int z = A[0][R(A[0].size())], b = R(q), y = R(q);
                for (auto &v : W) {
                    auto e = t.th(v, z, b);
                    I.push_back(co({sb(e[1], mu(y, e[0]))}));
                }
                W = ker(W, I);
            }
            if (!t.r2(W)) continue;
            n0 = W.size();
            int nm = min(n0 - 2, c + 1);
            vector<V> H(j + 2, V(nm + 1, 0));
            long tot = 0, all = 1;
            for (int s = 0; s < l; s++) all *= A[s].size() * q;
            bool exact = all <= sm;
            chk = it & 1 ? 0 : 200;
            for (long s = 0; s < (exact ? all : sm); s++) {
                long z = s;
                for (int e = 0; e < l; e++) {
                    if (exact)
                        xi[e] = A[e][z % A[e].size()], z /= A[e].size(), al[e] = z % q, z /= q;
                    else
                        xi[e] = A[e][R(A[e].size())], al[e] = R(q);
                }
                best.assign(j + 2, 99);
                dfs(W, 0, nm, W);
                tot++;
                for (int h = 1; h <= j; h++)
                    for (int nu = best[h]; nu <= nm; nu++) H[h][nu]++;
            }
            for (int nu = 0; nu <= nm; nu++) {
                double P = H[1][nu] / (double)tot, b1 = pow(Q, 2 * nu) * u * u * col(0, j - 2, 0);
                if (b1 < 1) k1++, r1 = max(r1, P / b1);
                if (!(it & 1)) {
                    double m = 0, s = 1;
                    for (int e = 0; e <= l; e++) {
                        m = max(m, s * col(e, j - 2, 1));
                        if (e < l)
                            s *= min(1., 1. * wp / q + (cp > 1 ? 1. * j / A[e].size()
                                                        : law  ? 1. * c * e / A[e].size()
                                                               : 0));
                    }
                    double b0 = pow(Q, max(nu, 3 * nu - j + th + 1)) * m, b2 = (l + 1) * (nu + 2) * pow(u, l + 2) * b0;
                    if (b2 < 1) k2++, r2 = max(r2, P / b2);
                    if (b0 < 1) r4 = max(r4, P / b0);
                }
                for (int h = 1; h <= j; h++) {
                    double b = ((nu + 1) * pow(Q, nu) * u + pow(Q, 2 * nu - h + 1) * u * u) * col(0, j - 2, 1);
                    if (b < 1) k3++, r3 = max(r3, H[h][nu] / (double)tot / b);
                }
            }
        }
        printf("max ratio general %.3f (%d) stepwise %.3f (%d; without constant %.2f) end %.3f (%d); replay", r1, k1,
               r2, k2, r4, r3, k3);
        for (int i = 0; i < 8; i++) printf(" %ld/%ld", bad[i], cnt[i]);
        puts("");
    }
    if (md == "replay") {
        for (int it = 0; it < tr; it++) {
            Tb t(x, table(x));
            T = &t;
            for (int s = 0; s < sm; s++) {
                M W = t.B;
                for (int e = 0; e < l; e++) {
                    xi[e] = A[e][R(A[e].size())];
                    al[e] = R(2) ? R(q) : R(p);
                    V v(W.size() ? W[0].size() : 0, 0);
                    M L = W.size() ? t.cut(W, R(t.h1(W))) : W;
                    for (auto &y : L) {
                        int f = R(p);
                        for (size_t i = 0; i < v.size(); i++) v[i] = (v[i] + f * y[i]) % p;
                    }
                    vv[e] = R(q);
                    if (v.size() && R(4)) {
                        auto k = t.th(v, xi[e], al[e]);
                        if (k[0]) vv[e] = mu(k[1], pw(k[0], q - 2));
                    }
                    M I;
                    for (auto &y : W) {
                        auto k = t.th(y, xi[e], al[e]);
                        I.push_back(co({sb(k[1], mu(vv[e], k[0]))}));
                    }
                    W = ker(W, I);
                }
                if (t.r2(W)) replay(t.B, W);
            }
        }
        printf(
            "bad/cases: invariant, levels fall, (stable), stop, thick, one rich line, (value on it), (value off it):");
        for (int i = 0; i < 8; i++) printf(" %ld/%ld", bad[i], cnt[i]);
        puts("");
    }
    if (md == "thick") {
        long n = 0, b = 0, e = 0, eb = 0;
        int mx = 0, top = 0;
        for (int it = 0; it < tr; it++) {
            Tb t(x, table(x));
            M W = t.B;
            V us;
            for (int s = R(3); s-- && W.size();) {
                M I;
                int z = A[0][R(A[0].size())], bb = R(q), y = R(q), f = R(2);
                us.push_back(mp(z));
                for (auto &v : W) {
                    auto k = t.th(v, z, bb);
                    I.push_back(f ? co({k[0], k[1]}) : co({sb(k[1], mu(y, k[0]))}));
                }
                W = ker(W, I);
            }
            int ex_ = W.size() - t.h1(W);
            if (ex_ < 1) continue;
            int lo = 0;
            for (int z : A[0]) {
                if (cp == 1 && count(us.begin(), us.end(), mp(z))) continue;
                M E;
                for (auto &v : W) E.push_back(co(t.ev(v, z)));
                lo += rk(E) < 2 * c;
            }
            bool f = lo > (cp > 1 ? j - 2 : 0);
            if (ex_ > th)
                n++, b += f, mx = max(mx, lo);
            else if (ex_ == th)
                e++, eb += f;
            if (f) top = max(top, ex_);
        }
        printf(
            "above th %ld cases, %ld fail, most thin points %d; at th %ld cases, %ld not thick; th %d, largest excess seen not thick %d\n",
            n, b, mx, e, eb, th, top);
    }
    if (md == "sets") {
        int n = p, Aa = d + j;
        V xs(n);
        iota(xs.begin(), xs.end(), 0);
        long c1 = 0, c2 = 0, c3 = 0, c4 = 0, c5 = 0, b1 = 0, b2 = 0, b3 = 0, b4 = 0, b5 = 0, t1 = 0, t2 = 0, t3 = 0;
        for (int it = 0; it < tr; it++) {
            M U = table(xs);
            for (int e = 0; e < l; e++) xi[e] = A[e][R(A[e].size())], al[e] = R(4) ? R(q) : R(2);
            auto sub = [&](int m) {
                V y;
                M S(w);
                for (int k = 0; k < n; k++)
                    if (m >> k & 1) {
                        y.push_back(k);
                        for (int i = 0; i < w; i++) S[i].push_back(U[i][k]);
                    }
                return Tb(y, S);
            };
            {
                int m = 0;
                while (__builtin_popcount(m) < Aa) m |= 1 << R(n);
                Tb t = sub(m);
                M W = t.cut(t.B, t.h1(t.B) - 1);
                for (int e = 0; e < l; e++) {
                    auto k = t.th(W[0], xi[e], al[e]);
                    vv[e] = k[0] && R(5) ? mu(k[1], pw(k[0], q - 2)) : R(q);
                }
            }
            vector<signed char> rank(1 << n, -1), two(1 << n, 0);
            vector<M> Nn(1 << n);
            for (int m = 0; m < 1 << n; m++) {
                int s = __builtin_popcount(m);
                if (s <= d || s > Aa) continue;
                Tb t = sub(m);
                T = &t;
                Nn[m] = ker(t.B, img(t.B, 0));
                rank[m] = t.j - Nn[m].size();
                two[m] = t.r2(Nn[m]);
                for (int i = 0; i < t.j; i++) {
                    M Wi = t.cut(t.B, t.j - 1 - i);
                    if (t.r2(Wi)) {
                        c5++;
                        if ((int)Wi.size() > 2 * i + 2 - t.j) b5++;
                    }
                }
            }
            map<pair<V, int>, M> I;
            for (int m = 0; m < 1 << n; m++)
                if (__builtin_popcount(m) == Aa) {
                    int nu = rank[m];
                    vector<V> k(j + 1, V(2, 0));
                    for (int s = m; s; s = (s - 1) & m) {
                        int e = __builtin_popcount(s) - d;
                        if (e < 1) continue;
                        if (rank[s] == e) k[e][0]++;
                        if (rank[s] == nu && two[s]) k[e][1]++;
                    }
                    for (int r = 1; r <= nu; r++) {
                        c1++;
                        b1 += k[r][0] < C(Aa - r, d);
                        t1 += k[r][0] == C(Aa - r, d);
                    }
                    if (nu == j) continue;
                    if (two[m]) {
                        if (nu > j - 2) b2++;
                        for (int e = nu + 2; e <= j; e++) {
                            c2++;
                            b2 += k[e][1] < C(Aa - nu - 2, j - e);
                            t2 += e < j && k[e][1] == C(Aa - nu - 2, j - e);
                        }
                        continue;
                    }
                    Tb t = sub(m);
                    T = &t;
                    V v = Nn[m][0];
                    int N = t.N; // divide by the gcd
                    auto get = [&](int i) {
                        return i ? V(v.begin() + j + (i - 1) * N, v.begin() + j + i * N) : V(v.begin(), v.begin() + j);
                    };
                    auto md_ = [&](V a, V b, V *qq) {
                        int db = dg(&b[0], b.size());
                        V o(a.size(), 0);
                        for (int e = a.size() - 1; e >= db; e--) {
                            int f = a[e] * iv[b[db]] % p;
                            o[e - db] = f;
                            for (int y = 0; y <= db; y++) a[e - db + y] = (a[e - db + y] + (p - f) * b[y]) % p;
                        }
                        if (qq) *qq = o;
                        return a;
                    };
                    V G = get(0);
                    for (int i = 1; i <= w; i++) {
                        V b = get(i);
                        while (dg(&b[0], b.size()) >= 0) {
                            V r = md_(G, b, 0);
                            G = b;
                            b = r;
                        }
                    }
                    V f;
                    for (int i = 0; i <= w; i++) {
                        V o;
                        md_(get(i), G, &o);
                        f.insert(f.end(), o.begin(), o.end());
                    }
                    int s = iv[f[dg(&f[0], j)]];
                    for (auto &y : f) y = y * s % p;
                    v = f;
                    int un = 0;
                    for (int k2 = 0; k2 < n; k2++)
                        if (m >> k2 & 1)
                            for (int i = 0; i < w; i++)
                                if (evB(get(i + 1), k2) != evB(get(0), k2) * U[i][k2] % p) un |= 1 << k2;
                    set<int> J;
                    for (int e = 0; e < l; e++) {
                        auto k2 = t.th(v, xi[e], al[e]);
                        if (k2[1] != mu(vv[e], k2[0])) J.insert(mp(xi[e]));
                    }
                    int lo = t.norm(v) + __builtin_popcount(un) + c * J.size();
                    c3++;
                    b3 += nu < lo;
                    t3 += nu == lo;
                    M Im = img(t.B, 0);
                    for (auto &y : Im) {
                        V k2;
                        for (int e = 0; e < l; e++) {
                            int z = 0, zz = 1;
                            for (int i = c; i--;) z = z * p + y[e * c + i];
                            for (int o = 0; o < n; o++)
                                if (m >> o & 1) zz = mu(zz, sb(xi[e], o));
                            k2.push_back(mu(z, pw(zz, q - 2)));
                        }
                        y = co(k2);
                    }
                    rref(Im);
                    auto key = make_pair(v, un);
                    if (I.count(key))
                        c4++, b4 += I[key] != Im;
                    else
                        I[key] = Im;
                }
        }
        printf(
            "rank sets %ld/%ld (attained %ld); good sets %ld/%ld (%ld); rank>=norm+u+ord %ld/%ld (equal %ld); image depends on (phi,U) %ld/%ld; dim<=2i+2-j %ld/%ld\n",
            b1, c1, t1, b2, c2, t2, b3, c3, t3, b4, c4, b5, c5);
    }
}
