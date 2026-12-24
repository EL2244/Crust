// g++ -O2 -o exhaustive exhaustive.cpp
// Exact test of the rank lemma and the pin theorem over F=GF(2^L): ALL (xi,phi,y0), ALL (theta,psi,y') (up to units),
// ALL gamma; r=2; at most maxP point sets. xi has degree t; the heavy and the light term of eps_pin are counted apart,
// on the candidates of the point set; |R'| <= 256. usage: exhaustive L t k k2 t0 a n short maxP seed x1..xn   (short =
// 1: phi = (1, xi^(k+2 t0-2)))
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef vector<int> V;
int L, q, t, k, kap, k2, t0, a, n, SH, Dp = 2;
struct GF {
    int m, N;
    V ex, lg;
    void init(int mm) {
        m = mm;
        N = 1 << m;
        for (int p = N + 1; p < 2 * N; p += 2) {
            ex.assign(2 * N, 0);
            lg.assign(N, -1);
            int x = 1, i = 0;
            for (; i < N - 1; i++) {
                if (lg[x] >= 0) break;
                lg[x] = i;
                ex[i] = x;
                x <<= 1;
                if (x & N) x ^= p;
            }
            if (i == N - 1 && x == 1) {
                for (i = 0; i < N; i++) ex[N - 1 + i] = ex[i % (N - 1)];
                return;
            }
        }
        abort();
    }
    inline int mul(int x, int y) const { return x && y ? ex[lg[x] + lg[y]] : 0; }
    inline int inv(int x) const { return ex[(N - 1 - lg[x]) % (N - 1)]; }
    int pw(int x, long e) const { return x ? ex[(lg[x] * e) % (N - 1)] : 0; }
};
GF F, K0, K1;
V e0, e1;
V embed(GF &K) {
    int st = (K.N - 1) / (q - 1);
    for (int j = 1; j < q; j++) {
        V e(q, 0);
        for (int i = 0; i < q - 1; i++) e[F.ex[i]] = K.ex[(long)i * j * st % (K.N - 1)];
        bool ok = 1;
        for (int x = 0; x < q; x++)
            for (int y = 0; y < q; y++)
                if (e[x ^ y] != (e[x] ^ e[y])) ok = 0;
        set<int> s(e.begin(), e.end());
        if (ok && (int)s.size() == q) return e;
    }
    abort();
}
void tr(V &f) {
    while (f.size() && !f.back()) f.pop_back();
}
V pm(const V &f, const V &g) {
    if (f.empty() || g.empty()) return {};
    V o(f.size() + g.size() - 1, 0);
    for (size_t i = 0; i < f.size(); i++)
        for (size_t j = 0; j < g.size(); j++) o[i + j] ^= F.mul(f[i], g[j]);
    tr(o);
    return o;
}
V pa(V f, const V &g) {
    if (f.size() < g.size()) f.resize(g.size());
    for (size_t i = 0; i < g.size(); i++) f[i] ^= g[i];
    tr(f);
    return f;
}
pair<V, V> dm(V f, const V &g) {
    V Q(f.size() + 1, 0);
    int iv = F.inv(g.back());
    while (f.size() >= g.size()) {
        int c = F.mul(f.back(), iv), d = f.size() - g.size();
        Q[d] = c;
        for (size_t i = 0; i < g.size(); i++) f[i + d] ^= F.mul(c, g[i]);
        tr(f);
    }
    tr(Q);
    return {Q, f};
}
V gc(V f, V g) {
    while (g.size()) {
        V r = dm(f, g).second;
        f = g;
        g = r;
    }
    return f;
}
int ev(const V &f, int x) {
    int o = 0;
    for (int i = f.size() - 1; i >= 0; i--) o = F.mul(o, x) ^ f[i];
    return o;
}
double C(int n, int k) {
    if (k < 0 || k > n) return 0;
    double o = 1;
    for (int i = 0; i < k; i++) o = o * (n - i) / (i + 1);
    return o;
}
// R' = K1[th]/(th^k2-zeta), element packed k2 digits of 2L bits
int B1, zeta;
inline int rmul(int x, int y) {
    int m = K1.N - 1, o[6] = {0};
    for (int i = 0; i < k2; i++)
        for (int j = 0; j < k2; j++) o[i + j] ^= K1.mul(x >> (B1 * i) & m, y >> (B1 * j) & m);
    int r = 0;
    for (int i = 0; i < k2; i++) r |= (o[i] ^ (i + k2 < 2 * k2 - 1 ? K1.mul(o[i + k2], zeta) : 0)) << (B1 * i);
    return r;
}
const int MW = 74;
int NW;
struct BS {
    u64 w[MW];
    void z() { memset(w, 0, sizeof w); }
    bool g(int i) const { return w[i >> 6] >> (i & 63) & 1; }
    void s(int i) { w[i >> 6] |= 1ULL << (i & 63); }
};
V X;
vector<V> lam;
V sup;
vector<u64> zob;
V Es;
vector<u64> fmask;
vector<BS> fker;
int NL, d;
V tv;
const int NE = 3;
struct Cand {
    int sig, u, al, agree, l0;
    double w[NE + 1];
};
vector<Cand> cs;
V cid;
struct Info {
    V mem;
    int dim;
    vector<int> cls, rho; /*per E: -1 full,-2 split, else cand*/
    map<u64, double> h[NE + 1];
};
unordered_map<u64, Info> memo;
double mx[9][NE + 1];
long cnt[9], nfalse, namb;
long viol = 0;
int dimOf(int c) {
    int D = 0, s = 0;
    while (s < c) {
        s = s * q + 1;
        D++;
    }
    assert(s == c);
    return D;
}
double pr(Info &I, int e, u64 m) {
    double s = 0;
    for (auto &x : I.h[e])
        if (x.first & m) s += x.second;
    return s;
}
void up(int i, int e, double p, double b) {
    if (p > 0) {
        cnt[i]++;
        double r = p / b;
        if (r > mx[i][e]) mx[i][e] = r;
        if (r > 1 + 1e-9) viol++;
    }
}
Info &info(const V &mem) {
    u64 h = 0;
    for (int i : mem) h ^= zob[i];
    auto it = memo.find(h);
    if (it != memo.end()) return it->second;
    Info &I = memo[h];
    I.mem = mem;
    I.dim = dimOf(mem.size());
    BS b;
    b.z();
    for (int i : mem) b.s(i);
    auto rk = [&](int S) {
        int c = 0;
        for (int i : mem)
            if (!(sup[i] & ~S)) c++;
        return __builtin_popcount(S) - kap - dimOf(c);
    };
    map<int, int> canon;
    for (int E : Es) {
        int rho = rk(E), cl = -1;
        if (rho < t0) {
            cl = -3;
            for (int S = E; S; S = (S - 1) & E)
                if (__builtin_popcount(S) == kap + rho && rk(S) == rho) {
                    set<int> ids;
                    for (int x = 0; x < n; x++)
                        if ((E & ~S) >> x & 1) {
                            int c = 0;
                            for (int i : mem)
                                if (!(sup[i] & ~(S | 1 << x))) {
                                    c++;
                                    assert(sup[i] >> x & 1);
                                    ids.insert(cid[i]);
                                }
                            assert(c == 1);
                        }
                    if (ids.size() > 1)
                        cl = -2;
                    else {
                        int p = *ids.begin();
                        assert(p >= 0);
                        int E1 = E & cs[p].agree, u = a - __builtin_popcount(E1);
                        assert(u >= cs[p].u && rk(E1) == rho - u && rho - u >= cs[p].sig);
                        assert(rk(cs[p].agree) == rho - u);
                        if (!b.g(cs[p].l0)) {
                            if (rho - u < cs[p].sig + Dp) {
                                viol++;
                                puts("false-case bound violated");
                            }
                            nfalse++;
                        }
                        if (cl == -3)
                            cl = p;
                        else if (cl >= 0 && cl != p) {
                            namb++;
                            cl = -4;
                        }
                    }
                }
            assert(cl != -3);
        }
        I.cls.push_back(cl);
        I.rho.push_back(rho);
    }
    double tot = pow(q, d - I.dim);
    I.h[1][~0ULL] = 1 / tot;
    int c = 0;
    for (size_t f = 0; f < fker.size(); f++) {
        bool ok = 1;
        for (int w = 0; w < NW; w++)
            if (b.w[w] & ~fker[f].w[w]) {
                ok = 0;
                break;
            }
        if (ok) {
            c++;
            if (fmask[f]) I.h[1][fmask[f]] += (q - 1) / tot;
        }
    }
    assert(dimOf(c) == d - I.dim);
    for (int e = 2; e <= NE; e++)
        for (auto &x : I.h[e - 1])
            for (auto &y : I.h[1])
                if (x.first & y.first) I.h[e][x.first & y.first] += x.second * y.second;
    return I;
}
struct N0 {
    V sv;
    bitset<256> A;
    double B0[NE + 1];
    vector<array<double, NE + 1>> Bp;
};
int main(int c, char **v) {
    L = atoi(v[1]);
    t = atoi(v[2]);
    k = atoi(v[3]);
    k2 = atoi(v[4]);
    t0 = atoi(v[5]);
    a = atoi(v[6]);
    n = atoi(v[7]);
    SH = atoi(v[8]);
    int maxP = atoi(v[9]);
    mt19937_64 rg(atoi(v[10]));
    for (int i = 0; i < n; i++) X.push_back(atoi(v[11 + i]));
    q = 1 << L;
    kap = k - 1;
    d = n - kap;
    F.init(L);
    K0.init(L * t);
    K1.init(L * 2);
    B1 = 2 * L;
    e0 = embed(K0);
    e1 = embed(K1);
    // first k points must have distinct x. Lambda: free coords kap..n-1
    vector<V> bas;
    for (int j = kap; j < n; j++) {
        V l(n, 0);
        l[j] = 1;
        for (int i = 0; i < kap; i++) {
            int z = 1;
            for (int m = 0; m < kap; m++)
                if (m != i) z = F.mul(z, F.mul(X[j] ^ X[m], F.inv(X[i] ^ X[m])));
            l[i] = z;
        }
        bas.push_back(l);
    }
    vector<V> pts;
    for (long u = 1; u < (1L << (L * d)); u++) {
        V z(d);
        int f = 0;
        for (int i = 0; i < d; i++) {
            z[i] = u >> (L * i) & (q - 1);
            if (!f) f = z[i];
        }
        if (f == 1) pts.push_back(z);
    }
    NL = pts.size();
    NW = (NL + 63) / 64;
    assert(NW <= MW);
    for (auto &z : pts) {
        V l(n, 0);
        for (int i = 0; i < d; i++)
            for (int j = 0; j < n; j++) l[j] ^= F.mul(z[i], bas[i][j]);
        int s = 0;
        for (int j = 0; j < n; j++)
            if (l[j]) s |= 1 << j;
        lam.push_back(l);
        sup.push_back(s);
        zob.push_back(rg());
    }
    tv.assign(1 << n, 1);
    for (int S = 0; S < 1 << n; S++) {
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++)
                if ((S >> i & 1) && (S >> j & 1) && X[i] == X[j]) tv[S] = 0;
        if (tv[S] && __builtin_popcount(S) == a) Es.push_back(S);
    }
    assert(Es.size() <= 63);
    for (auto &f : pts) {
        BS b;
        b.z();
        for (int i = 0; i < NL; i++) {
            int s = 0;
            for (int j = 0; j < d; j++) s ^= F.mul(f[j], pts[i][j]);
            if (!s) b.s(i);
        }
        u64 m = 0;
        for (size_t e = 0; e < Es.size(); e++) {
            bool ok = 1;
            for (int i = 0; i < NL; i++)
                if (!(sup[i] & ~Es[e]) && !b.g(i)) {
                    ok = 0;
                    break;
                }
            if (ok) m |= 1ULL << e;
        }
        fker.push_back(b);
        fmask.push_back(m);
    }
    V xis;
    long nxi = 0;
    for (int x = 1; x < K0.N; x++) {
        int y = x, dg = 0, mn = x;
        do {
            y = K0.pw(y, q);
            dg++;
            mn = min(mn, y);
        } while (y != x);
        if (dg == t) {
            nxi++;
            if (mn == x) xis.push_back(x);
        }
    }
    // point sets: (v1,v2) zero on first k points
    int m_ = n - k;
    vector<pair<long, long>> Ps;
    long Q = 1L << (L * m_);
    if (!SH) {
        auto lead = [&](long u) {
            for (int i = 0; i < m_; i++)
                if (u >> (L * i) & (q - 1)) return i;
            return 99;
        };
        for (long u = 0; u < Q; u++) {
            int i = lead(u);
            if (u && (u >> (L * i) & (q - 1)) != 1) continue;
            Ps.push_back({u, 0});
            if (u)
                for (long w = 1; w < Q; w++) {
                    int j = lead(w);
                    if (j > i && (w >> (L * j) & (q - 1)) == 1 && !(u >> (L * j) & (q - 1))) Ps.push_back({u, w});
                }
        }
    } else
        for (long u = 0; u < Q; u++)
            for (long w = 0; w < Q; w++) Ps.push_back({u, w});
    size_t allP = Ps.size();
    if ((int)Ps.size() > maxP) {
        shuffle(Ps.begin(), Ps.end(), rg);
        Ps.resize(maxP);
    }
    int M = k + 2 * t0 - 2;
    double qt = pow(q, t), pc = SH ? 2. * M / nxi : (k + 2 * t0 - 3.) / nxi + 1 / qt, pl = SH ? 2. * M / nxi : 1 / qt;
    long done = 0, nonvac = 0;
    for (auto P : Ps) {
        V v1(n, 0), v2(n, 0);
        for (int i = 0; i < m_; i++)
            v1[k + i] = P.first >> (L * i) & (q - 1), v2[k + i] = P.second >> (L * i) & (q - 1);
        bool dup = 0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++)
                if (X[i] == X[j] && v1[i] == v1[j] && v2[i] == v2[j]) dup = 1;
        if (dup) continue;
        done++;
        memo.clear();
        cs.clear();
        cid.assign(NL, -1);
        map<vector<V>, int> ids;
        for (int i = 0; i < NL; i++)
            if (tv[sup[i]]) {
                V p, g1, g2;
                for (int j = 0; j < n; j++)
                    if (lam[i][j]) {
                        V Z = {lam[i][j]};
                        for (int m = 0; m < n; m++)
                            if (m != j && lam[i][m]) Z = pm(Z, {X[m], 1});
                        p = pa(p, Z);
                        g1 = pa(g1, pm(Z, {v1[j]}));
                        g2 = pa(g2, pm(Z, {v2[j]}));
                    }
                V h = gc(gc(p, g1), g2);
                p = dm(p, h).first;
                V s = {F.inv(p.back())};
                p = pm(p, s);
                g1 = pm(dm(g1, h).first, s);
                g2 = pm(dm(g2, h).first, s);
                auto it = ids.find({p, g1, g2});
                if (it == ids.end()) {
                    Cand cd;
                    cd.sig = max({(int)p.size() - 1, (int)g1.size() - k, (int)g2.size() - k});
                    cd.agree = 0;
                    for (int j = 0; j < n; j++) {
                        int z = ev(p, X[j]);
                        if (F.mul(z, v1[j]) == ev(g1, X[j]) && F.mul(z, v2[j]) == ev(g2, X[j])) cd.agree |= 1 << j;
                    }
                    assert(tv[cd.agree]);
                    cd.al = __builtin_popcount(cd.agree);
                    cd.u = max(0, a - cd.al);
                    cd.l0 = -1;
                    for (int e = 1; e <= NE; e++)
                        cd.w[e] = cd.sig + cd.u < t0 ? pow(q, -e * (cd.sig + cd.u)) * pow(n, cd.u) / tgamma(cd.u + 1) *
                                                           exp(n / pow(q, e))
                                                     : 0;
                    it = ids.insert({{p, g1, g2}, cs.size()}).first;
                    cs.push_back(cd);
                }
                cid[i] = it->second;
                if (h.size() == 1) cs[cid[i]].l0 = i;
            }
        map<pair<int, int>, int> Nc;
        V real;
        for (size_t i = 0; i < cs.size(); i++)
            if (cs[i].w[1] > 0) {
                assert(cs[i].l0 >= 0);
                Nc[{cs[i].sig, cs[i].u}]++;
                real.push_back(i);
            }
        for (auto &x : Nc) {
            int s = x.first.first, u = x.first.second;
            up(0, 1, x.second, pow(q, s + 1) / (q - 1) * C(n, k + s) / C(a - u, k + s));
        }
        // all N1
        unordered_map<u64, BS> N1;
        int RN = 1 << (B1 * k2);
        assert(RN <= 256);
        for (zeta = 1; zeta < K1.N; zeta++) {
            int z2 = K1.pw(zeta, q);
            if (z2 <= zeta) continue;
            int th = k2 == 1 ? zeta : 1 << B1;
            V iv(n);
            for (int j = 0; j < n; j++) {
                int x = e1[X[j]] ^ th;
                iv[j] = -1;
                for (int y = 0; y < RN; y++)
                    if (rmul(x, y) == 1) iv[j] = y;
                assert(iv[j] >= 0);
            }
            V Pl(NL), G1(NL), G2(NL);
            V inv(RN, -1);
            for (int x = 0; x < RN; x++)
                for (int y = 0; y < RN; y++)
                    if (rmul(x, y) == 1) inv[x] = y;
            for (int i = 0; i < NL; i++)
                for (int j = 0; j < n; j++) {
                    Pl[i] ^= rmul(e1[lam[i][j]], iv[j]);
                    G1[i] ^= rmul(e1[F.mul(lam[i][j], v1[j])], iv[j]);
                    G2[i] ^= rmul(e1[F.mul(lam[i][j], v2[j])], iv[j]);
                }
            vector<pair<int, int>> ps;
            V nu;
            for (int x = 0; x < RN; x++)
                if (inv[x] < 0) nu.push_back(x);
            for (int x = 0; x < RN; x++) ps.push_back({1, x});
            for (int x : nu) ps.push_back({x, 1});
            for (int x : nu)
                for (int y : nu) ps.push_back({x, y});
            vector<unordered_map<int, V>> pre(NL);
            for (int i = 0; i < NL; i++)
                if (inv[Pl[i]] < 0)
                    for (int y = 0; y < RN; y++) pre[i][rmul(y, Pl[i])].push_back(y);
            vector<V> gr(RN);
            for (auto s : ps) {
                V tc;
                for (int i = 0; i < NL; i++) {
                    int nm = rmul(s.first, G1[i]) ^ rmul(s.second, G2[i]);
                    if (inv[Pl[i]] >= 0) {
                        int y = rmul(nm, inv[Pl[i]]);
                        if (gr[y].empty()) tc.push_back(y);
                        gr[y].push_back(i);
                    } else {
                        auto it = pre[i].find(nm);
                        if (it != pre[i].end())
                            for (int y : it->second) {
                                if (gr[y].empty()) tc.push_back(y);
                                gr[y].push_back(i);
                            }
                    }
                }
                for (int y : tc) {
                    u64 h = 0;
                    for (int i : gr[y]) h ^= zob[i];
                    if (!N1.count(h)) {
                        BS b;
                        b.z();
                        for (int i : gr[y]) b.s(i);
                        N1[h] = b;
                    }
                    gr[y].clear();
                }
            }
        }
        {
            BS b;
            b.z();
            N1[0] = b;
        }
        double T1[NE + 1];
        for (int e = 1; e <= NE; e++) T1[e] = C(n, kap) * C(n, t0) / C(a, kap) * pow(q, -e * t0);
        unordered_map<u64, N0> M0;
        auto n0 = [&](u64 h, const V &mem) -> N0 & {
            auto it = M0.find(h);
            if (it != M0.end()) return it->second;
            N0 &R = M0[h];
            BS b;
            b.z();
            for (int i : mem) b.s(i);
            for (int p : real)
                if (b.g(cs[p].l0)) R.sv.push_back(p);
            for (int S = 0; S < 1 << n; S++) {
                int rho = __builtin_popcount(S) - kap;
                if (!tv[S] || rho < 0 || rho >= t0) continue;
                bool df = 0;
                vector<pair<int, int>> l;
                for (int i : mem) {
                    int o = sup[i] & ~S;
                    if (o && !(o & (o - 1)) && tv[S | o]) l.push_back({o, cid[i]});
                }
                for (auto &x : l) {
                    for (auto &y : l)
                        if (x.first != y.first && x.second != y.second && tv[x.first | y.first]) {
                            df = 1;
                            break;
                        }
                    if (df) break;
                }
                if (df) R.A[S] = 1;
            }
            double As[NE + 1] = {0};
            for (int S = 0; S < 1 << n; S++)
                if (R.A[S])
                    for (int e = 1; e <= NE; e++) As[e] += pow(q, -e * (__builtin_popcount(S) - kap));
            R.Bp.assign(R.sv.size(), {});
            for (int e = 0; e <= NE; e++) R.B0[e] = 0;
            set<u64> seen;
            auto go = [&](const V &m2) {
                u64 hh = 0;
                for (int i : m2) hh ^= zob[i];
                if (!seen.insert(hh).second) return;
                Info &I = info(m2);
                u64 mf = 0, ms = 0, all = (1ULL << Es.size()) - 1;
                map<int, u64> mo;
                for (size_t e = 0; e < Es.size(); e++) {
                    int cl = I.cls[e];
                    if (cl == -1)
                        mf |= 1ULL << e;
                    else if (cl == -2)
                        ms |= 1ULL << e;
                    else if (cl >= 0) {
                        mo[cl] |= 1ULL << e;
                        assert(b.g(cs[cl].l0));
                    }
                }
                for (int e = 1; e <= NE; e++) {
                    up(1, e, pr(I, e, mf), T1[e]);
                    up(2, e, pr(I, e, ms), As[e]);
                    R.B0[e] = max(R.B0[e], pr(I, e, all));
                    for (auto &x : mo) {
                        bool tru = find(m2.begin(), m2.end(), cs[x.first].l0) != m2.end();
                        up(tru ? 3 : 4, e, pr(I, e, x.second), cs[x.first].w[e] * (tru ? 1 : pow(q, -e * Dp)));
                    }
                    double sw = 0;
                    for (int p : R.sv) sw += cs[p].w[e];
                    up(5, e, pr(I, e, all), T1[e] + As[e] + sw);
                    for (size_t j = 0; j < R.sv.size(); j++) {
                        int p = R.sv[j];
                        bool tru = find(m2.begin(), m2.end(), cs[p].l0) != m2.end();
                        double z = pr(I, e, tru && mo.count(p) ? all & ~mo[p] : all);
                        R.Bp[j][e] = max(R.Bp[j][e], z);
                        up(5, e, z, T1[e] + As[e] + sw - cs[p].w[e] * (1 - pow(q, -e * Dp)));
                    }
                }
            };
            if (mem.size() <= 1) {
                go(mem);
                go({});
            } else
                for (auto &x : N1) {
                    V m2;
                    for (int i : mem)
                        if (x.second.g(i)) m2.push_back(i);
                    go(m2);
                }
            return R;
        };
        // thresholds
        vector<double> W0[NE + 1];
        for (int e = 1; e <= NE; e++) {
            set<double> s;
            for (int p : real) s.insert(cs[p].w[e]);
            for (double x : {.3, .1, .03, .01, .003}) s.insert(x);
            for (double x : s) {
                bool ok = x < .5;
                for (int p : real)
                    if (cs[p].w[e] > x && cs[p].sig >= Dp) ok = 0;
                if (ok) W0[e].push_back(x);
            }
        }
        vector<double> AL = {.5, .25, .1, .03, .01, .003};
        vector<vector<double>> bad[NE + 1];
        for (int e = 1; e <= NE; e++) bad[e].assign(W0[e].size(), vector<double>(AL.size(), 0));
        vector<double> EA(t0, 0);
        map<pair<int, int>, double> col;
        vector<u64> acc(K0.N, 0);
        V head(K0.N, -1), nx(NL);
        unordered_map<u64, vector<double>> wv;
        for (int xi : xis) {
            V iv(n), s1(NL), s2(NL);
            for (int j = 0; j < n; j++) iv[j] = K0.inv(e0[X[j]] ^ xi);
            V isz(NL);
            for (int i = 0; i < NL; i++) {
                int p = 0, g = 0, h = 0;
                for (int j = 0; j < n; j++) {
                    p ^= K0.mul(e0[lam[i][j]], iv[j]);
                    g ^= K0.mul(e0[F.mul(lam[i][j], v1[j])], iv[j]);
                    h ^= K0.mul(e0[F.mul(lam[i][j], v2[j])], iv[j]);
                }
                isz[i] = !p;
                if (p) {
                    p = K0.inv(p);
                    g = K0.mul(g, p);
                    h = K0.mul(h, p);
                }
                s1[i] = g;
                s2[i] = h;
            }
            int lo = SH ? K0.pw(xi, M) : -2, hi = SH ? lo : K0.N - 1;
            for (int ph = lo; ph <= hi; ph++) {
                double wt = (SH ? 1. : ph == -2 ? 1 / qt / qt : (qt - 1) / qt / qt) / xis.size();
                V base, tc;
                u64 hb = 0;
                for (int i = 0; i < NL; i++) {
                    int y = ph == -2 ? 0 : ph == -1 ? s2[i] : s1[i] ^ K0.mul(ph, s2[i]);
                    if (isz[i]) {
                        if (!y) base.push_back(i), hb ^= zob[i];
                        continue;
                    }
                    if (head[y] < 0) tc.push_back(y);
                    nx[i] = head[y];
                    head[y] = i;
                    acc[y] ^= zob[i];
                }
                bitset<256> A;
                double val[NE + 1][40] = {{0}};
                auto use = [&](u64 h, int y) {
                    auto it = wv.find(h);
                    N0 *R;
                    if (it == wv.end()) {
                        V mem = base;
                        if (y >= 0)
                            for (int i = head[y]; i >= 0; i = nx[i]) mem.push_back(i);
                        R = &n0(h, mem);
                        vector<double> z;
                        for (int e = 1; e <= NE; e++)
                            for (double w0 : W0[e]) {
                                int hv = 0, j0 = 0;
                                for (size_t j = 0; j < R->sv.size(); j++)
                                    if (cs[R->sv[j]].w[e] > w0) hv++, j0 = j;
                                z.push_back(hv > 1 ? 9 : hv ? R->Bp[j0][e] : R->B0[e]);
                            }
                        it = wv.insert({h, z}).first;
                    } else
                        R = &M0[h];
                    A |= R->A;
                    int u = 0;
                    for (int e = 1; e <= NE; e++)
                        for (size_t j = 0; j < W0[e].size(); j++, u++) val[e][j] = max(val[e][j], it->second[u]);
                    if (R->sv.size() > 1 && real.size() < 400)
                        for (int p : R->sv)
                            for (int r : R->sv)
                                if (p < r) col[{p, r}] += wt;
                };
                use(hb, -1);
                for (int y : tc) {
                    if (!(base.empty() && nx[head[y]] < 0 && !tv[sup[head[y]]])) use(acc[y] ^ hb, y);
                }
                for (int y : tc) head[y] = -1, acc[y] = 0;
                if (A.any())
                    for (int S = 0; S < 1 << n; S++)
                        if (A[S]) EA[__builtin_popcount(S) - kap] += wt;
                for (int e = 1; e <= NE; e++)
                    for (size_t j = 0; j < W0[e].size(); j++)
                        for (size_t u = 0; u < AL.size(); u++)
                            if (val[e][j] > T1[e] + AL[u] + 1.62 * W0[e][j] + pow(q, -e * Dp) * exp(n / pow(q, e)))
                                bad[e][j][u] += wt;
            }
        }
        for (int r = 0; r < t0; r++) up(6, min(r + 1, NE), EA[r], C(n, kap + r) * C(n, 2) * pow(q, 2 * r) * pl);
        for (auto &x : col) up(7, 1, x.second, pc);
        for (int e = 1; e <= NE; e++)
            for (size_t j = 0; j < W0[e].size(); j++) {
                double H = 0, sw = 0, sp = 0, w0 = W0[e][j];
                for (int p : real)
                    if (cs[p].w[e] > w0)
                        H++;
                    else
                        sw += cs[p].w[e];
                for (int r = 0; r < t0; r++) sp += C(n, kap + r) * C(n, 2) * pow(q, (2 - e) * r) * pl;
                for (size_t u = 0; u < AL.size(); u++) {
                    double ep = H * H * pc / 2 + sw * sw * pc / w0 / w0 + sp / AL[u],
                           eg = T1[e] + AL[u] + 1.62 * w0 + pow(q, -e * Dp) * exp(n / pow(q, e));
                    if (ep < 1 && eg < 1) {
                        nonvac++;
                        up(8, e, bad[e][j][u], ep);
                    }
                }
            }
    }
    printf("q=%d t=%d k=%d k2=%d t0=%d a=%d n=%d short=%d P %ld of %zu, nonvacuous (w0,al,eta,P) %ld, VIOL %ld\n", q, t,
           k, k2, t0, a, n, SH, done, allP, nonvac, viol);
    const char *nm[] = {"N(sig,u)",        "full",    "split|A", "one true", "one false", "gamma total",
                        "E A_rho(0,1,2+)", "pair pc", "eps_pin"};
    for (int i = 0; i < 9; i++)
        printf("  %-16s cnt %ld max ratio %.3f %.3f %.3f\n", nm[i], cnt[i], mx[i][1], mx[i][2], mx[i][3]);
    printf("  false-case sets %ld, S0-ambiguous pi %ld\n", nfalse, namb);
}
