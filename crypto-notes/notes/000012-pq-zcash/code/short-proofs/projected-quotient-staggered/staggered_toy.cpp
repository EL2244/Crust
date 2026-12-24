// g++ -O2 -std=c++17 staggered_toy.cpp -o staggered_toy
// The proof of the staggered test run as an algorithm on small fields, over all (psi up to scale, v, gamma1, g1) and
// all M or the first nM; the second projection over all gamma2, for sampled states and adaptive claims. usage:
// staggered_toy p e w k A n rho ep tables seed [nM (0=all, -1 counts only)] [ctl]   p is the field size Q; README.md
// explains the other letters and the output. ctl makes one step wrong on purpose, as a control: 1 divides a plane's
// probability by Q, 2 fixes a plane by one point fewer, 3 divides a false claim's probability by Q, 4 names the
// fraction before g1. A table with more than 260 candidates is redrawn, after the check of its list size.
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> P;
typedef vector<P> V;
typedef double R;
int p, e, w, k, d, A, n, rho, ep, r, Ab, inv[64], ctl;
mt19937_64 g;
int AD[16][16], ML[16][16], NG[16]; // field tables: p prime, or p = 4, 8
int deg(const P &a) {
    int i = a.size() - 1;
    while (i >= 0 && !a[i]) i--;
    return i < 0 ? -99 : i;
}
P tr(P a) {
    while (a.size() && !a.back()) a.pop_back();
    return a;
}
P mul(const P &a, const P &b) {
    if (a.empty() || b.empty()) return {};
    P c(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); i++)
        for (size_t j = 0; j < b.size(); j++) c[i + j] = AD[c[i + j]][ML[a[i]][b[j]]];
    return tr(c);
}
P add(P a, const P &b, int s = 1) {
    if (a.size() < b.size()) a.resize(b.size(), 0);
    for (size_t i = 0; i < b.size(); i++) a[i] = AD[a[i]][s < 0 ? NG[b[i]] : ML[s][b[i]]];
    return tr(a);
}
P dvm(P &a, const P &b) {
    a = tr(a);
    int m = deg(b);
    P q(max(0, (int)a.size() - m), 0);
    for (int i = a.size() - 1; i >= m; i--) {
        int c = ML[a[i]][inv[b[m]]];
        q[i - m] = c;
        for (int j = 0; j <= m; j++) a[i - m + j] = AD[a[i - m + j]][NG[ML[c][b[j]]]];
    }
    a = tr(a);
    return tr(q);
}
P md(P a, const P &b) {
    dvm(a, b);
    return a;
}
P gcd(P a, P b) {
    a = tr(a);
    b = tr(b);
    while (b.size()) {
        a = md(a, b);
        swap(a, b);
    }
    return a;
}
int ev(const P &a, int x) {
    int s = 0;
    for (int i = a.size() - 1; i >= 0; i--) s = AD[ML[s][x]][a[i]];
    return s;
}
P num(long x, int l) {
    P a(l);
    for (auto &c : a) c = x % p, x /= p;
    return tr(a);
}
long pw(int l) {
    long x = 1;
    while (l--) x *= p;
    return x;
}
R C(int a, int b) {
    if (b < 0 || b > a) return 0;
    R x = 1;
    for (int i = 0; i < b; i++) x = x * (a - i) / (i + 1);
    return x;
}
V prim(V v) {
    P h;
    for (auto &a : v) h = gcd(h, a);
    int c = 0;
    for (auto &a : v) {
        a = dvm(a, h);
        if (!c && a.size()) c = inv[a.back()];
    }
    for (auto &a : v)
        for (auto &x : a) x = ML[x][c];
    return v;
}
int nrm(const V &f) {
    int m = deg(f[0]);
    for (int i = 1; i <= w; i++) m = max(m, deg(f[i]) - d);
    return m;
}
V minors(const V &a, const V &b) {
    V m;
    for (int i = 0; i <= w; i++)
        for (int j = i + 1; j <= w; j++) m.push_back(add(mul(a[i], b[j]), mul(a[j], b[i]), -1));
    return m;
}
bool zero(const V &m) {
    for (auto &a : m)
        if (a.size()) return 0;
    return 1;
}
int pdeg(const V &m) {
    int D = -99;
    for (size_t i = 0; i < m.size(); i++) D = max(D, deg(m[i]) - ((int)i < w ? 0 : d));
    return D;
}
P rnd(int l) {
    P a(max(l, 0));
    for (auto &c : a) c = g() % p;
    return tr(a);
}
P invx(int x, const P &M) {
    P a = M;
    a[0] = AD[a[0]][NG[ev(M, x)]];
    P q = dvm(a, {NG[x], 1});
    return mul(q, {inv[ev(M, x)]});
} // 1/(x-X) mod M
// eliminates rows (first c columns), returns rank; rows below the rank hold kernel combinations in the remaining
// columns
int elim(vector<P> &a, int c) {
    int k_ = 0;
    for (int j = 0; j < c && k_ < (int)a.size(); j++) {
        int q = k_;
        while (q < (int)a.size() && !a[q][j]) q++;
        if (q == (int)a.size()) continue;
        swap(a[q], a[k_]);
        int iv = inv[a[k_][j]];
        for (size_t i = k_ + 1; i < a.size(); i++)
            if (a[i][j]) {
                int m = NG[ML[a[i][j]][iv]];
                for (size_t l = j; l < a[i].size(); l++) a[i][l] = AD[a[i][l]][ML[m][a[k_][l]]];
            }
        k_++;
    }
    return k_;
}
map<string, array<R, 3>> st;
void chk(const char *s, R x, R b) {
    auto &y = st[s];
    if (x > 1e-15) y[0]++;
    if (b > 0) y[1] = max(y[1], x / b);
    if (x > b * (1 + 1e-9) + 1e-15) y[2]++;
}
void cnt(const char *s) { st[s][0]++; }
struct Set {
    unsigned m;
    int j;
    vector<int> c;
    vector<P> lam;
    vector<V> bs;
};
struct Fr {
    V f;
    int i, u;
    unsigned F;
    bool cand, low;
};
vector<int> X;
vector<P> U;
vector<Set> S;
vector<Fr> fr;
map<V, int> fid, pid;
vector<int> pD;
int frac(const V &v) {
    V f = prim(v);
    auto it = fid.find(f);
    if (it != fid.end()) return it->second;
    Fr y{f, nrm(f), 0, 0, 0, 0};
    for (int c = 0; c < n; c++) {
        int D = ev(f[0], X[c]), ok = 1;
        for (int i = 0; i < w; i++) ok &= ML[D][U[c][i]] == ev(f[i + 1], X[c]);
        y.F |= ok << c;
    }
    y.u = max(0, A - __builtin_popcount(y.F));
    y.cand = y.i + y.u <= r;
    fr.push_back(y);
    return fid[f] = fr.size() - 1;
}
int plane(const V &a, const V &b) {
    V m = prim(minors(a, b));
    auto it = pid.find(m);
    if (it != pid.end()) return it->second;
    pD.push_back(pdeg(m));
    return pid[m] = pD.size() - 1;
}
V comb(const Set &s, const int *c) {
    V v(w + 1);
    for (int l = 0; l < s.j; l++)
        if (c[l])
            for (int i = 0; i <= w; i++) v[i] = add(v[i], s.bs[l][i], c[l]);
    return v;
}
int main(int c_, char **a_) {
    auto I = [&](int i) { return i < c_ ? atoi(a_[i]) : 0; };
    p = I(1);
    e = I(2);
    w = I(3);
    k = I(4);
    A = I(5);
    n = I(6);
    rho = I(7);
    ep = I(8);
    int nt = I(9);
    g.seed(I(10));
    int nM = I(11);
    ctl = I(12);
    d = k - 1;
    r = rho - 1;
    Ab = A - d;
    for (int a = 0; a < p; a++)
        for (int b = 0; b < p; b++) {
            if (p & 1)
                AD[a][b] = (a + b) % p, ML[a][b] = a * b % p;
            else {
                int m = 0, x = a;
                for (int y = b; y; y >>= 1) {
                    if (y & 1) m ^= x;
                    x <<= 1;
                    if (x & p) x ^= p | 3;
                }
                AD[a][b] = a ^ b;
                ML[a][b] = m;
            }
            if (!AD[a][b]) NG[a] = b;
            if (ML[a][b] == 1) inv[a] = b;
        }
    R Q = p, cq = Q / (Q - 1);
    long qe = pw(e), qd = pw(d);
    auto irr = [&](int l) {
        V o;
        for (long x = 0; x < pw(l); x++) {
            P M = num(x, l);
            M.resize(l + 1, 0);
            M[l] = 1;
            bool ok = 1;
            for (int a = 0; a < p; a++) ok &= ev(M, a) != 0;
            if (ok) o.push_back(M);
        }
        return o;
    };
    V Ms = irr(e), M2 = irr(2);
    R nA = e * Ms.size();
    auto b = [&](int v) { return C(n, d + v) / C(A - v, d); };
    auto ws = [&](int s, int i, int u) { return C(n, u) * pow(Q, -s * (i + u)); };
    auto Lc = [&](int i, int u) {
        R m = 1e99;
        for (int j = i + 1; j <= min(2 * i + 1, Ab - u); j++)
            m = min(m, (pow(Q, 2 * i + 2 - j) - 1) / (Q - 1) * C(n, d + j) / C(A - u, d + j));
        return m;
    };
    for (int t = 0; t < nt; t++) {
        X.clear();
        U.clear();
        S.clear();
        fr.clear();
        fid.clear();
        pid.clear();
        pD.clear();
        int mode = t % 6;
        V b0(w), P0(w);
        int dl = g() % 2;
        for (int i = 0; i < w; i++) b0[i] = rnd(dl + 1), P0[i] = rnd(k);
        vector<V> pl;
        for (int l = 0; l < 2 + (int)(g() % 2); l++) {
            int i = g() % (r + 1);
            V f(w + 1);
            f[0] = rnd(i);
            f[0].resize(i + 1, 0);
            f[0][i] = 1;
            P h = mode == 3 ? mul(Ms[0], rnd(max(1, k + i - e))) : rnd(k + i - dl);
            for (int j = 0; j < w; j++)
                f[j + 1] = mode == 1   ? rnd(k + i)
                           : mode == 3 ? add(mul(f[0], P0[j]), l ? mul(h, rnd(1)) : P{})
                                       : add(mul(f[0], P0[j]), mul(h, b0[j]));
            pl.push_back(f);
        }
        while ((int)X.size() < n) {
            int x = (int)X.size() < p ? X.size() : g() % p;
            P u(w);
            auto &f = pl[mode == 5 ? 0 : g() % pl.size()];
            int D = ev(f[0], x), s = g() % p;
            for (int i = 0; i < w; i++)
                u[i] = mode == 0 || !D || g() % 12 == 0 ? g() % p
                       : mode == 4                      ? AD[ev(P0[i], x)][ML[s][ev(b0[i], x)]]
                                                        : ML[ev(f[i + 1], x)][inv[D]];
            bool dup = 0;
            for (size_t c = 0; c < X.size(); c++) dup |= X[c] == x && U[c] == u;
            if (dup)
                for (auto &y : u) y = g() % p;
            dup = 0;
            for (size_t c = 0; c < X.size(); c++) dup |= X[c] == x && U[c] == u;
            if (!dup) X.push_back(x), U.push_back(u);
        }
        for (unsigned m = 0; m < 1u << n; m++) {
            int z = __builtin_popcount(m);
            if (z <= d || z > A || (nM < 0 && z > d + r + 1)) continue;
            Set s{m, z - d};
            unsigned sx = 0;
            bool ok = 1;
            for (int c = 0; c < n; c++)
                if (m >> c & 1) ok &= !(sx >> X[c] & 1), sx |= 1 << X[c], s.c.push_back(c);
            if (!ok) continue;
            P Z{1};
            for (int c : s.c) Z = mul(Z, {NG[X[c]], 1});
            for (int l = 0; l < s.j; l++) {
                P la;
                V f(w + 1);
                f[0].assign(l + 1, 0);
                f[0][l] = 1;
                for (int c : s.c) {
                    P a = Z, q = dvm(a, {NG[X[c]], 1});
                    int y = ML[inv[ev(q, X[c])]][ev(f[0], X[c])];
                    la.push_back(y);
                    for (int i = 0; i < w; i++) f[i + 1] = add(f[i + 1], q, ML[y][U[c][i]]);
                }
                s.lam.push_back(la);
                s.bs.push_back(f);
            }
            S.push_back(s);
        }
        for (auto &s : S)
            if (s.j <= r + 1)
                for (long x = 1; x < pw(s.j); x++) {
                    P c = num(x, s.j);
                    if (c.back() != 1) continue;
                    c.resize(s.j, 0);
                    frac(comb(s, c.data()));
                }
        int r1 = g() % (rho + 1), n0 = max(0, Ab - ep), r2 = n0 < rho ? n0 + g() % (rho - n0 + 1) : n0, r0 = g() % 2;
        R mu = vector<R>{.02, .1, .3, 1.5}[g() % 4];
        bool lo[8][8];
        R CL = 0, Om = 0, mw = 0, hu = 0;
        for (int u = 0; u <= r; u++) {
            R m = 0;
            for (int i = 0; i + u <= r; i++) {
                lo[i][u] = k + 2 * i + u <= A && g() % 3;
                if (!lo[i][u]) {
                    int j = max(0, k + 2 * i - e);
                    CL += ws(2, i, u) * C(n, j) / C(A - u, j);
                    Om += Lc(i, u) * ws(2, i, u);
                    m = max(m, ws(1, i, u));
                }
            }
            hu += m;
            mw = max(mw, m);
        }
        vector<int> cd, lw;
        map<pair<int, int>, int> ty;
        for (size_t a = 0; a < fr.size(); a++)
            if (fr[a].cand) {
                cd.push_back(a);
                fr[a].low = lo[fr[a].i][fr[a].u];
                if (fr[a].low) lw.push_back(a);
                ty[{fr[a].i, fr[a].u}]++;
            }
        for (auto &[q, c] : ty) chk("list L", c, Lc(q.first, q.second));
        if (cd.size() > 260) {
            t--;
            continue;
        }
        map<pair<int, int>, int> pp;
        auto PL = [&](int a, int c) {
            if (a > c) swap(a, c);
            auto it = pp.find({a, c});
            return it != pp.end() ? it->second : pp[{a, c}] = plane(fr[a].f, fr[c].f);
        };
        // classes of low pairs
        int x1 = 1 + g() % k;
        unsigned long salt = g();
        auto H = [&](initializer_list<int> v) {
            unsigned long h = salt;
            for (int x : v) h = (h ^ x) * 0x9E3779B97F4A7C15UL, h ^= h >> 29;
            return h;
        };
        auto wh = [&](int a) { return min(mu, ws(1, fr[a].i, fr[a].u)) / mu; };
        auto F = [&](int i, int u, int x) {
            return C(n, k + 2 * i - x) / C(A - u - x, k + 2 * i - x) * min(mu, ws(1, i, u)) / mu;
        };
        auto Ft = [&](int i, int x) {
            R s = 0;
            for (int u = 0; i + u <= r; u++)
                if (lo[i][u]) s += F(i, u, x);
            return s;
        };
        struct Pr {
            int f, s, m, cl;
        };
        map<pair<int, int>, Pr> pr;
        map<vector<int>, int> cid;
        vector<R> cb, cr, cs;
        vector<int> cm;
        set<array<int, 3>> seen;
        for (int a : lw)
            for (int c : lw)
                if (a < c) {
                    int D = pD[PL(a, c)], y = __builtin_popcount(fr[a].F & fr[c].F), i = fr[a].i, h = fr[c].i;
                    chk("common points", y + 1, d + i + h - D + 1);
                    if (D < max(i, h)) continue;
                    int B = y >= x1, f = a, s = c;
                    if (i != h && ((i > h) ^ (H({max(i, h), min(i, h), D, B}) >> 7 & 1))) swap(f, s);
                    i = fr[f].i;
                    h = fr[s].i;
                    int u = fr[s].u;
                    vector<int> key{i, h, D, B, u};
                    if (!cid.count(key)) {
                        int x = B ? x1 : 0, ym = B ? d + i + h - D : min(x1 - 1, d + i + h - D), o = A - u - ym,
                            j = 2 * D - i + 1 - (ctl == 2), j2 = max(0, k + 2 * h - D - j),
                            m = o >= j ? 1 + H({i, h, D, B, u, 7}) % 3 : 3;
                        R m1 = Ft(i, 0) * C(n, j) / C(o, j);
                        cid[key] = cb.size();
                        cm.push_back(m);
                        cb.push_back(m == 1   ? m1
                                     : m == 2 ? 2 * m1 * C(n, j2) / C(A - u - j, j2) * wh(s)
                                              : 2 * min(C(n, x) * Ft(i, x) * F(h, u, x), Ft(i, 0) * F(h, u, 0)));
                        cr.push_back(pow(Q, -e - min(D, e) - (ctl == 1)));
                        cs.push_back(0);
                    }
                    int q = cid[key];
                    pr[{a, c}] = {f, s, cm[q], q};
                    if (cm[q] > 1)
                        cs[q] += 2 * wh(f) * wh(s);
                    else if (seen.insert({q, f, PL(a, c)}).second)
                        cs[q] += wh(f);
                }
        for (int a : cd)
            for (int c : cd)
                if (c != a)
                    for (int h : cd)
                        if (h > c && h != a && PL(a, c) != PL(a, h)) {
                            int y = __builtin_popcount(fr[c].F & fr[h].F & ~fr[a].F),
                                m = pD[PL(a, c)] + pD[PL(a, h)] - fr[a].i - (ctl == 2);
                            chk("two planes", y + 1, m + 1);
                            if (y == m && y > 1) cnt("two planes attained");
                        }
        {
            map<pair<int, int>, set<int>> np, nf;
            for (auto &[q, x] : pr) np[{x.f, x.cl}].insert(PL(x.f, x.s)), nf[{x.f, x.cl}].insert(x.s);
            for (auto &[key, q] : cid) {
                int i = key[0], h = key[1], D = key[2],
                    o = A - key[4] - (key[3] ? d + i + h - D : min(x1 - 1, d + i + h - D)),
                    j = 2 * D - i + 1 - (ctl == 2);
                if (o >= j)
                    for (int a : lw)
                        if (np.count({a, q})) {
                            chk("planes per fraction", np[{a, q}].size(), C(n, j) / C(o, j));
                            if (j >= k + 2 * h - D) chk("partners per fraction", nf[{a, q}].size(), C(n, j) / C(o, j));
                        }
            }
        }
        for (int a : lw) {
            map<int, vector<int>> G;
            for (int c : lw)
                if (c != a && pD[PL(a, c)] >= max(fr[a].i, fr[c].i) && __builtin_popcount(fr[a].F & fr[c].F) < x1)
                    G[pD[PL(a, c)]].push_back(c);
            for (auto &[D, v] : G) {
                int h = 0, u = 0;
                for (int c : v) h = max(h, fr[c].i), u = max(u, fr[c].u);
                int j = 2 * D - fr[a].i + 1, o = A - u - min(x1 - 1, d + fr[a].i + h - D),
                    j2 = max(0, k + 2 * h - D - j);
                if (j <= o && j + j2 <= A - u)
                    chk("wide cell partners", v.size(), C(n, j) / C(o, j) * C(n, j2) / C(A - u - j, j2));
            }
        }
        R Pb = 0;
        for (size_t q = 0; q < cb.size(); q++)
            chk(cm[q] == 1 ? "count m1" : cm[q] == 2 ? "count m2" : "count m3", cs[q], cb[q]), Pb += cb[q] * cr[q];
        if (nM < 0) continue;
        long nz = pw(e * w);
        vector<float> Xz(nz);
        vector<vector<int>> fz(nz);
        R EX = 0;
        vector<R> pk(pD.size(), 0);
        for (long z = 0; z < nz; z++) {
            V zz(w);
            long y = z;
            for (auto &a : zz) a = num(y % qe, e), y /= qe;
            map<P, vector<int>> G;
            for (int a : lw) {
                P s;
                for (int i = 0; i < w; i++) s = add(s, mul(zz[i], fr[a].f[i + 1]));
                P q = dvm(s, fr[a].f[0]);
                if (s.empty() && deg(q) < d + e) G[q].push_back(a);
            }
            set<int> fl, ps;
            R x = 0;
            for (auto &[q, v] : G)
                for (int a : v)
                    for (int c : v)
                        if (a < c) {
                            ps.insert(PL(a, c));
                            auto it = pr.find({a, c});
                            if (it == pr.end()) continue;
                            if (it->second.m == 1)
                                fl.insert(it->second.f);
                            else
                                x += 2 * wh(a) * wh(c);
                        }
            for (int a : fl) x += wh(a);
            Xz[z] = x;
            fz[z].assign(fl.begin(), fl.end());
            EX += x / nz;
            for (int q : ps) pk[q] += 1. / nz;
        }
        chk("sum P", EX, Pb);
        for (size_t q = 0; q < pk.size(); q++) chk("plane price", pk[q], pow(Q, -e - min(pD[q], e) - (ctl == 1)));
        R Es0 = 0, Es1 = 0, EsB = 0, EsH = 0;
        int uM = nM ? nM : Ms.size();
        for (int mi = 0; mi < uM; mi++) {
            P M = Ms[mi];
            V ix(p);
            for (int x = 0; x < p; x++) ix[x] = invx(x, M);
            vector<P> fn(qe);
            for (long y = 0; y < qe; y++)
                for (int a = 0; a < e; a++) {
                    P m(a + 1, 0);
                    m[a] = 1;
                    m = md(mul(m, num(y, e)), M);
                    m.resize(e, 0);
                    fn[y].push_back(m[e - 1]);
                }
            vector<int> cls(fr.size(), -1);
            for (int a : cd)
                if (!fr[a].low) {
                    for (int c : cd)
                        if (c < a && cls[c] == c) {
                            V m = minors(fr[a].f, fr[c].f);
                            bool z = 1;
                            for (auto &y : m) z &= md(y, M).empty();
                            if (z) cls[a] = c;
                        }
                    if (cls[a] < 0) cls[a] = a;
                }
            for (long z = 0; z < nz; z++) {
                V ps(w);
                long y = z;
                int f = -1;
                for (int i = 0; i < w; i++) {
                    ps[i] = num(y % qe, e), y /= qe;
                    if (f < 0 && ps[i].size()) f = i;
                }
                if (f >= 0 && ps[f] != P{1}) continue;
                R wt = (z ? qe - 1. : 1.) / nz / uM;
                V pu(n), pP(fr.size());
                for (int c = 0; c < n; c++)
                    for (int i = 0; i < w; i++) pu[c] = add(pu[c], ps[i], U[c][i]);
                for (int a : cd) {
                    for (int i = 0; i < w; i++) pP[a] = add(pP[a], mul(ps[i], fr[a].f[i + 1]));
                    pP[a] = md(pP[a], M);
                }
                vector<long> zi(qe);
                for (long y2 = 1; y2 < qe; y2++) {
                    long s = 0;
                    for (int i = w - 1; i >= 0; i--) {
                        P m = md(mul(ps[i], num(y2, e)), M);
                        long q = 0;
                        for (int a = m.size() - 1; a >= 0; a--) q = q * p + m[a];
                        s = s * qe + q;
                    }
                    zi[y2] = s;
                }
                vector<char> inS(S.size(), 0);
                for (long vv = 0; vv < qe; vv++) {
                    P v = num(vv, e);
                    V q(n);
                    for (int c = 0; c < n; c++) q[c] = md(mul(add(pu[c], v, -1), ix[X[c]]), M), q[c].resize(e, 0);
                    struct It {
                        unsigned m;
                        R p2, w2;
                        int cl;
                    };
                    vector<It> Z, it1, itB;
                    struct As {
                        int s, nu, f;
                    };
                    vector<As> as;
                    bool any = 0;
                    for (int pass = 0; pass < 2 && (pass == 0 || any); pass++)
                        for (size_t si = 0; si < S.size(); si++) {
                            auto &s = S[si];
                            if ((s.j == Ab) != (pass == 0) && pass == 0) continue;
                            if (pass && s.j != rho && (s.j < 2 || s.j > r + 2)) continue;
                            vector<P> a(s.j, P(e+s.j,0));
                            for (int l = 0; l < s.j; l++) {
                                for (size_t c = 0; c < s.c.size(); c++)
                                    for (int x = 0; x < e; x++) a[l][x] = AD[a[l][x]][ML[s.lam[l][c]][q[s.c[c]][x]]];
                                a[l][e + l] = 1;
                            }
                            int nu = elim(a, e), rk = nu < s.j;
                            V v0, v1;
                            if (nu < s.j && (pass ? s.j - nu >= 2 : nu <= r)) {
                                v0 = comb(s, &a[nu][e]);
                                for (int l = nu + 1; l < s.j && rk < 2; l++) {
                                    v1 = comb(s, &a[l][e]);
                                    if (!zero(minors(v0, v1))) rk = 2;
                                }
                            }
                            if (!pass) {
                                as.push_back({(int)si, nu, nu > r ? -2 : rk == 2 ? -1 : frac(v0)});
                                any |= nu <= r || g() % 50 == 0;
                                continue;
                            }
                            if (s.j == rho && nu == rho) Z.push_back({s.m, pow(Q, -rho) / C(A - rho, d), 0, 0});
                            if (rk == 2 && s.j - 2 <= r) {
                                int u = s.j - 2;
                                if (u < r1) inS[si] = 1;
                                if (nu == u) {
                                    R p2 = pow(Q, -u) / C(A - u - 2, d);
                                    if (u < r1)
                                        Z.push_back({s.m, p2, 0, 0});
                                    else
                                        it1.push_back({s.m, p2, p2 * pow(Q, -u), plane(v0, v1)});
                                }
                            }
                        }
                    if (!any) continue;
                    set<pair<int, unsigned>> hi;
                    for (auto &x : as)
                        if (x.f >= 0) {
                            auto &y = fr[x.f];
                            unsigned T = S[x.s].m & ~y.F;
                            chk("whole rank", abs(x.nu - y.i - __builtin_popcount(T)) + !y.cand, 0);
                            if (x.nu >= r2)
                                Z.push_back({S[x.s].m, pow(Q, -Ab), 0, 0});
                            else if (x.nu >= n0)
                                itB.push_back({S[x.s].m, pow(Q, -Ab), pow(Q, -Ab - x.nu), x.f});
                            if (!y.low) {
                                while (__builtin_popcount(T) > y.u) T &= T - 1;
                                hi.insert({x.f, T});
                            }
                        }
                    auto top = [&](vector<It> &x, R &E, const char *nm) {
                        map<int, R> m;
                        R s = 0, s2 = 0, bw = 0;
                        int bc = -1;
                        for (auto &y : x) m[y.cl] += y.w2, s += y.w2;
                        for (auto &[c, y] : m) {
                            s2 += y * y;
                            if (y > bw) bw = y, bc = c;
                        }
                        E += wt * (s * s - s2);
                        chk(nm, s - bw, sqrt(max(0., s * s - s2)) + 1e-12);
                        for (auto &y : x)
                            if (y.cl != bc) Z.push_back(y);
                        return bc;
                    };
                    int p0 = top(it1, Es1, "classes split"), fB = top(itB, EsB, "classes B");
                    vector<int> al;
                    R tot = 0;
                    map<int, R> cw;
                    for (int a : cd)
                        if (!fr[a].low && md(add(mul(v, fr[a].f[0]), pP[a], -1), M).empty())
                            al.push_back(a), tot += ws(2, fr[a].i, fr[a].u), cw[cls[a]] += ws(2, fr[a].i, fr[a].u);
                    R sH = 0, mo = 1e99, Cm = 0;
                    int ba = -1, p1 = -1;
                    for (auto &[c, y] : cw) Cm = max(Cm, y);
                    chk("cluster CL", Cm, CL);
                    for (int a : al) {
                        map<int, R> in;
                        R wa = ws(2, fr[a].i, fr[a].u);
                        for (int c : al)
                            if (c != a) in[PL(a, c)] += ws(2, fr[c].i, fr[c].u);
                        for (int c : al)
                            if (cls[c] != cls[a]) {
                                R o = max(0., tot - wa - in[PL(a, c)]);
                                sH += wa * ws(2, fr[c].i, fr[c].u) * o;
                                if (o < mo) mo = o, ba = a, p1 = PL(a, c);
                            } else if (c != a)
                                cnt("congruent pair");
                    }
                    EsH += wt * sH;
                    chk("triples", min(mo, tot - Cm), cbrt(sH) + 1e-12);
                    if (tot - Cm < mo || g() % 4 == 0) p1 = -1;
                    auto in1 = [&](int a) { return p1 >= 0 && (a == ba || PL(a, ba) == p1); };
                    vector<It> hv;
                    for (auto &[a, T] : hi) {
                        It y{fr[a].F | T, pow(Q, -fr[a].i - fr[a].u), 0, a};
                        hv.push_back(y);
                        if (!in1(a)) Z.push_back(y);
                    }
                    R e0 = 1, eB = 1, eH = 1;
                    vector<R> ph(hv.size(), 1);
                    int pre = -1;
                    for (long y2 = 1; y2 < qe; y2++) {
                        P gm = num(y2, e);
                        if (gm.back() != 1) continue;
                        vector<int> yw(n);
                        for (int c = 0; c < n; c++) {
                            int s = 0;
                            for (int x = 0; x < e; x++) s = AD[s][ML[fn[y2][x]][q[c][x]]];
                            yw[c] = s;
                        }
                        vector<unsigned> ag(qd, 0);
                        for (long h = 0; h < qd; h++) {
                            P g1 = num(h, d);
                            for (int c = 0; c < n; c++) ag[h] |= (ev(g1, X[c]) == yw[c]) << c;
                        }
                        auto ps_ = [&](unsigned m) {
                            for (unsigned a : ag)
                                if (!(m & ~a)) return 1;
                            return 0;
                        };
                        bool E0 = 0, EB = 0, EH = 0;
                        for (auto &y : it1) E0 |= y.cl == p0 && ps_(y.m);
                        for (auto &y : itB) EB |= y.cl == fB && ps_(y.m);
                        for (size_t l = 0; l < hv.size(); l++) ph[l] += (p - 1) * ps_(hv[l].m);
                        for (unsigned a : ag) {
                            set<int> s;
                            for (auto &x : as)
                                if (x.f >= 0 && !fr[x.f].low && in1(x.f) && !(S[x.s].m & ~a)) s.insert(x.f);
                            EH |= s.size() > 1;
                        }
                        e0 += (p - 1) * E0;
                        eB += (p - 1) * EB;
                        eH += (p - 1) * EH;
                        if (E0 || EB || EH) continue;
                        for (unsigned a : ag) {
                            vector<As> in;
                            set<int> L;
                            int sv = -1;
                            for (auto &x : as)
                                if (!(S[x.s].m & ~a)) {
                                    in.push_back(x);
                                    if (x.f >= 0) {
                                        if (fr[x.f].low)
                                            L.insert(x.f);
                                        else if (in1(x.f))
                                            sv = x.f;
                                    }
                                }
                            if (in.empty()) continue;
                            cnt("states");
                            int fs = -1;
                            R W = 0;
                            auto &fl = fz[zi[y2]];
                            for (int x : L) {
                                W += ws(1, fr[x].i, fr[x].u);
                                if (!count(fl.begin(), fl.end(), x) &&
                                    (fs < 0 || ws(1, fr[x].i, fr[x].u) > ws(1, fr[fs].i, fr[fs].u)))
                                    fs = x;
                                for (int y : L)
                                    if (x < y) chk("norm<=degree", max(fr[x].i, fr[y].i) + 1, pD[PL(x, y)] + 1);
                            }
                            if (fs >= 0) W -= ws(1, fr[fs].i, fr[fs].u);
                            if (Xz[zi[y2]] < 1) chk("others<2mu", W, 2 * mu);
                            if (L.size() > 1) cnt("two low alive");
                            if (sv >= 0) cnt("high survivor");
                            if (fs >= 0) {
                                if (pre >= 0 && pre != fs) cnt("name depends on g1");
                                if (pre < 0) pre = fs;
                                if (ctl == 4) fs = pre;
                            }
                            if (g() % (L.size() > 1 || sv >= 0 ? 3 : 40)) continue;
                            R zb = W + (sv >= 0 ? ws(1, fr[sv].i, fr[sv].u) : 0) +
                                   (fs >= 0 ? pow(Q, -min(r0 + 1, 2) - (ctl == 3)) : 0);
                            for (auto &y : Z)
                                if (!(y.m & ~a)) zb += y.p2;
                            if (zb >= 1) continue;
                            for (int cm_ = 0; cm_ < 4; cm_++) {
                                P m1 = M2[g() % M2.size()],
                                  Mp = ep == 2 ? m1 : mul(m1, g() % 2 ? m1 : M2[g() % M2.size()]);
                                V p2(w);
                                P vp;
                                if (cm_)
                                    for (auto &y : p2) y = rnd(ep);
                                int tf = in[g() % in.size()].f;
                                if (cm_ == 3 || tf < 0)
                                    vp = cm_ ? rnd(ep) : P{};
                                else if (cm_) {
                                    P s;
                                    for (int i = 0; i < w; i++) s = add(s, mul(p2[i], fr[tf].f[i + 1]));
                                    for (long y = 0; y < pw(ep); y++)
                                        if (md(add(mul(num(y, ep), fr[tf].f[0]), s, -1), Mp).empty()) {
                                            vp = num(y, ep);
                                            break;
                                        }
                                    if (cm_ == 2) {
                                        P a2 = Mp;
                                        vp = add(vp, md(mul(dvm(a2, m1), {1 + (int)(g() % (p - 1))}), Mp));
                                    }
                                }
                                V qq(n);
                                for (int c = 0; c < n; c++)
                                    if (a >> c & 1) {
                                        P s;
                                        for (int i = 0; i < w; i++) s = add(s, p2[i], U[c][i]);
                                        s = md(mul(add(s, vp, -1), invx(X[c], Mp)), Mp);
                                        s.resize(ep, 0);
                                        qq[c] = q[c];
                                        qq[c].insert(qq[c].end(), s.begin(), s.end());
                                    }
                                bool tru = 0;
                                if (fs >= 0) {
                                    P s = mul(vp, fr[fs].f[0]);
                                    for (int i = 0; i < w; i++) s = add(s, mul(p2[i], fr[fs].f[i + 1]), -1);
                                    tru = md(s, Mp).empty() && fr[fs].i <= r0;
                                }
                                set<vector<P>> bad;
                                for (auto &x : in) {
                                    auto &s = S[x.s];
                                    vector<P> a2(s.j, P(e+ep,0));
                                    for (int l = 0; l < s.j; l++)
                                        for (size_t c = 0; c < s.c.size(); c++)
                                            for (int y = 0; y < e + ep; y++)
                                                a2[l][y] = AD[a2[l][y]][ML[s.lam[l][c]][qq[s.c[c]][y]]];
                                    int rk = elim(a2, e + ep);
                                    if (x.f >= 0 && rk == Ab) cnt("kernel lost");
                                    if (x.f == fs && fs >= 0 && tru && rk < Ab) {
                                        cnt("good sets");
                                        continue;
                                    }
                                    a2.resize(rk);
                                    bad.insert(a2);
                                }
                                long hit = 0, all = pw(e + ep);
                                P gv(e + ep, 0);
                                if (bad.size())
                                    for (long y = 0; y < all; y++) {
                                        for (auto &B : bad) {
                                            bool z = 1;
                                            for (auto &o : B) {
                                                int s = 0;
                                                for (int l = 0; l < e + ep; l++) s = AD[s][ML[o[l]][gv[l]]];
                                                if (s) {
                                                    z = 0;
                                                    break;
                                                }
                                            }
                                            if (z) {
                                                hit++;
                                                break;
                                            }
                                        }
                                        for (int l = 0; l < e + ep && ++gv[l] == p; l++) gv[l] = 0;
                                    }
                                chk("END TO END", (R)hit / all, zb);
                            }
                        }
                    }
                    if (p0 >= 0) chk("one plane", e0 / qe, ws(1, 0, r1));
                    if (fB >= 0) chk("one fraction B", eB / qe, ws(1, 0, n0));
                    if (p1 >= 0) chk("high plane", (eH - 1) / qe, hu);
                    for (size_t l = 0; l < hv.size(); l++) chk("item row 1", ph[l] / qe, hv[l].p2);
                }
                for (size_t si = 0; si < S.size(); si++)
                    if (inS[si]) Es0 += wt * pow(Q, -2 * (S[si].j - 2)) / C(A - S[si].j, d);
            }
        }
        if (!nM) {
            R s0 = 0, s1 = 0, sB = 0, p2 = (d + 2 * r) / nA + 1. / qe, p3 = ((2 * d + 3 * rho) / nA + 1. / qe) / qe;
            for (int v = 0; v <= min(r, Ab - 2); v++)
                if (v < r1)
                    s0 += b(v + 2);
                else
                    for (int u = v; u <= min(r, Ab - 2); u++) s1 += b(v + 2) * b(u + 2) * pow(Q, -u);
            for (int v = n0; v < r2; v++) sB += C(n, A) * max(1., cq * pow(Q, 2 * v + 1 - Ab)) * pow(Q, -v - Ab);
            chk("sum S0", Es0, cq * cq * s0 / qe);
            chk("sum S1", Es1, 2 * cq * cq * cq * p3 * s1);
            chk("sum B", EsB, p2 * sB * sB);
            R O = 0;
            for (int a : cd)
                if (!fr[a].low) O += ws(2, fr[a].i, fr[a].u);
            chk("sum H (true list)", EsH, p3 * O * O * O);
            chk("Omega", O, Om);
        }
    }
    for (int i = 1; i < c_; i++) printf("%s ", a_[i]);
    printf(":");
    R bad = 0;
    for (auto &[s, y] : st) {
        printf(" %s %.0f", s.c_str(), y[0]);
        if (y[1] > 0) printf("/%.2f", y[1]);
        if (y[2]) printf(" VIOL %.0f", y[2]);
        printf(";");
        bad += y[2];
    }
    printf(" => %s\n", bad ? "FAIL" : "ok");
}
