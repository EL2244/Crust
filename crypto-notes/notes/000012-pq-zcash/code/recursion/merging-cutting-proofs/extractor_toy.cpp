// g++ -O2 -o extractor_toy extractor_toy.cpp ; ./extractor_toy SEED pc pd pl pf qo pk RUNS ; CTL=1,2,3 drops Dev, Col
// or Bad (controls)
// Rewinding extractor on idealized IOPs: one tape a site, Read (exactly-one vote), Fill, weights w=(1+alpha)^(sz+1).
// Planted collisions, bad challenges, cuts, reuse, crafted native values, two stubs for one first query.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u;
const u P = 2147483647;
const int R = 8, NU = 9, CAP = 160;
mt19937_64 g;
u pw(u a, u e) {
    u r = 1;
    a %= P;
    while (e) {
        if (e & 1) r = r * a % P;
        a = a * a % P;
        e >>= 1;
    }
    return r;
}
struct Coin {
    u lk, a, b;
    int lam, pos;
};
Coin fresh() { return {g(), g() % P, g() % P, int(g() % R), int(g() % 12)}; }
double rn(u k, int t) {
    u h = k ^ (0x9E3779B97F4A7C15ULL * (t + 1));
    h ^= h >> 33;
    h *= 0xff51afd7ed558ccdULL;
    h ^= h >> 33;
    h *= 0xc4ceb9fe1a85ec53ULL;
    h ^= h >> 33;
    return (h >> 11) / 9007199254740992.0;
}
typedef pair<int, int> Col;
struct T1 {
    int y, gam;
    Col c[4][2];
};
struct Rec {
    int p2, fl[2];
};
struct P1 {
    bool leaf, two;
    int x, i1, sz[2];
    T1 t[2];
    Rec ch[2];
};
struct P2 {
    int p1, i2, t1[2];
    bool two;
    Col m[2];
    u om[2];
};
struct Item {
    int p1, c;
    Rec rec;
    int par, topw;
};
double pc, pd, pl, pf, qo, pk;
int PR[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
long long runs;
struct Run {
    vector<Coin> co;
    size_t n;
    vector<P1> a;
    vector<P2> b;
    vector<Item> it;
    vector<pair<Rec, int>> tops;
    Coin &q() {
        if (n == co.size()) co.push_back(fresh());
        return co[n++];
    }
    int npos(const P2 &x) { return a[x.p1].leaf ? 1 : 2; }
    int pos(const P2 &x, int j) {
        int r = co[x.i2].pos;
        return a[x.p1].leaf ? r % 4 : PR[r % 6][j];
    }
    int v2(const Rec &r, int w) { return b[r.p2].two ? w & 1 : 0; }
    int v1(const Rec &r, int w) { return b[r.p2].t1[v2(r, w)]; }
    Col col(const Rec &r, int w, int j) {
        auto &x = b[r.p2];
        return a[x.p1].t[v1(r, w)].c[pos(x, j)][w >> (1 + j) & 1];
    }
    int port(const Rec &r, int w) { return a[b[r.p2].p1].t[v1(r, w)].y; }
    bool valid(int p1, int c, long long W, int y) {
        auto &r = a[p1].ch[c];
        return chk(r, W) && port(r, W) == y;
    }
    bool chk(const Rec &r, long long w) {
        if (w < 0 || w > 7) return 0;
        auto &x = b[r.p2];
        auto &A = a[x.p1];
        auto &t = A.t[v1(r, w)];
        auto &c1 = co[A.i1];
        if (A.leaf) {
            Col c = col(r, w, 0);
            return c.second == A.x + t.y || c.first == c1.lam;
        }
        Col m = x.m[v2(r, w)];
        if (col(r, w, 0) != m || col(r, w, 1) != m) return 0;
        for (int c = 0; c < 2; c++) {
            int W = c ? m.second : m.first;
            if (r.fl[c] || c1.lam == t.gam) continue;
            if (x.om[c] != c1.a * W % P * c1.b % P || !valid(x.p1, c, W, t.y)) return 0;
        }
        return 1;
    }
    int body(const Rec &r, u k) {
        int s = rn(k, 90) * 8;
        for (int i = 0; i < 8; i++)
            if (chk(r, (s + i) & 7)) return (s + i) & 7;
        return -1;
    }
    pair<Rec, int> leaf(int x) {
        u k = n ? co[n - 1].lk : 7;
        P1 A{};
        A.leaf = 1;
        A.x = x;
        A.two = rn(k, 1) < pd;
        bool fake = rn(k, 2) < pk;
        for (int v = 0; v < 2; v++) {
            A.t[v].y = (v && rn(k, 3) < .5) ? 2 : 1;
            for (int p = 0; p < 4; p++) {
                Col ok{-1, x + A.t[v].y}, bad{int(rn(k, 10 + v) * R), -5 - p};
                A.t[v].c[p][0] = (fake && p > 1) ? bad : ok;
                A.t[v].c[p][1] = rn(k, 20 + p) < pc ? bad : A.t[v].c[p][0];
            }
        }
        A.i1 = n;
        k = q().lk;
        a.push_back(A);
        P2 B{};
        B.p1 = a.size() - 1;
        B.t1[0] = A.two && rn(k, 4) < .3;
        B.two = A.two && rn(k, 5) < .5;
        B.t1[1] = B.two ? !B.t1[0] : B.t1[0];
        B.i2 = n;
        k = q().lk;
        b.push_back(B);
        Rec r{(int)b.size() - 1, {0, 0}};
        return {r, body(r, k)};
    }
    int first(pair<Rec, int> c0, pair<Rec, int> c1, int s0, int s1) {
        q();
        u k = q().lk;
        P1 A{};
        A.sz[0] = s0;
        A.sz[1] = s1;
        A.ch[0] = c0.first;
        A.ch[1] = c1.first;
        A.two = rn(k, 1) < pd;
        Col h{c0.second < 0 ? 99 : c0.second, c1.second < 0 ? 99 : c1.second},
            alt{max(0, body(c0.first, k + 1)), rn(k, 6) < .5 ? h.second : 77};
        bool half = rn(k, 2) < pk;
        for (int v = 0; v < 2; v++) {
            A.t[v].y = 1;
            A.t[v].gam = int(rn(k, 7) * R + v) % R;
            for (int p = 0; p < 4; p++) {
                A.t[v].c[p][0] = ((half && p > 1) || (v && rn(k, 8) < .5)) ? alt : h;
                A.t[v].c[p][1] = rn(k, 20 + p) < pc ? alt : A.t[v].c[p][0];
            }
        }
        A.i1 = n;
        q();
        a.push_back(A);
        return a.size() - 1;
    }
    pair<Rec, int> second(int p1, bool &lied) {
        u k = co[n - 1].lk;
        auto &A = a[p1];
        Coin c1 = co[A.i1];
        P2 B{};
        B.p1 = p1;
        B.t1[0] = A.two && (c1.lam == A.t[1].gam || (c1.lam != A.t[0].gam && rn(k, 4) < .3));
        B.two = rn(k, 5) < pd;
        B.t1[1] = B.t1[0];
        B.m[0] = A.t[B.t1[0]].c[rn(k, 9) < .8 ? 0 : 3][rn(k, 11) < .3];
        B.m[1] = A.t[B.t1[0]].c[3][1];
        if (B.m[0] == B.m[1]) B.two = 0;
        bool l[2];
        for (int c = 0; c < 2; c++) {
            l[c] = rn(k, 30 + c) < pl;
            u W = c ? B.m[0].second : B.m[0].first;
            if (l[c]) W = 1000 + int(rn(k, 40 + c) * 3);
            B.om[c] = c1.a * W % P * c1.b % P;
        }
        B.i2 = n;
        k = q().lk;
        b.push_back(B);
        Rec r{(int)b.size() - 1, {l[0] && rn(k, 1) < pf, l[1] && rn(k, 2) < pf}};
        int w = body(r, k);
        if ((l[0] && !r.fl[0]) || (l[1] && !r.fl[1])) lied = 1;
        return {r, w};
    }
    int find(int p1, int c) {
        for (size_t i = 0; i < it.size(); i++)
            if (it[i].p1 == p1 && it[i].c == c) return i;
        return -1;
    }
    void show(Rec r, int par, int tw, u k) {
        int p1 = b[r.p2].p1;
        if (a[p1].leaf) {
            if (find(p1, 0) < 0) it.push_back({p1, 0, r, par, tw});
            return;
        }
        for (int c = 0; c < 2; c++) {
            if (r.fl[c] || rn(k, 60 + c + 2 * p1) < .25) continue;
            int i = find(p1, c);
            if (i < 0) {
                it.push_back({p1, c, r, par, tw});
                i = it.size() - 1;
            }
            show(a[p1].ch[c], i, -1, k * 3 + c + 1);
        }
    }
    void go() {
        runs++;
        n = 0;
        bool lied = 0;
        auto L0 = leaf(10), L1 = leaf(20), L2 = leaf(30);
        int n1 = first(L0, L1, 0, 0);
        auto N1 = second(n1, lied), N1b = second(n1, lied);
        int n2 = first(N1, L2, 2, 0);
        auto N2 = second(n2, lied);
        pair<Rec, int> N3;
        for (int t = 0; t < 3; t++) {
            int n3 = first(N2, N1b, 4, 2);
            N3 = second(n3, lied);
            if (N3.second >= 0) break;
        }
        u k = co[n - 1].lk;
        if (!lied && rn(k, 70) > qo) return;
        if (N2.second >= 0 && rn(k, 71) < .3 * qo) tops.push_back(N2);
        if (N3.second >= 0) {
            tops.push_back(N3);
            if (rn(k, 72) < .5) tops.push_back(N3);
        }
        if (N1b.second >= 0 && rn(k, 73) < .3 * qo) tops.push_back(N1b);
        int j = 0;
        for (auto &t : tops) show(t.first, -1, t.second, k + 17 * ++j);
    }
    int site(int i, int rd) { return rd == 1 ? a[it[i].p1].i1 : b[it[i].rec.p2].i2; }
    int occ(int s, int c, int rd) {
        for (size_t i = 0; i < it.size(); i++)
            if (it[i].c == c && site(i, rd) == s) return i;
        return -1;
    }
};
Run draw(Run &H, int s, const Coin *set = 0) {
    Run r;
    r.co.assign(H.co.begin(), H.co.begin() + s);
    if (set) r.co.push_back(*set);
    r.go();
    return r;
}
long long Read(Run &H, int i) {
    int s = H.site(i, 1), c = H.it[i].c;
    u a = H.co[s].a, b = H.co[s].b, w0 = H.b[H.it[i].rec.p2].om[c];
    long long o[3];
    for (int j = 0; j < 3; j++) {
        map<u, int> vt;
        for (int got = 0; got < NU;) {
            u e = g() % P;
            Coin x = fresh();
            x.a = (a + (j != 1) * e) % P;
            x.b = (b + (j != 0) * e) % P;
            Run r = draw(H, s, &x);
            int k = r.occ(s, c, 1);
            if (k < 0) continue;
            got++;
            if (!e) continue;
            u w = r.b[r.it[k].rec.p2].om[c], kn = w0;
            if (j == 2) kn = (w0 + e * ((max(0LL, o[0]) + max(0LL, o[1])) % P)) % P;
            vt[(w + P - kn) % P * pw(j == 2 ? e * e % P : e, P - 2) % P]++;
        }
        int n2 = 0;
        o[j] = -1;
        for (auto &[v, m] : vt)
            if (m > 1) n2++, o[j] = v;
        if (n2 != 1) o[j] = -1;
    }
    return (o[0] < 0 || o[1] < 0) ? -1 : o[2];
}
struct Pr {
    bool occ;
    int v1, v2, np, pos[2];
    Col c[2];
    long long cost;
};
Pr look(Run &r, int k, long long W, long long cost) {
    Pr p{1, -1, -1};
    auto &I = r.it[k];
    auto &x = r.b[I.rec.p2];
    p.np = r.npos(x);
    for (int j = 0; j < p.np; j++) p.pos[j] = r.pos(x, j);
    p.cost = cost;
    long long w = I.par < 0 ? I.topw : W;
    if (!r.chk(I.rec, w)) return p;
    p.v1 = r.v1(I.rec, w);
    p.v2 = r.v2(I.rec, w);
    for (int j = 0; j < p.np; j++) p.c[j] = r.col(I.rec, w, j);
    return p;
}
struct Tape {
    Run *H;
    int s, c, rd;
    vector<Pr> t;
    Pr &at(size_t j) {
        while (t.size() <= j) {
            Run r = draw(*H, s);
            int k = r.occ(s, c, rd);
            if (k < 0) {
                t.push_back(Pr{0, -1, -1, 0});
                continue;
            }
            long long c0 = runs, W = r.it[k].par < 0 ? 0 : Read(r, r.it[k].par);
            t.push_back(look(r, k, W, runs - c0));
        }
        return t[j];
    }
    int first() {
        for (int j = 0; j < CAP; j++)
            if (at(j).v1 >= 0) return j;
        return -1;
    }
    array<Col, 4> table(int v) {
        array<Col, 4> f;
        f.fill({-9, -9});
        int m = 0;
        for (int j = 0; j < CAP && m < 15; j++) {
            auto &p = at(j);
            if (p.v1 == v)
                for (int i = 0; i < p.np; i++)
                    if (!(m >> p.pos[i] & 1)) m |= 1 << p.pos[i], f[p.pos[i]] = p.c[i];
        }
        return f;
    }
};
int main(int c, char **v) {
    if (c != 9) return fputs("usage: extractor_toy SEED pc pd pl pf qo pk RUNS\n", stderr), 2;
    g.seed(atoi(v[1]));
    pc = atof(v[2]);
    pd = atof(v[3]);
    pl = atof(v[4]);
    pf = atof(v[5]);
    qo = atof(v[6]);
    pk = atof(v[7]);
    int N = atoi(v[8]);
    double al = 2.52 / (NU - 3);
    double mis = 0, misP = 0, falA = 0, cw = 0, cw0 = 0, bad = 0, badB = 0, dD = 0, dO = 0, cD = 0, cO = 0, fD = 0,
           fO = 0, C = 0, CL = 0, Ct = 0, N1 = 0, N2 = 0, N2L = 0, N1n = 0, ff = 0, colL = 0, fail = 0, un = 0,
           viol = 0, capx = 0, items = 0, dev = 0, colc = 0;
    for (int tr = 0; tr < N; tr++) {
        Run H;
        H.go();
        int m = H.it.size();
        items += m;
        for (auto &A : H.a) {
            if (A.leaf)
                N1++, badB += 4. / R;
            else
                for (int c = 0; c < 2; c++) N1++, N1n++, badB += pow(1 + al, A.sz[c] + 1) / R;
        }
        for (auto &B : H.b) {
            auto &A = H.a[B.p1];
            if (A.leaf)
                N2++, N2L++, badB += .5;
            else
                for (int c = 0; c < 2; c++) N2++, badB += pow(1 + al, A.sz[c] + 1) / 6;
        }
        vector<long long> W(m, -1), rc(m, 0);
        vector<int> tru(m, 0), ms(m, 0), op(m, 0), ca(m, 0), y(H.a.size(), -1);
        bool any = 0, good = 1, pcol = 0, cap = 0;
        for (int i = 0; i < m; i++)
            if (!H.a[H.it[i].p1].leaf) {
                long long c0 = runs;
                W[i] = Read(H, i);
                rc[i] = runs - c0;
            }
        auto setp = [&](Rec &r, int w) {
            int p = H.b[r.p2].p1, z = H.port(r, w);
            if (y[p] >= 0 && y[p] != z) pcol = 1;
            y[p] = z;
        };
        for (auto &t : H.tops) setp(t.first, t.second);
        for (int i = 0; i < m; i++) {
            auto &A = H.a[H.it[i].p1];
            if (!A.leaf && H.chk(A.ch[H.it[i].c], W[i])) setp(A.ch[H.it[i].c], W[i]);
        }
        for (int i = 0; i < m; i++) {
            auto &I = H.it[i];
            auto &A = H.a[I.p1];
            auto &B = H.b[I.rec.p2];
            double w = A.leaf ? 1 : pow(1 + al, A.sz[I.c] + 1), ps = w / (1 + al);
            long long oc = I.par < 0 ? 0 : rc[I.par];
            C += oc;
            if (A.leaf) CL += oc;
            Ct += oc * (A.leaf ? 2 : 3);
            Pr h = look(H, i, I.par < 0 ? 0 : W[I.par], oc);
            op[i] = h.v1 >= 0;
            Tape t1{&H, H.site(i, 1), I.c, 1}, t2{&H, H.site(i, 2), I.c, 2};
            int j1 = t1.first(), l1 = j1 < 0 ? -1 : t1.at(j1).v1;
            array<Col, 4> f;
            if (l1 >= 0) f = t1.table(l1);
            int lam = H.co[A.i1].lam;
            if (!A.leaf) {
                long long Om = -1;
                if (l1 >= 0)
                    for (int p = 0; p < 2; p++)
                        if (count(f.begin(), f.end(), f[p]) >= 3) {
                            int z = I.c ? f[p].second : f[p].first;
                            if (H.valid(I.p1, I.c, z, A.t[l1].y)) Om = z;
                        }
                tru[i] = Om >= 0 && B.om[I.c] == H.co[A.i1].a * Om % P * H.co[A.i1].b % P;
                ms[i] = tru[i] && W[i] != Om;
                if (ms[i]) mis++, misP += ps, any = 1;
                if (!tru[i]) falA += al * ps;
            }
            if (op[i]) {
                int j2 = t2.first();
                if (j1 < 0 || j2 < 0) {
                    cap = 1;
                    continue;
                }
                int l2 = t2.at(j2).v2, l21 = t2.at(j2).v1;
                bool D = h.v1 != l1 || h.v2 != l2, K = 0, Bd = 0;
                dD += j1 + j2 + 2;
                for (int j = 0; j <= j1; j++) dO += t1.at(j).cost, cO += t1.at(j).cost;
                for (int j = 0; j <= j2; j++) dO += t2.at(j).cost;
                cD += j1 + 1;
                if (h.v1 == l1) {
                    int want = 0;
                    for (int j = 0; j < h.np; j++) {
                        want |= 1 << h.pos[j];
                        if (f[h.pos[j]].first == -9) cap = 1;
                        if (f[h.pos[j]] != h.c[j]) K = 1;
                    }
                    for (int j = j1; want && j < CAP; j++) {
                        auto &p = t1.at(j);
                        int mk = 0;
                        for (int x = 0; x < p.np; x++) mk |= 1 << p.pos[x];
                        if (j > j1) {
                            cD++;
                            if (mk & want) cO += p.cost;
                        }
                        if (p.v1 == l1) want &= ~mk;
                    }
                }
                auto f2 = l21 == l1 ? f : t1.table(l21);
                if (A.leaf) {
                    for (int p = 0; p < 4; p++)
                        if (f[p].second != A.x + A.t[l1].y && f[p].first == lam) Bd = 1;
                    int acc = 0;
                    for (int p = 0; p < 4; p++)
                        if (f2[p].second == A.x + A.t[l21].y || f2[p].first == lam) acc |= 1 << p;
                    int S = 0, S0 = 0;
                    map<int, int> pay;
                    bool nw = 1;
                    int held = 0;
                    for (int j = 0; j < CAP && __builtin_popcount(S) < 3; j++) {
                        if (nw) fD++, fO += t2.at(j).cost;
                        auto &p = t2.at(j);
                        if (p.v1 >= 0 && p.v2 == l2 && !(S >> p.pos[0] & 1)) {
                            S |= 1 << p.pos[0];
                            if (nw) pay[p.c[0].second]++, held++;
                            if (__builtin_popcount(S) < 3) S0 = S;
                        }
                        if (j >= j2 && (h.v2 != l2 || (S >> h.pos[0] & 1))) nw = 0;
                    }
                    if (((__builtin_popcount(acc) <= 2 ? acc : S0) >> h.pos[0]) & 1) Bd = 1;
                    bool wit = held == 3 && pay[A.x + A.t[h.v1].y] >= 2;
                    if (!wit) {
                        good = 0;
                        if (!(D || K || Bd)) ff++, any = 1;
                    }
                    if (K) colL += 1.5;
                } else {
                    if (lam == A.t[l1].gam) Bd = 1;
                    int ag = 0;
                    for (int p = 0; p < 4; p++)
                        if (f2[p] == B.m[l2]) ag |= 1 << p;
                    if (__builtin_popcount(ag) <= 2 && (ag >> h.pos[0] & 1) && (ag >> h.pos[1] & 1)) Bd = 1;
                }
                {
                    static int ctl = getenv("CTL") ? atoi(getenv("CTL")) : 0;
                    if (ctl == 1) D = 0;
                    if (ctl == 2) K = 0;
                    if (ctl == 3) Bd = 0;
                }
                ca[i] = D || K || Bd;
                if (Bd) bad += w;
                dev += D;
                colc += K;
                if (ca[i]) cw += w - 1, cw0 += A.leaf ? 0 : al, any = 1;
                if (!A.leaf && !ca[i] && !tru[i] && !cap) viol++;
            } else {
                if (A.leaf) good = 0;
                if (I.par < 0 || (tru[I.par] && !ms[I.par])) viol++;
            }
            if (!A.leaf && (y[I.p1] < 0 || !H.valid(I.p1, I.c, W[i], y[I.p1]))) good = 0;
        }
        if (pcol) good = 0, any = 1;
        if (cap) capx++;
        if (!good) {
            fail++;
            if (!any && !cap) viol++;
        }
        un += any;
    }
    printf(
        "pc %.2f pd %.2f pl %.2f pf %.2f qo %.2f pk %.2f N %d items %.1f | viol %g cap %g fail %g<=union %g dev %g col %g | Read %.2f sub %.2f (unweighted %.2f) missed %g | Bad %.2f | Dev draws %.2f opens %.2f | Col draws %.2f opens %.2f | Fill draws %.2f opens %.2f fail %g/%g | C %.2f\n",
        pc, pd, pl, pf, qo, pk, N, items / N, viol, capx, fail, un, dev, colc, misP / max(falA, 1e-9),
        mis / max(cw, 1e-9), mis / max(cw0, 1e-9), mis, bad / badB, dD / (N1 + N2), dO / max(2 * C, 1.), cD / (4 * N1),
        cO / max(Ct, 1.), fD / (3 * N2L), fO / max(3 * CL, 1.), ff, colL, C / (N1n * 3 * NU * 2));
}
