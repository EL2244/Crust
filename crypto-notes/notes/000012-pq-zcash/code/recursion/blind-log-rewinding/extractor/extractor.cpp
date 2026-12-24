// Toy extractor and collision finder on idealized proofs: two rounds, 2 x 3 witnesses, prime fields, ideal binding,
// unit directions. A line is given up after nu voting draws, rather than nu values. The bound printed for this,
// 0.84/(nu-3) per false run, is from Lemma 4 of merging-cutting-proofs. arguments: prime, mode, depth, places,
// successors, true mass, cap nu, draw budget, structured truth, second word, regrinds, bad mass, runs, finder
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef __uint128_t u128;
u64 P;
const int K1 = 2, K2 = 3, K3 = 6, ML = 130, MN = 4, MD = 3, COLS = 8, TT = 2;
static inline u64 mul(u64 a, u64 b) { return (u128)a * b % P; }
static inline u64 add(u64 a, u64 b) {
    u64 c = a + b;
    return c >= P ? c - P : c;
}
static inline u64 sub(u64 a, u64 b) { return a >= b ? a - b : a + P - b; }
u64 pw(u64 a, u64 e) {
    u64 r = 1;
    while (e) {
        if (e & 1) r = mul(r, a);
        a = mul(a, a);
        e >>= 1;
    }
    return r;
}
u64 inv(u64 a) { return pw(a, P - 2); }
u64 S0;
static inline u64 mix(u64 z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline u64 rnd() { return mix(S0++ * 0x2545F4914F6CDD1DULL); }
static inline u64 rf() { return rnd() % P; }
static inline double U(u64 h) { return (h >> 11) * (1.0 / 9007199254740992.0); }
struct Cfg {
    int L, n, D, mode, tl, structured, second, R;
    double th, eps;
    long nu, B;
} C;
// modes 0 honest 1 theta+drop top at tl 2 theta+regrind(all levels) 3 theta+abort at tl 4 side branches theta all
// levels 5 invalid word by bad coin 6 garbage w by bad coin 7 twins
struct Lv {
    u64 seed, a[K1], b[K2], W[MN][2][K3], w[MD][MN];
    bool acc[MD][MN][2];
    int id[MN], uc, tries, triesB;
    bool good[MN], lie[MN];
    int pos[TT];
};
struct Run {
    Lv v[ML];
    bool ok, top;
    long qa, qb;
};
u64 ev(const u64 *W, const u64 *a, const u64 *b) {
    u64 s = 0;
    for (int i = 0; i < K1; i++) {
        u64 t = 0;
        for (int j = 0; j < K2; j++) t = add(t, mul(W[i * K2 + j], b[j]));
        s = add(s, mul(a[i], t));
    }
    return s;
}
u64 ref(int l, int c, int j, int id) { return 1 + (((l * MD + c) * MN + j) * 2 + id); }
u64 flag(int l, int j, int id) { return (77 + l * 13 + j * 5 + id) % P; }
bool truth(const Lv &x, int j) {
    if (C.structured) return (double)x.a[0] / P < C.th;
    u64 h = x.seed + j;
    for (int i = 0; i < K1; i++) h = mix(h ^ x.a[i]);
    for (int i = 0; i < K2; i++) h = mix(h ^ x.b[i]);
    return U(h) < C.th;
}
void commit(Run &r, int l) {
    Lv &x = r.v[l];
    x.seed = rnd();
    x.tries = 0;
    for (int j = 0; j < C.n; j++)
        for (int id = 0; id < 2; id++) {
            u64 *W = x.W[j][id];
            W[0] = W[1] = 0;
            if (l) {
                Lv &y = r.v[l - 1];
                W[0] = ref(l - 1, y.uc, 0, y.id[0]);
                int lb = l - 1 - ((l > 1 && C.mode != 4) ? rnd() % 2 : 0);
                Lv &z = r.v[lb];
                int c[MN], m = 0;
                for (int t = (C.mode == 4 ? 1 : 0); t < C.n; t++)
                    if (z.good[t]) c[m++] = t;
                if (m) {
                    int t = c[rnd() % m];
                    W[1] = ref(lb, z.uc, t, z.id[t]);
                }
            }
            W[2] = flag(l, j, id);
            W[3] = rf();
            W[4] = rf();
            W[5] = rf();
        }
    if (C.mode == 5 && l == C.tl) x.W[0][0][2] = add(x.W[0][0][2], 1);
}
void point(Lv &x) {
    for (auto &t : x.a) t = rf();
    for (auto &t : x.b) t = rf();
}
// after point: returns 0 go on,1 regrind,2 abort
int afterA(Run &r, int l) {
    Lv &x = r.v[l];
    x.uc = C.D > 1 ? mix(x.seed ^ x.a[0]) % C.D : 0;
    x.triesB = 0;
    for (int j = 0; j < C.n; j++) {
        bool t = true;
        x.id[j] = 0;
        x.lie[j] = false;
        if ((C.mode == 1 || C.mode == 3) && l == C.tl && j == 0) t = truth(x, j);
        if (C.mode == 2 && j == 0) {
            t = truth(x, j);
            if (!t) {
                return (++x.tries < C.R) ? 1 : 2;
            }
        }
        if (C.mode == 4 && j) t = truth(x, j);
        if (C.mode == 7 && l == C.tl && j == 0) x.id[j] = truth(x, j) ? 1 : 0;
        if (!t && C.mode == 3) return 2;
        if (!t && C.mode == 1) r.top = false;
        x.good[j] = t;
        for (int c = 0; c < C.D; c++) {
            bool tc = t && c == x.uc;
            x.w[c][j] = tc ? ev(x.W[j][x.id[j]], x.a, x.b) : (C.second ? ev(x.W[j][1], x.a, x.b) : rf());
        }
        if (C.mode == 6 && l == C.tl && j == 0) x.w[x.uc][0] = rf();
    }
    return 0;
}
// after B coin: 0 go (also on give up, which drops the top),1 retry B
int afterB(Run &r, int l) {
    Lv &x = r.v[l];
    bool bad = U(rnd()) < C.eps;
    for (auto &p : x.pos) p = rnd() % COLS;
    memset(x.acc, 0, sizeof x.acc);
    for (int j = 0; j < C.n; j++) x.acc[x.uc][j][x.id[j]] = x.good[j];
    if ((C.mode == 5 || C.mode == 6) && l == C.tl) {
        if (bad) {
            x.lie[0] = true;
        } else {
            if (++x.triesB < C.R) return 1;
            x.acc[x.uc][0][0] = false;
            r.top = false;
        }
    }
    return 0;
}
// continue from stage: 0 commit, 1 point set already, 2 before B coin. returns whether fork tick kept
bool go(Run &r, int l, int st, bool full) {
    bool kept = true;
    int l0 = l;
    for (; l < C.L; l++, st = 0) {
        if (!full && l > l0) { // skeleton: same law of accept
            if (C.mode == 2) {
                int t = 0;
                while (U(rnd()) >= C.th)
                    if (++t >= C.R) {
                        r.ok = false;
                        return false;
                    }
            } else if (C.mode == 3) {
                if (l == C.tl && U(rnd()) >= C.th) {
                    r.ok = false;
                    return false;
                }
            } else
                break;
            continue;
        }
        if (st == 0) {
            commit(r, l);
            point(r.v[l]);
            r.qa++;
        }
        if (st <= 1) {
            int a;
            while ((a = afterA(r, l)) == 1) {
                if (l == l0 && st == 1) {
                    kept = false;
                    if (!full) return false;
                }
                point(r.v[l]);
                r.qa++;
            }
            if (a == 2) {
                r.ok = false;
                return false;
            }
            r.qb += C.D;
        }
        while (afterB(r, l) == 1) {
            r.qb++;
            if (l == l0 && st == 2) kept = false;
        }
    }
    return kept && r.ok;
}
long draws, budget, wrongl, erased;
Run scratch;
int Read(const Run &r, int l, int c, int j, u64 *out) {
    const Lv &m = r.v[l];
    u64 w0 = m.w[c][j], o1[K1], o2[K2];
    const u64 *T = m.W[j][m.id[j]];
    bool mt = (w0 == ev(T, m.a, m.b));
    for (int st = 1; st <= 3; st++) {
        int k = st == 1 ? K1 : st == 2 ? K2 : K3;
        vector<u64> ys;
        for (int zi = 1; zi <= k; zi++) {
            u64 da[K1] = {0}, db[K2] = {0};
            if (st == 1)
                da[zi - 1] = 1;
            else if (st == 2)
                db[zi - 1] = 1;
            else {
                da[(zi - 1) / K2] = 1;
                db[(zi - 1) % K2] = 1;
            }
            unordered_set<u64> pl;
            u64 lin = 0;
            if (st == 3) {
                for (int i = 0; i < K1; i++) lin = add(lin, mul(da[i], o1[i]));
                for (int i = 0; i < K2; i++) lin = add(lin, mul(db[i], o2[i]));
            }
            unordered_map<u64, u64> V;
            long vt = 0;
            bool got = false;
            u64 res = 0;
            while (!got && vt < C.nu) {
                if (budget-- <= 0) return -1;
                draws++;
                u64 e = rf();
                Lv &x = scratch.v[l];
                x = m;
                scratch.ok = scratch.top = true;
                for (int i = 0; i < K1; i++) x.a[i] = add(m.a[i], mul(e, da[i]));
                for (int i = 0; i < K2; i++) x.b[i] = add(m.b[i], mul(e, db[i]));
                if (!go(scratch, l, 1, false)) continue;
                vt++;
                if (!e || !pl.insert(e).second) break;
                u64 ie = inv(e);
                for (int cc = 0; cc < C.D; cc++) {
                    u64 v = mul(sub(x.w[cc][j], w0), ie);
                    if (st == 3) v = mul(sub(v, lin), ie);
                    auto it = V.find(v);
                    if (it == V.end())
                        V[v] = e;
                    else if (it->second != e) {
                        got = true;
                        res = v;
                        break;
                    }
                }
            }
            if (got) {
                ys.push_back(res);
                if (mt && st == 1 && res != ev(T, da, m.b)) wrongl++;
            } else {
                if (mt && st == 1) erased++;
                return 0;
            }
        }
        {
            u64 *o = st == 1 ? o1 : st == 2 ? o2 : out;
            for (int i = 0; i < k; i++) o[i] = ys[i];
        }
    }
    return 1;
}
struct It {
    int l, c, j, id;
};
// 1 ok,0 fail,-1 cap; stops early if want opened
int Ext(const Run &r, vector<It> &op, int wl = -1, int wj = -1) {
    op.clear();
    if (!r.ok || !r.top) return 1;
    budget = C.B;
    set<u64> seen;
    int l = C.L - 1;
    op.push_back({l, r.v[l].uc, 0, r.v[l].id[0]});
    for (size_t h = 0; h < op.size(); h++) {
        It u = op[h];
        if (u.l == wl && u.j == wj) return 1;
        u64 W[K3];
        int s = Read(r, u.l, u.c, u.j, W);
        if (s <= 0) return s;
        if (W[2] != flag(u.l, u.j, u.id)) return 0;
        vector<It> ch;
        for (int q = 0; q < 2; q++)
            if (W[q]) {
                u64 t = W[q] - 1;
                It c;
                c.id = t % 2;
                t /= 2;
                c.j = t % MN;
                t /= MN;
                c.c = t % MD;
                t /= MD;
                if (t >= (u64)u.l) return 0;
                c.l = t;
                if (c.c >= C.D || c.j >= C.n || !r.v[c.l].acc[c.c][c.j][c.id]) return 0;
                if (seen.insert(W[q]).second) ch.push_back(c);
            }
        for (auto &c : ch) op.push_back(c);
    }
    return 1;
}
Run pr;
int probe(const Run &r, It u, int st, unsigned want, unsigned *cov) { // value id or -1
    memcpy(pr.v, r.v, sizeof(Lv) * (u.l + 1));
    pr.ok = pr.top = true;
    if (st == 1) point(pr.v[u.l]);
    draws++;
    if (!go(pr, u.l, st, true)) return -1;
    unsigned m = 0;
    for (int p : pr.v[u.l].pos) m |= 1u << p;
    if (want && !(m & want)) return -1;
    vector<It> op;
    Ext(pr, op, u.l, u.j);
    for (auto &o : op)
        if (o.l == u.l && o.j == u.j) {
            if (cov) *cov = m;
            return o.id;
        }
    return -1;
}
int main(int ac, char **av) {
    if (ac != 15) return fputs("usage: extractor, with the 14 arguments of a line of cases.txt\n", stderr), 2;
    P = atoll(av[1]);
    C.mode = atoi(av[2]);
    C.L = atoi(av[3]);
    C.n = atoi(av[4]);
    C.D = atoi(av[5]);
    C.th = atof(av[6]);
    C.nu = atol(av[7]);
    C.B = atol(av[8]);
    C.structured = atoi(av[9]);
    C.second = atoi(av[10]);
    C.R = atoi(av[11]);
    C.eps = atof(av[12]);
    long M = atol(av[13]);
    int fin = atoi(av[14]);
    if (P < 2 || C.L < 1 || C.L > ML || C.n < 1 || C.n > MN || C.D < 1 || C.D > MD || M < 1)
        return fputs("an argument is out of range\n", stderr), 2;
    C.tl = C.L / 4;
    S0 = 12345;
    static Run r;
    long tops = 0, ok = 0, cap = 0, lie = 0, miss = 0, it = 0, qa = 0, qb = 0, de = 0, df = 0, dev = 0, wl = 0, er = 0,
         mx = 0;
    int nl = K1 + K2 + K3;
    for (long i = 0; i < M; i++) {
        r.ok = r.top = true;
        r.qa = r.qb = 0;
        go(r, 0, 0, true);
        qa += r.qa;
        qb += r.qb;
        if (!r.ok || !r.top) continue;
        tops++;
        // fork state: tries at the kept tick are already those of the fork point
        vector<It> op;
        draws = wrongl = erased = 0;
        int s = Ext(r, op);
        de += draws;
        mx = max(mx, draws);
        wl += wrongl;
        er += erased;
        it += op.size();
        bool L = false;
        for (auto &o : op) L |= r.v[o.l].lie[o.j];
        lie += L;
        if (s == 1)
            ok++;
        else {
            if (s < 0) cap++;
            if (!L) miss++;
        }
        if (fin) {
            draws = 0;
            bool d = false;
            for (auto &u : op) {
                int v;
                while ((v = probe(r, u, 2, 0, 0)) < 0);
                d |= v != u.id;
                unsigned cv = 0, w = 0;
                while ((v = probe(r, u, 1, 0, &cv)) < 0);
                if (v != u.id) {
                    d = true;
                    continue;
                }
                for (int p : r.v[u.l].pos) w |= 1u << p;
                w &= ~cv;
                while (w) {
                    v = probe(r, u, 1, w, &cv);
                    if (v == u.id) w &= ~cv;
                }
            }
            df += draws;
            dev += d;
        }
    }
    double Q = (double)C.n * qa / M, N = C.n * C.L, TE = 1 + (double)de / M;
    printf(
        "m%d L%d n%d D%d th%.4g nu%ld st%d 2nd%d P2^%.0f | top %.4f ok %ld/%ld cap %ld lie %.4f (bd %.3g) miss %.2e (bd er %.2e, wr %.1e) items %.1f draws %.0f /nlQ' %.3f /item.nl %.2f max %ld | wrong1 %.2e (bd %.1e) er1 %.2e",
        C.mode, C.L, C.n, C.D, C.th, C.nu, C.structured, C.second, log2(P), (double)tops / M, ok, tops, cap,
        (double)lie / M, C.eps * C.n * qb / M, (double)miss / M, nl * 0.84 * N / (C.nu - 3),
        nl * (C.D * C.D + 1.) * C.nu * C.nu * Q / P, (double)it / max(1L, tops), (double)de / M,
        de / (double)M / (nl * Q), de / (double)max(1L, it) / nl, mx, (double)wl / M / K1,
        Q * pow(C.D * C.nu, 2) / 2 / P, (double)er / M / K1);
    if (fin)
        printf(" | finder %.0f /(N TE+Q) %.3f (bd %d) dev %.4f", (double)df / M,
               df / (double)M / (N * TE + (COLS + 1) * Q / 4 + C.n * (double)qb / M / 4), 2 + TT, (double)dev / M);
    puts("");
}
