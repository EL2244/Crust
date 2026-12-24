#include "prove.h"
static vector<i8 *> f;
static void fill(int w) {
    for (int i = 0; i < FQ + KB; i++)
        for (size_t j = 0; j < CS; j++)
            f[i][j] =
                w ? (j / NS < 81 ? (rnd() >> 9 & 1 ? (i < FQ ? 2 : 1) : (i < FQ ? -1 : 0)) : 1 - f[i][j - 81 * NS])
                : i < FQ ? (rnd() >> 9 & 3) - 1
                         : rnd() >> 9 & 1;
}
static El rel() { return El{rnd(), rnd(), rnd(), rnd()}; }
static double dt = 1e9, hd_ = 1e9, sgm;
static int mx;
static void base(Obj &x, const Set &s) {
    x.p = Pub();
    x.p.Dc.resize(gn * E_);
    x.p.y.resize(kk);
    x.p.c.assign(kk * D, 0);
    fill_n(x.C.begin(), x.C.size(), 0);
    fill_n(x.Vv.begin(), x.Vv.size(), K());
    memset(x.z, 0, 2 * CS);
    x.hs = &s;
    memcpy(&x.C[kk * E_], s.C.data(), 16 * E_);
    mkD(x, 0, x.p.Dc.data());
    mkD(x, 1, x.p.Dc.data());
    x.p.a = K(rnd() >> 30);
    x.p.fe = K(rnd() >> 30);
    x.p.sz = s.x.size();
    x.p.vo = pendval(x.p, s.col, K(1), K());
    hdig(x.p, x.p.hd);
}
static const Set *swp;
static u64 KEYS[2];
static int step(Obj &w, int op, Obj &a, Obj &b, const Set &out, int st = 0, int fw = 0) {
    fill(fw);
    const Obj *c[2] = {&a, &b};
    const Set *use[2] = {swp ? swp : a.hs, b.hs};
    Pub &p = w.p;
    p.op = op;
    p.st = st;
    p.key[0] = op == 3 ? KEYS[0] : 0;
    p.key[1] = op == 3 ? KEYS[1] : 0;
    p.ty = op == 4 ? 0 : op == 3 ? a.p.ty : 1;
    p.sz = op == 1 ? a.p.sz - b.p.sz : op == 2 ? b.p.sz - a.p.sz : a.p.sz + b.p.sz;
    w.hs = &out;
    memset(TM, 0, sizeof TM);
    prove(w, c, f.data(), use);
    hdig(p, p.hd);
    const Pub *cp[2] = {&a.p, &b.p};
    Pub v = p;
    bool x = verify(v, cp);
    thd = 0;
    double t = now();
    bool y = decide(w);
    dt = fmin(dt, now() - t - thd);
    if (thd) hd_ = fmin(hd_, thd);
    double q = 0;
    for (size_t j = 0; j < CS; j++) {
        int z = w.z[j];
        mx = max(mx, abs(z));
        q += z * z;
    }
    sgm = fmax(sgm, sqrt(q / CN));
    return x * 2 + y;
}
static void mrg(Set &O, const Set &L, const Set &R) {
    O.x.resize(L.x.size() + R.x.size());
    merge(L.x.begin(), L.x.end(), R.x.begin(), R.x.end(), O.x.begin());
    O.f.clear();
}
static int par(const El &x) {
    int s = 0;
    for (int i = 0; i < 80; i++)
        if (KEYS[i / 64] >> i % 64 & 1) s ^= i < 64 ? win(x, i / 4) >> 3 * (i % 4) & 1 : win(x, i - 64) >> 12 & 1;
    return s;
}
struct St {
    double m[NT];
    int ok = 0, n = 0;
    St() {
        for (auto &x : m) x = 1e9;
    }
    void add(int r) {
        ok += r == 3;
        n++;
        for (int u = 0; u < NT; u++) m[u] = fmin(m[u], TM[u]);
    }
    void pr(const char *s) {
        double t = 0, l = 0;
        for (int u = 0; u < NT; u++) t += m[u], l += u > 11 ? m[u] : 0;
        printf("%s ok %d/%d sum %.2f lists %.2f:", s, ok, n, t, l);
        for (int u = 0; u < NT; u++) printf(" %s %.2f", NM[u], m[u]);
        puts("");
    }
};
int main() {
    for (kk = 8;; kk++) {
        g1n = (rows1() + NJ - 1) / NJ;
        g2n = (rows2() + NJ - 1) / NJ;
        gn = g1n + g2n;
        kQ = oP = AR * 5 + FQ;
        oS = oP + AR * gn;
        oH = oS + 4;
        kL = oH + 1;
        if (kL + KB == kk) break;
        if (kk > 200) return puts("no fixed point"), 1;
    }
    if (g2n > 1) return puts("pages do not fit"), 1;
    // ck[i] sets how many shifted copies of column i the fold adds in 8 bits before it widens to 16. Honest list cells
    // are at most 8 in size, so 15 copies fit. Some cheats enlarge a cell, so runs that include them add 8. Without
    // overflow the folded vector is the same either way.
    for (int i = 0; i < kk; i++)
        ck[i] = i < kQ ? 42 : i >= oH ? -30 : i >= oS ? -10 : (i - oP) % gn < g1n ? -127 / (B1 / 2) : -127 / (B2 / 2);
    for (int i = kL; i < kk; i++) ck[i] = -127;
    for (int i = oS; i < oH; i++) ck[i] = getenv("TIMING") ? -15 : -8;
    DBG = !!getenv("DBG");
    setup();
    mkIV();
    {
        i8 *one = al<i8>(CS);
        memset(one, 1, CS);
        A1 = al<u64>(KA * D);
        commit(&one, 1, A1);
    }
    for (int i = 0; i < FQ + KB; i++) f.push_back(al<i8>(CS));
    static Set L, R, O, Z, P1, Cc, X;
    auto gen = [&](int nl, int nr_, function<El(int)> g) {
        L.x.clear();
        R.x.clear();
        for (int i = 0; i < nl; i++) L.x.push_back(g(i));
        for (int i = 0; i < nr_; i++) R.x.push_back(g(nl + i));
        sort(L.x.begin(), L.x.end());
        sort(R.x.begin(), R.x.end());
        L.f.clear();
        R.f.clear();
        mrg(O, L, R);
        mkset(L);
        mkset(R);
        mkset(O);
    };
    gen(4095, 4097, [](int) { return rel(); });
    mkset(Z);
    {
        double a = 9, b = 9, c = 9;
        for (int i = 0; i < 9; i++) {
            double t = now();
            mrg(O, L, R);
            c = fmin(c, now() - t);
            mkset(O);
            a = fmin(a, tdig);
            b = fmin(b, tcom);
        }
        printf("native O: merge %.2f digits %.2f commit %.2f\n", c, a, b);
    }
    KEYS[0] = rnd();
    KEYS[1] = rnd() & 65535;
    for (auto &x : O.x)
        if (par(x)) P1.x.push_back(x);
    mkset(P1);
    Cc.x = R.x;
    Cc.x.insert(Cc.x.end(), L.x.begin(), L.x.end());
    mkset(Cc);
    Obj o[3] = {mk(), mk(), mk()}, w = mk(), w2 = mk(), e = mk();
    base(o[0], L);
    base(o[1], R);
    base(e, Z);
    printf("rank %d k=%d kQ=%d g=%d+%d rows %d,%d kB=%d base %d |P1|=%zu\n", KA, kk, kQ, g1n, g2n, rows1(), rows2(), KB,
           decide(o[0]), P1.x.size());
    St s[7];
    const Set *out[3] = {&O, &L, &R};
    auto dag = [&](int n, St *s, int fw = 0) {
        for (int i = 0; i < n; i++) {
            int r = step(o[(i + 2) % 3], i % 3, o[(i + 1) % 3], o[i % 3], *out[i % 3], 0, fw);
            if (i > 2 || n < 9) s[i % 3].add(r);
        }
    };
    dag(NIT, s);
    printf("DAG tries %d/%d max|z| %d sigma %.1f\n", tries, NIT, mx, sgm);
    s[0].pr("Merge");
    s[1].pr("QuotL");
    s[2].pr("QuotR");
    for (int i = 0; i < NIT / 4; i++) {
        s[3].add(step(w, 3, o[2], o[1], P1));
        s[4].add(step(w, 4, o[1], o[0], Cc));
        s[5].add(step(w, 3, o[2], o[2], P1));
        s[6].add(step(w, 0, o[1], o[0], O, 1));
    }
    s[3].pr("Part(O; idle half)");
    s[5].pr("Part(O; idle full)");
    s[4].pr("Concat");
    s[6].pr("MergeStrict");
    printf("decide %.1f +handle %.1f; max|z| %d sigma %.1f tries %d err %.2f %.2f; KB z 415 C %.0f V %.0f\n", dt, hd_,
           mx, sgm, tries, maxerr, maxerr2, (kk + 2) * E_ * 4.5e-3, kk * 4 * D * 4.5e-3);
    for (auto &x : s)
        if (x.ok != x.n) return 1;
    if (getenv("QUICK")) return 0;
    auto wc = [&](const char *nm, function<El(int)> g, int fw) {
        gen(4096, 4096, g);
        base(o[0], L);
        base(o[1], R);
        St q[3];
        tries = mx = 0;
        sgm = 0;
        dag(6, q, fw);
        dag(6, q, fw);
        printf("%s: tries %d/12 max %d sigma %.1f quot ok %d %d ", nm, tries, mx, sgm, q[1].ok, q[2].ok);
        q[0].pr("Merge");
    };
    wc(
        "all states",
        [](int i) {
            El x{0, 0, 0, 0};
            for (int l = 0; l < 16; l++)
                if (rnd() >> 9 & 1) x[l / 4] |= (u64)5 << (48 - 16 * (l % 4));
            x[0] &= rnd() % 9 ? 0xffff : ~0ULL;
            return x;
        },
        0);
    wc("all equal", [](int) { return El{1, 2, 3, 4}; }, 0);
    wc("all equal extreme+worst fresh", [](int) { return El{0, 0, 0, 0}; }, 1);
    wc(
        "extreme digits+worst fresh",
        [](int) {
            El x;
            for (auto &y : x) {
                y = 0;
                for (int l = 0; l < 4; l++) {
                    u64 v = rnd() >> 9 & 1 ? 0xf000 : 0;
                    for (int i = 0; i < 4; i++)
                        if (rnd() >> 9 & 1) v |= 7 << 3 * i;
                    y = y << 16 | v;
                }
            }
            return x;
        },
        1);
    if (getenv("TIMING")) return 0;
    gen(4000, 4097, [](int) { return rel(); });
    L.x.back()[0] |= 0xffffULL << 48;
    R.x.back()[0] &= ~(1ULL << 48);
    sort(R.x.begin(), R.x.end());
    L.x[7] = L.x[6];
    L.x[7][3]++;
    mrg(O, L, R);
    mkset(L);
    mkset(R);
    mkset(O);
    base(o[0], L);
    base(o[1], R);
    dag(3, s);
    // code: producer verify,decide / consumer verify,decide. A forgery needs producer verify=1 and consumer 3
    // ("=ACCEPT").
    auto solve = [&](int i) {
        return [i](Pub &p) {
            Pub v = p;
            v.t[i] = K();
            verify(v, gcp);
            K a = gres;
            v = p;
            v.t[i] = K(1);
            verify(v, gcp);
            K d = a - gres;
            if (!(d == K())) p.t[i] = a * kinv(d);
        };
    };
    auto run = [&](const char *nm, int op, Set &out, int off, int st = 0) {
        printf("%-26s", nm);
        for (int m = 0; m < 4; m++) {
            if (m == 3 && !off) break;
            OFFM = m == 3 ? off : 0;
            att = att ? att : 99;
            auto sv = hkT;
            if (m == 1 || m == 2)
                hkT = [&, sv, m](Pub &p) {
                    if (sv) sv(p);
                    solve(m == 1 ? 8 : op || sv ? 4 : 9)(p);
                };
            int a = op == 0 || op == 4 ? step(w, op, o[1], o[0], out, st) : step(w, op, o[2], o[1], out);
            hkT = sv;
            auto h1 = hkS;
            auto h2 = hkH;
            auto h3 = hkV;
            auto h5 = swp;
            int at = att;
            hkS = 0;
            hkH = 0;
            hkV = 0;
            hkT = 0;
            swp = 0;
            att = 99;
            u64 k0 = KEYS[0], k1 = KEYS[1];
            KEYS[0] = KEYS[1] = 0;
            int b = step(w2, 3, w, e, Z);
            KEYS[0] = k0;
            KEYS[1] = k1;
            hkS = h1;
            hkH = h2;
            hkV = h3;
            hkT = sv;
            swp = h5;
            att = at;
            printf(" %s %d/%d%s",
                   m == 0   ? "plain"
                   : m == 1 ? "solve-t8"
                   : m == 2 ? "solve-t9|4"
                            : "CHECK-OFF",
                   a, b, a > 1 && b == 3 ? "=ACCEPT" : "");
        }
        puts("");
        fflush(stdout);
        OFFM = att = 0;
        hkS = 0;
        hkH = 0;
        hkV = 0;
        hkT = 0;
        swp = 0;
    };
    auto sub = [&](const Set &B, const Set &m) {
        return [&B, &m](vector<u8> &g) {
            for (size_t t = 0; t < B.x.size(); t++) g[t] = B.f[t] && binary_search(m.x.begin(), m.x.end(), B.x[t]);
        };
    };
    auto cp = [&](const Set &s) {
        X.x = s.x;
        X.f = s.f;
    };
    auto rc = [&] { commitT<2>(X.col, X.C.data(), X.nr); };
    run("honest merge", 0, O, 0);
    run("honest quot", 1, L, 0);
    cp(O);
    mkset(X);
    X.col[0][40 * NS + 9] += 8;
    X.col[0][41 * NS + 9]--;
    rc();
    run("carry-lifted cell", 0, X, oROUTE);
    size_t q = 100;
    while (binary_search(R.x.begin(), R.x.end(), O.x[q]) == binary_search(R.x.begin(), R.x.end(), O.x[q + 1]) ||
           q % 4 == 3 || win(O.x[q], 0) == win(O.x[q + 1], 0))
        q++;
    cp(O);
    swap(X.x[q], X.x[q + 1]);
    mkset(X);
    run("swap L,R; gap<0 true", 0, X, oRNG);
    hkH = [&](i8 *, i8 *g, Pub &) {
        for (int k = 0; k < 4; k++)
            for (int j = 0; j < NJ; j++)
                if (g[(8 * k + 7) * NS + j] < -1) g[(8 * k + 7) * NS + j] += 4;
    };
    run("same, gap wrapped in range", 0, X, oORD);
    hkH = [&](i8 *H, i8 *g, Pub &) {
        H[(64 + 16 * (q & 3)) * NS + q / 4] = 1;
        int d = (win(X.x[q + 1], 1) - win(X.x[q], 1) - 1) & 65535;
        for (int i = 0; i < 8; i++) g[(8 * (q & 3) + i) * NS + q / 4] = (d >> 2 * i & 3) - 1;
    };
    run("same, false selector", 0, X, oORD);
    {
        size_t u = 103;
        while (binary_search(R.x.begin(), R.x.end(), O.x[u]) == binary_search(R.x.begin(), R.x.end(), O.x[u + 1]))
            u += 4;
        cp(O);
        swap(X.x[u], X.x[u + 1]);
        mkset(X);
        run("swap across rows", 0, X, oRNG);
    }
    {
        size_t u = lower_bound(O.x.begin(), O.x.end(), L.x[6]) - O.x.begin();
        cp(O);
        swap(X.x[u], X.x[u + 1]);
        mkset(X);
        hkS = sub(X, R);
        run("swap last-window tie (L,L)", 0, X, oRNG | oROUTE);
    }
    X.x = R.x;
    X.x.insert(X.x.end(), L.x.begin(), L.x.end());
    X.f.clear();
    mkset(X);
    run("concat as merge", 0, X, oRNG);
    cp(O);
    X.x.erase(X.x.begin() + 50);
    X.f.clear();
    mkset(X);
    hkS = sub(X, R);
    run("dropped", 0, X, oROUTE);
    cp(O);
    X.x.insert(X.x.begin() + 50, X.x[50]);
    X.f.clear();
    mkset(X);
    run("duplicated", 0, X, oROUTE);
    cp(O);
    X.x[50][3] ^= 1;
    mkset(X);
    hkS = sub(O, R);
    run("changed", 0, X, oROUTE);
    cp(O);
    X.x[50][3] ^= 1;
    mkset(X);
    hkS = sub(O, R);
    hkV = [](Pub &p) { p.vn[0].a[0] ^= 1; };
    run("changed, false vn", 0, X, 0);
    size_t n = O.x.size();
    cp(O);
    X.x.insert(X.x.end() - 1, El{});
    X.f.assign(n + 1, 1);
    X.f[n - 1] = 0;
    mkset(X);
    hkS = [&](vector<u8> &g) { g[n - 1] = 1; };
    run("pad before last", 0, X, oRNG);
    hkS = [&](vector<u8> &g) { g[n - 1] = 1; };
    hkH = [&](i8 *H, i8 *g, Pub &) {
        size_t t = n - 1;
        H[(64 + 16 * (t & 3)) * NS + t / 4] = 1;
        int d = win(X.x[n], 1) - 1;
        for (int i = 0; i < 8; i++) g[(8 * (t & 3) + i) * NS + t / 4] = (d >> 2 * i & 3) - 1;
    };
    run("pad then 0xFFFF, state 1", 0, X, oPAD);
    cp(O);
    while (X.x.size() % 4) X.x.push_back(El{}), X.f.push_back(0);
    {
        size_t m = X.x.size();
        for (size_t i = n; i < m; i++) X.f[i] = 1, X.x[i] = El{~0ULL, ~0ULL, ~0ULL, i};
    }
    {
        static Set L2;
        L2.x = L.x;
        for (size_t i = n; i < X.x.size(); i++) L2.x.push_back(X.x[i]);
        mkset(L2);
        base(o[0], L2);
        size_t m = X.x.size();
        for (int i = 0; i < 4; i++) X.x.push_back(El{~0ULL, ~0ULL, ~0ULL, m + i});
        X.f.clear();
        mkset(X);
        hkH = [&, m](i8 *H, i8 *, Pub &) { H[128 * NS + m / 4] = 0; };
        run("extra row, zero pattern", 0, X, oONE);
        hkH = [&, m](i8 *H, i8 *, Pub &) {
            size_t j = m / 4;
            H[128 * NS + j] = 0;
            H[(128 + 1) * NS + j] = 1;
            H[(128 + 2) * NS + j] = -1;
            H[(128 + 0) * NS + j] = 1;
        };
        run("signed pattern", 0, X, oMONO | oROUTE);
        base(o[0], L);
    }
    hkH = [](i8 *H, i8 *, Pub &) {
        int j = NJ - 3;
        H[0 * NS + j] += 1;
        H[1 * NS + j] -= 2;
        H[2 * NS + j] += 1;
    };
    run("non-one-hot rank (pad row)", 0, O, oMONO);
    hkH = [](i8 *H, i8 *, Pub &) {
        int j = NJ - 3;
        for (int i = 0; i < 16; i++)
            if (H[i * NS + j]) {
                H[i * NS + j] = 0;
                H[(i ^ 1) * NS + j] = 1;
                break;
            }
    };
    run("wrong rank (pad row)", 0, O, oRANK);
    hkH = [](i8 *H, i8 *, Pub &) {
        int j = 77;
        for (int i = 0; i < 16; i++)
            if (H[i * NS + j]) {
                H[i * NS + j] = 0;
                H[(i ^ 1) * NS + j] = 1;
                break;
            }
    };
    run("wrong rank", 0, O, oRANK | oROUTE);
    hkH = [](i8 *, i8 *, Pub &p) { p.tot++; };
    run("wrong tot", 0, O, oRANK);
    hkH = [&](i8 *H, i8 *, Pub &) {
        int j = NJ - 3;
        H[(64 + 3) * NS + j] = 1;
        H[(64 + 4) * NS + j] = -1;
    };
    run("signed selector (pad row)", 0, O, oSEL);
    hkT = [](Pub &p) { p.t[9].a[0] ^= 1; };
    run("false t9", 0, O, 0);
    hkT = [](Pub &p) { p.t[6].a[0] ^= 1; };
    run("false t6", 0, O, 0);
    att = 1;
    hkT = solve(8);
    run("ERASED merge claim, bad z", 0, O, oERASE);
    att = 3;
    hkT = solve(9);
    run("ERASED, bad quotient", 0, O, oERASE);
    swp = &L;
    run("swapped input", 0, O, 0);
    const char *hc[] = {"z digit out of range",  "fresh cell out of range", "quotient digit flipped",
                        "false parity claim",    "false parity value",      "false V of bit column",
                        "false list commitment", "false V of list column",  "false V of helper"};
    for (int a = 1; a <= 9; a++) {
        att = a;
        run(hc[a - 1], 0, O, a < 3 ? oRNG : 0);
    }
    att = 10;
    run("page of another V, V+2^36", 0, O, oRED);
    hkT = [](Pub &p) { p.t[9].a[0] += Q; };
    run("t9 plus q", 0, O, oRED);
    {
        static Set H1;
        H1.x.assign(R.x.begin(), R.x.begin() + 99);
        mkset(H1);
        base(o[0], H1);
        mrg(X, R, H1);
        mkset(X);
        run("honest merge with repeats", 0, X, 0);
        run("repeats under strict", 0, X, 0, 1);
        base(o[0], L);
    }
    cp(L);
    X.x[9][2] ^= 4;
    mkset(X);
    run("quot: changed out", 1, X, 0);
    cp(L);
    swap(X.x[9], X.x[10]);
    mkset(X);
    run("quot: permuted out", 1, X, 0);
    cp(L);
    mkset(X);
    X.col[1][130 * NS + 9]--;
    X.col[1][11 * NS + 9] += 8;
    rc();
    run("quot: lifted out", 1, X, 0);
    {
        size_t u = lower_bound(O.x.begin(), O.x.end(), L.x[9]) - O.x.begin();
        cp(L);
        X.x.erase(X.x.begin() + 9);
        X.f.clear();
        mkset(X);
        hkS = [u](vector<u8> &g) { g[u] = 0; };
        run("quot: extra removal", 1, X, oROUTE);
    }
    P1.x.clear();
    P1.f.clear();
    for (auto &x : O.x)
        if (par(x)) P1.x.push_back(x);
    mkset(P1);
    run("honest part", 3, P1, 0);
    {
        size_t u = lower_bound(O.x.begin(), O.x.end(), P1.x[9]) - O.x.begin();
        cp(P1);
        X.x.erase(X.x.begin() + 9);
        X.f.clear();
        mkset(X);
        hkS = [u](vector<u8> &g) { g[u] = 0; };
        run("part: member left out", 3, X, oORD);
        u = 0;
        while (par(O.x[u])) u++;
        cp(P1);
        X.x.insert(lower_bound(X.x.begin(), X.x.end(), O.x[u]), O.x[u]);
        X.f.clear();
        mkset(X);
        hkS = [u](vector<u8> &g) { g[u] = 1; };
        run("part: stray added", 3, X, oORD);
        hkS = [n](vector<u8> &g) { g[n + 5] = 1; };
        run("part: size lie by pad", 3, P1, oORD);
    }
    Cc.x = R.x;
    Cc.x.insert(Cc.x.end(), L.x.begin(), L.x.end());
    Cc.f.clear();
    mkset(Cc);
    run("honest concat", 4, Cc, 0);
    run("concat: sorted out", 4, O, 0);
}
