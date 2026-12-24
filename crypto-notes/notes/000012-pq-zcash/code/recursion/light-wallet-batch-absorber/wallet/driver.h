// Benchmark and tests. Counts go to stdout, timings to stderr.
#define T(...) fprintf(stderr, __VA_ARGS__)
#include <math.h>
#include "../../../shared/gate-statement/sample.h"
int main(int c, char **a) {
    if (c < 6) return T("arguments: opened columns, row width, columns, rows, tests (see tests.sh)\n"), 1;
    init();
    int kap = atoi(a[1]), n = atoi(a[3]), nt = atoi(a[5]);
    kk = atoi(a[2]);
    RR = atoi(a[4]);
    int by = col_init(kap, kk, n, RR);
    for (int p = 0; p < 96; p++)
        for (int c = 0; c < 160; c++) put(Tb(p, c / 8), c % 8, rk()), tx(p, c) = p < 94 ? rn() >> 24 : 0;
    for (int i = 0; i < sizeof TL / 8; i++) ((u64 *)TL)[i] = rn();
    alignas(64) static Wit w, w2;
    static Pub x, x2;
    u64 sd[4] = {rn(), rn()};
    x.par = K{kap << 24 | kk << 16 | RR, n};
    mkw(w, x, 1, 1);
    publish();
    memcpy(x.tab, DG, 32);
    if (getenv("TOUCH")) {
        extern char __bss_start, _end, __executable_start, etext;
        for (volatile char *p = &__bss_start; p < &_end; p += 4096) *p = *p;
        for (volatile char *p = &__executable_start; p < &etext; p += 4096) (void)*p;
        {
            volatile char z[1 << 17];
            for (int i = 0; i < 1 << 17; i += 4096) z[i] = 0;
        }
        static char j2[1 << 25];
        if (atoi(getenv("TOUCH")) > 1)
            for (int z = 0; z < 1 << 25; z += 64) j2[z]++;
    }
    u64 t0 = now_ns();
    int sc = step1(x) | run<1>(&w, x, sd);
    t0 = now_ns() - t0;
    std::vector<u64> L[13];
    static char junk[1 << 23];
    u64 mt[11];
    u64 sq = 0;
    int cold = c > 6;
    for (int i = 0; i < 301; i++) {
        if (cold)
            for (int z = 0; z < 1 << 23; z += 64) junk[z]++;
        sd[2]++;
        u64 s = now_ns();
        sc |= step1(x);
        s = now_ns() - s;
        L[12].push_back(s);
        sc |= run<1>(&w, x, sd);
        for (int j = 0; j < 11; j++) L[j].push_back(lap[j]), s += lap[j];
        L[11].push_back(s);
        sq += col_tm()[7];
        for (int j = 0; j < 11; j++)
            if (!i || col_tm()[j] < mt[j]) mt[j] = col_tm()[j];
    }
    u64 t2 = now_ns();
    int ok = run<0>(0, x, 0);
    t2 = now_ns() - t2;
    {
        u64 b = -1, l0[12];
        for (int j = 0; j < 12; j++) l0[j] = -1;
        for (int i = 0; i < 30; i++) {
            col_tm()[11] = 0;
            for (int z = 0; z < 3; z++) run<1>(&w, x, sd);
            vl = 1;
            u64 t = now_ns();
            run<0>(0, x, 0);
            t = now_ns() - t - col_tm()[11];
            vl = 0;
            if (t < b) b = t;
            for (int j = 2; j < 10; j++)
                if (lap[j] < l0[j]) l0[j] = lap[j];
        }
        if (getenv("EXPAND")) {
            u64 m = -1;
            int bd = 0;
            for (int i = 0; i < 200; i++) {
                u64 t = now_ns();
                bd |= col_fast(0);
                t = now_ns() - t;
                if (t < m) m = t;
            }
            printf("expansion mismatch %d\n", bd);
            T("expansion %.0f us ", m / 1e3);
        }
        T("inner verifier %.0f us (", b / 1e3);
        for (int j = 2; j < 9; j++)
            if (j != 4 && j != 7) T("%.0f ", l0[j] / 1e3);
        T(") mean query %.1f us ", sq / 301e3);
    }
    printf("self=%d verify=%d bytes %d", sc, ok, by + 16 * (1 + 67 + 128));
    T("verify %.1f ms first %.0f us | gen commit d head fold tail glue+tab pass merge rs open total table (median, us):",
      t2 / 1e6, t0 / 1e3);
    for (auto &l : L) {
        std::sort(l.begin(), l.end());
        T(" %.0f", l[150] / 1e3);
    }
    T(" min %.0f p25 %.0f | columns:", L[11][0] / 1e3, L[11][75] / 1e3);
    for (int i = 0; i < 11; i++) T(" %.0f", mt[i] / 1e3);
    T("\n");
    int *vc = col_vc();
    printf(" | verifier calls leaf %d tree %d U %d y %d s %d = %d\n", vc[0], vc[1], vc[2], vc[3], vc[4],
           vc[0] + vc[1] + vc[2] + vc[3] + vc[4]);
    if (getenv("TABLE")) {
        vl = 1;
        for (int o = 0; o < 16; o++) EQ[o] = mk8([&](int) { return rk(); });
        u64 b = -1;
        for (int i = 0; i < 50; i++) {
            u64 t = now_ns();
            share();
            t = now_ns() - t;
            if (t < b) b = t;
        }
        onepass = 1;
        run<0>(0, x, 0);
        K g = gout;
        onepass = 2;
        run<0>(0, x, 0);
        g ^= gout;
        printf("one table pass equals direct evaluation: %d\n", !(g[0] | g[1]));
        T("shared pass %.1f us once per batch\n", b / 1e3);
        for (onepass = 1; onepass < 3; onepass++) {
            u64 mn[12];
            for (int j = 0; j < 12; j++) mn[j] = -1;
            for (int i = 0; i < 300; i++) {
                run<0>(0, x, 0);
                for (int j = 2; j < 10; j++)
                    if (lap[j] < mn[j]) mn[j] = lap[j];
            }
            T("verifier field laps, min us:");
            for (int j = 2; j < 10; j++) T(" %d:%.1f", j, mn[j] / 1e3);
            T("\n");
        }
        return 0;
    }
#ifdef ABSORB
    if (getenv("FRONT")) {
        int bad = 0;
        u64 m1 = -1, m2 = -1;
        for (int i = 0; i < 101; i++) {
            sd[2]++;
            mkw(w2, x2, i % 4 != 1 && i % 4 != 3, i % 4 < 2);
            run<1>(&w2, x2, sd);
            bad += run<0>(0, x2, 0) != 0;
            for (int z = 0; z < 5; z++) {
                u64 t = now_ns();
                col_trace(sv);
                u64 u = now_ns();
                col_tabr(1 << 20 | i << 8);
                u64 e = now_ns();
                m1 = std::min(m1, u - t);
                m2 = std::min(m2, e - u);
            }
            bad += col_chk();
            if (i < 2) col_flip();
        }
        nort = 1;
        for (int c = 1; c < 4; c++) {
            int a[2] = {};
            for (int i = 0; i < 50; i++) {
                sd[2]++;
                off = c == 2 ? -3 : -1;
                col_bad(c == 3 ? 100 : 0);
                mkw(w2, x2, 1, 1);
                if (c < 3) w2.v[2]++;
                run<1>(&w2, x2, sd);
                col_yf();
                run<0>(0, x2, 0);
                col_trace(sv);
                for (int z = 0; z < 2; z++) {
                    kil = z * c;
                    col_tabr(i << 8);
                    a[z] += !col_chk();
                }
            }
            printf("cheat %s: identity holds %d/50, with its rows removed %d/50\n",
                   c == 1   ? "mint"
                   : c == 2 ? "mint+false y"
                            : "100 off-code columns",
                   a[0], a[1]);
        }
        printf("honest failures %d/101\n", bad);
        T("trace %.0f us tables %.0f us\n", m1 / 1e3, m2 / 1e3);
        return 0;
    }
#endif
    if (nt < 0) {
        int ac = 0;
        u64 q = 0;
        off = -3;
        w.v[2]++;
        for (int i = 0; i < -nt; i++) {
            sd[2]++;
            run<1>(&w, x, sd);
            ac += !run<0>(0, x, 0);
            int l;
            u8 *p;
            do p = col_fld(6, &l);
            while (l != 8);
            q += 1 + *(uint32_t *)p;
        }
        printf("adaptive mint accepted %d over %llu nonces (predicted %.1f)\n", ac, (unsigned long long)q,
               q * col_pw());
        return 0;
    }
    if (!nt) return 0;
    for (int e = 1; e < 300; e *= 4) {
        int ac = 0;
        for (int i = 0; i < nt; i++) {
            sd[2]++;
            col_bad(e);
            run<1>(&w, x, sd);
            ac += !run<0>(0, x, 0);
        }
        double p = nt;
        for (int i = 0; i < e; i++) p *= (n - kap - i) / (double)(n - i);
        printf("%d off-code columns: accepted %d (miss law %.1f)\n", e, ac, p);
    }
    col_bad(0);
    run<1>(&w, x, sd);
    int ac = 0;
    for (int i = 0; i < nt * 11; i++) {
        int l, k = i % 11;
        u8 *q = k < 7    ? col_fld(k, &l)
                : k == 7 ? (l = 16 * 67, (u8 *)ms)
                : k == 8 ? (l = 16, (u8 *)(up + 1312))
                : k == 9 ? (l = 2048, (u8 *)sv)
                         : (l = 256, (u8 *)&x);
        int z = rn() % l, b = 1 << rn() % 8;
        q[z] ^= b;
        ac += !run<0>(0, x, 0);
        q[z] ^= b;
    }
    printf("proof/x flips accepted %d/%d\n", ac, nt * 11);
#include "../../../shared/gate-statement/statement_tests.h"
