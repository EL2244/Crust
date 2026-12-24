// main.cpp: FILE REPS [t] : honest head proofs, then false witnesses and statements against the constraints;
// t: times only
#include "proof.h"

#include "lines.h"
#include <set>
#include <string>
void p_sync();
const char *p_fams();
extern int LIE, LIX, UNCHECKED;
int main(int argc, char **av) {
    u8 net[32] = {1, 2, 3};
    gp_init(net);
    int reps = atoi(av[2]);
    Stm *s = (Stm *)big(sizeof(Stm));
    Wit *w = (Wit *)big(sizeof(Wit));
    u8 *B = (u8 *)big(BSZ + 64), *z = (u8 *)big(BSZ + 64), stub[448], ck[32], ty[32];
    params(ty);
    static PX_ X, X0;
    static PW_ W, W0;
    u64 port[16];
    FILE *f = fopen(av[1], "rb");
    if (!f || fread(&X, sizeof X, 1, f) + fread(&W, sizeof W, 1, f) + fread(port, 128, 1, f) != 3)
        return puts("read"), 1;
    PXS = &X;
    PWT = &W;
    X0 = X;
    W0 = W;
    s->pad = 2;
    memcpy(s->id, ty, 32);
    g32("nx", (u8 *)&X, sizeof X, s->nx);
    g32("ck", (u8 *)&W, sizeof W, (u64 *)ck);
    long m = 0;
    for (int i = 0; i < 7; i++)
        m += ((i ? 96 - 64 * MS_ : 96 - PCB) + MO[i + 1] - MO[i] -
              (i > 5   ? ZT
               : i > 4 ? 16 * KD
                       : 0)) /
                 136 +
             1 + SD_ + (i ? MS_ : (4096 + PCB) / 136 + 1);
    printf("lines %d: blocks %d, rows %d, equations %u; Check makes %d x (%d + %d) + %ld = %ld hash calls\n", GN, BETA,
           64 * NDG, CI.ne, TQ, CLC, LV, m, TQ * (CLC + LV) + m);
    std::vector<double> a, b, c;
    int ok = 0;
    for (int r = 0; r < reps; r++) {
        ck[0] = r;
        double g = tgr, t = now();
        int p = prove(s, w, ck, stub, B);
        t = now() - t;
        double u = now();
        int q = check(s, stub, B);
        u = now() - u;
        ok += !p && !q && !memcmp(B + oP + 16 * 16, port, 64);
        if (p || q) printf("prove %x check %x\n", p, q);
        if (r) a.push_back(t), b.push_back(t - tgr + g), c.push_back(u);
    }
    for (auto *v : {&a, &b, &c}) std::sort(v->begin(), v->end());
    size_t n = gp_wire(B, z, gp_wflag(s));
    printf("honest proofs accepted, with the generator's port: %d of %d; body %zu bytes\n", ok, reps, n);
    B[oP2] ^= 1;
    int b1 = check(s, stub, B);
    B[oP2] ^= 1;
    X.nf[GN - 1][0] ^= 1;
    int b2 = check(s, stub, B);
    X = X0;
    printf("refused: a changed body %d, a changed name %d\n", !!b1, !!b2);
    if (reps > 1) {
        double mean = 0;
        for (double t : a) mean += t / a.size();
        fprintf(stderr,
                "head proof, %d lines: prove mean %.0f ms; without grinding median %.0f ms; Check median %.2f ms\n", GN,
                mean, b[b.size() / 2], c[c.size() / 2]);
    }
    if (argc > 3) return 0;
    std::set<std::string> sole;
    static Ports po;
    std::vector<int> bad;
    srand(7);
    int live = 0;
    for (auto &u : X.num) live += !!(u[0] & 4095);
    auto R = [](int k) { return rand() % k; };
    auto RL = [&](int k) { return GN - live + R(k); }; // the idle lines come first
    auto run = [&](const char *nm, auto pre, auto post) {
        int tk = 0;
        std::set<std::string> fs;
        for (int i = 0; i < 20; i++) {
            X = X0;
            W = W0;
            pre();
            fill(s, w, &po);
            post();
            tk += !chk(s, &po, &bad);
            for (int j : bad) fs.insert(CI.fam[j]);
            if (bad.size() == 1) sole.insert(CI.fam[bad[0]]);
        }
        printf("%s: taken %d of 20;", nm, tk);
        for (auto &x : fs) printf(" [%s]", x.c_str());
        puts("");
    };
    auto no = [] {};
    auto ring = [&] {
        int i;
        do i = RL(live);
        while ((X.num[i][0] & 4095) < 3);
        return i;
    };
    run("honest", no, no);
    run("free word moved", [&] { W.t[RL(live)].cr[R(8)] ^= 1; }, no);
    run("nf or a moved", [&] { X.nf[RL(live)][R(12)] ^= 2; }, no);
    run("bit 0 of a name moved", [&] { X.nf[RL(live)][4 * R(3)] ^= 1; }, no);
    run(
        "two groups' names exchanged",
        [&] {
            int i = RL(live - 1);
            std::swap(X.nf[i], X.nf[i + 1]);
        },
        no);
    run("nx moved", [&] { X.nx[RL(live)][R(4)] ^= 1; }, no);
    run("d1 moved", [&] { X.d1[RL(live)][R(7)] ^= 8; }, no);
    run("ring border moved", [&] { X.num[ring()][0] ^= 1ULL << 33; }, no);
    run("place moved", [&] { X.num[RL(live)][0] ^= 4096 << R(3); }, no);
    run("root off the table, d1 follows", [&] { W.t[RL(live)].rt[R(8)] ^= 1; }, p_sync);
    run("other l on the same root, d1 follows", [&] { W.t[RL(live)].l ^= 1 << R(12); }, p_sync);
    run("window moved by 16", [&] { X.lo += 16; }, no);
    run("table word moved", [&] { X.tab[W.t[RL(live)].l - X.lo >> 4][R(8)] ^= 1; }, no);
    run("port moved", no, [&] { po.B[R(8)] ^= 1; });
    auto F = [&](int i) { return X.num[i % GN][0] >> 33 & 1; };
    auto mid = [&] {
        int i;
        do i = RL(live);
        while (F(i));
        return i;
    };
    auto last = [&](int i) {
        while (!F(i + 1)) i++;
        return i;
    };
    puts("one lie, all later values and the statement follow it:");
    auto lone = [&] {
        for (int k = 0;; k++) {
            int i = RL(live), c = 0;
            for (auto &t : W.t) c += t.l >> 4 == W.t[i].l >> 4;
            if (c < 2 || k > 999) return i;
        }
    };
    auto tell = [&](int k) {
        LIE = k;
        LIX = lone();
        if (k == 48) {
            do LIX = 1 + RL(live - 1);
            while (!F(LIX - 1) || !F(LIX) || !F(LIX + 1));
            memcpy(W.t[LIX].Bp, W.t[LIX - 1].B, 64);
            memcpy(W.t[LIX - 1].Bp, W.t[LIX].B, 64);
        }
        if (k == 49 || k == 50) {
            LIX = mid();
            W.t[last(LIX)].B[0] ^= 1;
            W.t[LIX].Bp[0] ^= k > 49;
        }
    };
    for (int k = 1; k < 52; k++) {
        char nm[16];
        sprintf(nm, " lie %d", k);
        run(nm, [&] { tell(k); }, [&] { LIE = 0, p_sync(); });
    }
    run(" link", [&] { W.t[mid() - 1].B[3] ^= 1; }, p_sync);
    run(" honest, synced", no, p_sync);
    if (GN == 128) {
        X = X0;
        W = W0;
        fill(s, w, &po);
        long n = 0, fr = 0;
        printf("bits of read rows that no equation meets (block, place, phase, lane.bit):");
        for (int g = 0; g < NGR; g++)
            if (RD_[g])
                for (int l = 0; l < 26; l++)
                    for (int b : {0, 31, 32, 33, 34, 47, 48, 61, 62, 63}) {
                        if (l < 23 && b != g % 2 * 63 || l > 24 && b < 61) continue;
                        u64 &x = RW[g][l][5];
                        x ^= 1ULL << b;
                        n++;
                        int z = chk(s, &po, &bad);
                        if (bad.size() == 1) sole.insert(CI.fam[bad[0]]);
                        if (!z) {
                            fr++;
                            if (l < 24) printf(" %d,%d,%d,%d.%d", g >> 7, g & 31, g >> 5 & 3, l, b);
                        }
                        x ^= 1ULL << b;
                    }
        printf("; %ld of %ld flips free (lanes below 24 are listed)\n", fr, n);
    }
    if (GN == 128) {
        int lies = 0, refused = 0, alone = 0, passed = 0; // the same lies, proved and given to Check
        auto attempt = [&](int family) {
            DELF = family;
            params(ty);
            memcpy(s->id, ty, 32);
            prove(s, w, ck, stub, B);
            int q = check(s, stub, B);
            DELF = -1;
            return q;
        };
        UNCHECKED = 1;
        for (int k = 1; k < 52; k++) {
            X = X0, W = W0;
            tell(k);
            fill(s, w, &po);
            p_sync();
            if (chk(s, &po, &bad)) {
                g32("nx", (u8 *)&X, sizeof X, s->nx);
                lies++, refused += !!attempt(-1);
                if (bad.size() == 1) alone++, passed += !attempt(bad[0]);
            }
            LIE = 0;
        }
        printf("proofs of lies refused by Check: %d of %d; accepted without the one family that refuses: %d of %d\n",
               refused, lies, passed, alone);
    }
    printf("families %s\nnever sole:", p_fams());
    for (auto f : CI.fam)
        if (!sole.count(f)) printf(" [%s]", f);
    puts("");
    return 0;
}
