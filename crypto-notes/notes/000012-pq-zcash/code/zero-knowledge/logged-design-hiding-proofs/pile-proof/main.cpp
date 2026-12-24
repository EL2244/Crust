// main.cpp FILE REPS [ALL]: makes and verifies honest pile proofs. It then gives false witnesses and statements to the
// constraint checker, and one of each kind that the fill program can make to the prover and verifier. main.cpp tables
// CONTROLS JOBS: checks the constraint tables against the relation (relation.h).
#include "proof.h"
#include "piles.h"
#include <set>
#include <string>
u64 *p_cell(int, int, int);
int p_nsw(int);
void p_sync();
const char *p_fams();
int p_relation(int, int);
extern int LIE, LIX, FORCE;
int main(int ac, char **av) {
    u8 pid[32] = {1, 2, 3};
    gp_init(pid);
    if (!strcmp(av[1], "tables")) // tables CONTROLS JOBS
        return p_relation(atoi(av[2]), atoi(av[3])) > 0;
    int reps = atoi(av[2]),
        all = ac > 3 ? atoi(av[3]) : 0; // all > 0: the exhaustive test too; all < 0: honest proofs only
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
    printf(
        "N %d blocks %d rows %d (groups of 64: %d) switches %d equations %u ends %zu cross groups %zu signatures %zu patterns %zu; Check calls %d x (%d + %d) + %ld = %ld\n",
        GN, BETA, 64 * NDG, NDG, p_nsw(0) + p_nsw(1), CI.ne, CI.E.size(), XG.size(), SG.size(), XQ.size(), TQ, CLC, LV,
        m, TQ * (CLC + LV) + m);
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
    printf("honest %d of %d (port as the generator's); wire %zu B\n", ok, reps, n);
    if (reps > 1)
        fprintf(stderr, "prove least %.0f median %.0f ms (less grinding %.0f, %.0f); Check %.2f, %.2f ms\n", a[0],
                a[a.size() / 2], b[0], b[b.size() / 2], c[0], c[c.size() / 2]);
    for (int i = 0; i < 40; i++)
        if (lnm[i]) fprintf(stderr, "%s %.1f, ", lnm[i], lap[i]);
    fputs("\n", stderr);
    if (all < 0) return 0;
    std::set<std::string> sole;
    static Ports po;
    std::vector<int> bad;
    srand(7);
    int live = 0, nn = 0;
    while (live < GN && X.num[live][0] & 4095) nn += X.num[live][0] >> 33 & 1 ? X.num[live][0] & 4095 : 0, live++;
    auto R = [](int k) { return rand() % k; };
    auto src = [&](u32 *p, u32 v) {
        int i = 0;
        while (p[i] != v) i++;
        return i;
    };
    int whole = 1; // 0 for changes made to the rows after the fill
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
        if (whole) { // once more, through the prover and the verifier
            X = X0;
            W = W0;
            pre();
            int lie = LIE;
            fill(s, w, &po);
            post();
            LIE = lie;
            g32("nx", (u8 *)&X, sizeof X, s->nx);
            FORCE = 1;
            prove(s, w, ck, stub, B);
            FORCE = LIE = 0;
            printf(" verifier %s;", check(s, stub, B) ? "refuses" : "accepts");
        }
        for (auto &x : fs) printf(" [%s]", x.c_str());
        puts("");
    };
    auto no = [] {};
    // 1 if sending source i to entry v brings some entry another word than the honest one, which shows in the port
    auto misroutes = [&](int i, int v) {
        u32 t = W.pn[i];
        W.pn[i] = v;
        fill(s, w, &po);
        W.pn[i] = t;
        return memcmp(po.B, port, 64) != 0;
    };
    auto ring = [&] {
        int i;
        do i = R(live);
        while ((X.num[i][0] & 4095) < 3);
        return i;
    };
    run("honest", no, no);
    run("free words moved (control: d1 must refuse)", [&] { W.t[R(live)].rt[R(8)] ^= 1; }, no);
    run(
        "two nf swapped",
        [&] {
            int i = R(nn - 1);
            std::swap(X.nf[i], X.nf[i + 1]);
        },
        no);
    run("junk entry for a name", [&] { X.nf[R(nn)][1] ^= rand(); }, no);
    run("bit 0 of a name moved", [&] { (R(2) ? X.nf[R(nn)] : X.psi[R(live)])[0] ^= 1; }, no);
    run(
        "name dropped: a live word sent to a pad entry",
        [&] {
            int i = R(nn);
            std::swap(W.pn[src(W.pn, i)], W.pn[src(W.pn, 2 * GN - 1)]);
            memcpy(X.nf[i], X.nf[2 * GN - 1], 32);
        },
        no);
    run(
        "one source to two entries",
        [&] {
            int i, v;
            do i = R(2 * live), v = R(nn);
            while (!misroutes(i, v));
            W.pn[i] = v;
        },
        no);
    run("other y in the ticket", [&] { W.t[R(live)].y[0][R(8)] ^= 2; }, no);
    run("other oc", [&] { X.oc[R(live)][R(8)] ^= 4; }, no);
    run("other Psi", [&] { W.Psi[R(live)][R(8)] ^= 1; }, no);
    run(
        "psi swapped",
        [&] {
            int i = R(live - 1);
            std::swap(X.psi[i], X.psi[i + 1]);
        },
        no);
    run(
        "pairs misrouted",
        [&] {
            int i = R(live - 1);
            std::swap(W.pk[i], W.pk[i + 1]);
        },
        no);
    run(
        "live pair at a pad entry",
        [&] {
            int i = R(live);
            std::swap(W.pk[src(W.pk, i)], W.pk[src(W.pk, GN - 1)]);
            memcpy(X.psi[i], X.psi[GN - 1], 32);
            memcpy(X.oc[i], X.oc[GN - 1], 64);
            memcpy(W.Psi[i], W.Psi[GN - 1], 64);
        },
        no);
    whole = 0;
    for (int k = 0; k < 4; k++)
        run(k == 0   ? "network: stored word"
            : k == 1 ? "network: a + b"
            : k == 2 ? "network: product"
                     : "network: bit",
            no, [&] {
                int n = R(2);
                p_cell(n, R(p_nsw(n)), k)[64 * R(8)] ^= 1ULL << R(64);
            });
    run("network: switch on unequal words turned whole", no, [&] {
        int n = R(2);
        u64 *x;
        do x = p_cell(n, R(p_nsw(n)), 3);
        while (SW1 ? x[0] == x[512] : !x[512]);
        if (SW1) x[64 * 24] ^= 1;
        for (int j = 0; j < 8; j++)
            if (SW1)
                x[64 * (16 + j)] ^= x[64 * j] ^ x[64 * (8 + j)];
            else
                x[64 * j] = ~x[64 * j], x[64 * (16 + j)] = x[64 * j] & x[64 * (8 + j)];
    });
    whole = 1;
    run("ring border moved", [&] { X.num[ring()][0] ^= 1ULL << 33; }, no);
    run("n, g or e moved", [&] { X.num[R(live)][0] ^= 1ULL << R(33); }, no);
    run("d1 moved", [&] { X.d1[R(live)][R(7)] ^= 8; }, no);
    run(
        "two groups of different rings exchanged",
        [&] {
            int i = ring(), j;
            do j = ring();
            while (j == i || (X.num[i][0] ^ X.num[j][0]));
            std::swap(W.t[i], W.t[j]);
            std::swap(X.d1[i], X.d1[j]);
            std::swap(W.pk[i], W.pk[j]);
            for (int u = 0; u < 2; u++) std::swap(W.pn[2 * i + u], W.pn[2 * j + u]);
        },
        no);
    run(
        "nonce or sibling moved",
        [&] {
            int i = R(live);
            if (R(2))
                W.t[i].nonce ^= 1;
            else
                W.t[i].sib[R(3)][R(8)] ^= 1;
        },
        no);
    whole = 0;
    run("port moved", no, [&] { po.B[R(8)] ^= 1; });
    auto F = [&](int i) { return X.num[i % GN][0] >> 33 & 1; };
    auto mid = [&] {
        int i;
        do i = R(live);
        while (F(i));
        return i;
    };
    auto last = [&](int i) {
        while (!F(i + 1)) i++;
        return i;
    };
    whole = 1;
    puts("one lie, all later values and the statement follow it:");
    for (int k = 1; k < 47; k++) {
        char nm[16];
        sprintf(nm, " lie %d", k);
        run(
            nm,
            [&] {
                LIE = k;
                LIX = k > 40 ? 2 * R(live / 2) : R(k > 30 ? nn / 2 : live);
                if (k == 24) {
                    do LIX = 1 + R(live - 1);
                    while (!F(LIX - 1) || !F(LIX) || !F(LIX + 1));
                    memcpy(W.t[LIX].in, W.t[LIX - 1].out, 64);
                    memcpy(W.t[LIX - 1].in, W.t[LIX].out, 64);
                }
                if (k == 25 || k == 26) {
                    LIX = mid();
                    W.t[last(LIX)].out[0] ^= 1;
                    W.t[LIX].in[0] ^= k > 25;
                }
            },
            [&] {
                LIE = 0;
                p_sync();
            });
    }
    run(" link", [&] { W.t[mid() - 1].out[3] ^= 1; }, p_sync);
    run(" oc", no, [&] { X.oc[R(live)][2] ^= 1; });
    run(" honest, synced", no, p_sync);
    if (GN == 128) {
        X = X0;
        W = W0;
        long tries = 0, same = 0, wrong = 0;
        for (int i = 0; i < 2 * live && all; i++)
            for (int v = 0; v < nn; v++) {
                int lie = misroutes(i, v), taken = !chk(s, &po, 0);
                tries++, same += !lie, wrong += lie == taken;
            }
        if (all)
            printf(
                "every source sent to every entry: %ld tries, %ld leave each entry its word, verdicts that differ from this %ld\n",
                tries, same, wrong);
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
                            if (l < 25 && (g < 128 || g % 32 < 1))
                                printf(" %d,%d,%d,%d.%d", g >> 7, g & 31, g >> 5 & 3, l, b);
                        }
                        x ^= 1ULL << b;
                    }
        printf("; %ld of %ld flips free (lanes below 25 of block 0 and of first places are listed)\n", fr, n);
    }
    printf("families %s\nnever sole:", p_fams());
    for (auto f : CI.fam)
        if (!sole.count(f)) printf(" [%s]", f);
    puts("");
    return 0;
}
