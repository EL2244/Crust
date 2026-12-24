// main.cpp: FILE REPS [t] : honest lift proofs, then false witnesses and statements against the constraints;
// t: times only
#include "proof.h"

#include "lines.h"
#include <set>
#include <string>
void follow();
void RW_flip(int h, int a);
extern int LIE, LIE_AT, UNCHECKED;
int main(int argc, char **av) {
    if (argc < 3 || atoi(av[2]) < 1) return fprintf(stderr, "usage: %s FILE REPS [t]\n", av[0]), 2;
    u8 net[32] = {1, 2, 3}, stub[448], seed[32], ty[32];
    gp_init(net);
    params(ty);
    int reps = atoi(av[2]);
    Stm *s = (Stm *)big(sizeof(Stm));
    Wit *w = (Wit *)big(sizeof(Wit));
    u8 *body = (u8 *)big(BSZ + 64), *wire = (u8 *)big(BSZ + 64);
    static Statement X, X0;
    static Witness W, W0;
    u64 live;
    FILE *f = fopen(av[1], "rb");
    if (!f || !fread(&X, sizeof X, 1, f) || !fread(&W, sizeof W, 1, f) || !fread(&live, 8, 1, f) || live < 1 ||
        live > LINES)
        return puts("read"), 1;
    X_lift = &X, W_lift = &W, X0 = X, W0 = W;
    s->pad = 2; // one group, g = 0
    memcpy(s->id, ty, 32);
    g32("nx", (u8 *)&X, sizeof X, s->nx);
    g32("ck", (u8 *)&W, sizeof W, (u64 *)seed);
    // hash calls of Check: the opened columns with their paths, the seven messages, and with ENC the ports nu,
    // tg, ce
    long msgs = 0, ports = ENC ? 32 + 64 + 104 * LINES : 0;
    for (int i = 0; i < 7; i++)
        msgs += ((i ? 32 : 96 - PCB + ports) + MO[i + 1] - MO[i] -
                 (i > 5   ? ZT
                  : i > 4 ? 16 * KD
                          : 0)) /
                    136 +
                1 + SD_ + (i ? 1 : (4096 + PCB) / 136 + 1);
    printf("lines %d, encrypted witness %d: blocks %d, rows %d, equations %u; Check makes %d x (%d + %d) + %ld "
           "= %ld hash calls\n",
           LINES, ENC, BETA, 64 * NDG, CI.ne, TQ, CLC, LV, msgs, TQ * (CLC + LV) + msgs);
    std::vector<double> all, less, ver;
    int ok = 0;
    for (int r = 0; r < reps; r++) {
        seed[0] = r;
        double g = tgr, t = now();
        int p = prove(s, w, seed, stub, body);
        t = now() - t;
        double u = now();
        int q = check(s, stub, body);
        u = now() - u;
        ok += !p && !q;
        if (r) all.push_back(t), less.push_back(t - tgr + g), ver.push_back(u);
    }
    size_t n = gp_wire(body, wire, gp_wflag(s));
    printf("honest proofs accepted: %d of %d; body %zu bytes\n", ok, reps, n + ports);
    body[oP2] ^= 1;
    int b1 = check(s, stub, body);
    body[oP2] ^= 1;
    X.d1[0][0] ^= 1;
    int b2 = check(s, stub, body);
    X = X0;
    printf("refused: a changed body %d, a changed digest %d\n", !!b1, !!b2);
    if (reps > 1) {
        double mean = 0;
        for (double t : all) mean += t / all.size();
        for (auto *v : {&less, &ver}) std::sort(v->begin(), v->end());
        fprintf(stderr,
                "lift proof, %d lines, encrypted witness %d: prove mean %.0f ms; without grinding median %.0f "
                "ms; Check "
                "median %.2f ms\n",
                LINES, ENC, mean, less[less.size() / 2], ver[ver.size() / 2]);
    }
    if (argc > 3) return ok != reps;
    std::set<std::string> sole;
    static Ports po;
    std::vector<int> bad;
    srand(7);
    auto R = [](int k) { return rand() % k; };
    auto run = [&](const char *name, auto pre, auto post) {
        int taken = 0;
        std::set<std::string> fams;
        for (int i = 0; i < 20; i++) {
            X = X0, W = W0;
            pre();
            fill(s, w, &po);
            post();
            taken += !chk(s, &po, &bad);
            for (int j : bad) fams.insert(CI.fam[j]);
            if (bad.size() == 1) sole.insert(CI.fam[bad[0]]);
        }
        printf("%s: taken %d of 20;", name, taken);
        for (auto &x : fams) printf(" [%s]", x.c_str());
        puts("");
    };
    auto no = [] {};
    run("honest", no, no);
    run("digest moved", [&] { X.d1[R(live)][R(7)] ^= 8; }, no);
    run("ot moved", [&] { W.t[R(live)].ot[R(8)] ^= 1; }, no);
    run("nonce moved", [&] { W.t[R(live)].nonce ^= 1 << R(29); }, no);
    run("root off the table, digest follows", [&] { W.t[R(live)].rt[R(8)] ^= 1; }, follow);
    run("other l on the same root, digest follows", [&] { W.t[R(live)].l ^= 1 << R(12); }, follow);
    run("window moved by 16", [&] { X.lo += 16; }, no);
    run("table word moved", [&] { X.tab[(W.t[R(live)].l - X.lo) >> 4][R(8)] ^= 1; }, no);
    if (ENC) {
        run("ciphertext moved", [&] { X.ce[R(live)][R(13)] ^= 1; }, no);
        run("tag moved", [&] { X.tg[R(8)] ^= 1; }, no);
        run("other key", [&] { W.ke[R(4)] ^= 1; }, no);
    }
    puts("one lie, which all later values and the statement follow:");
    auto lone = [&] { // a line that has its table word to itself
        for (int k = 0;; k++) {
            int i = R(live), c = 0;
            for (auto &t : W.t) c += t.l >> 4 == W.t[i].l >> 4;
            if (c < 2 || k > 9999) return i;
        }
    };
    auto tell = [&](int k) { LIE = k, LIE_AT = k == 30 ? R(64) : lone(); };
    for (int k = 1; k <= (ENC ? 33 : 24); k++) {
        if (k == 12 && !ENC) continue; // ot is free
        char name[16];
        sprintf(name, " lie %d", k);
        run(name, [&] { tell(k); }, [&] { LIE = 0, follow(); });
    }
    run(" a row inside a call", no, [&] { RW_flip(R(BLOCKS), R(64)); });
    run(" no lie", no, follow);
    int lies = 0, refused = 0, alone = 0, passed = 0; // the same lies, proved and given to Check
    auto attempt = [&](int family) {
        DELF = family;
        params(ty);
        memcpy(s->id, ty, 32);
        prove(s, w, seed, stub, body);
        int q = check(s, stub, body);
        DELF = -1;
        return q;
    };
    UNCHECKED = 1;
    for (int k = 1; k <= (ENC ? 33 : 24); k++) {
        X = X0, W = W0;
        tell(k);
        fill(s, w, &po);
        follow();
        if (chk(s, &po, &bad)) {
            g32("nx", (u8 *)&X, sizeof X, s->nx);
            lies++, refused += !!attempt(-1);
            if (bad.size() == 1) alone++, passed += !attempt(bad[0]);
        }
        LIE = 0;
    }
    printf("proofs of lies refused by Check: %d of %d; accepted without the one family that refuses: %d of %d\n",
           refused, lies, passed, alone);
    printf("never the only family to refuse:");
    for (auto x : CI.fam)
        if (!sole.count(x)) printf(" [%s]", x);
    puts("");
}
