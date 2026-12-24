// main.cpp STM WIT [REPS] : names the row families that the witness breaks, then proves, checks and prints the wire
// length. The median time of REPS proofs goes to stderr
#include "proof.h"
static void rdf(const char *f, void *p, size_t n) {
    FILE *a = fopen(f, "rb");
    if (!a || fread(p, 1, n, a) != n) exit(puts("read"));
    fclose(a);
}
int main(int ac, char **av) {
    if (ac < 3) return fputs("usage: STM WIT [REPS]\n", stderr), 2;
    Stm *s = (Stm *)big(sizeof(Stm));
    Wit *w = (Wit *)big(sizeof(Wit));
    u8 *B = (u8 *)big(BSZ + 64), *z = (u8 *)big(BSZ + 64), stub[448] = {}, ck[32] = {7};
    rdf(av[1], s, sizeof *s);
    rdf(av[2], w, sizeof *w);
    gp_init((u8 *)s->pid);
    keys(s, w, ck);
    static Ports po;
    std::vector<int> bad;
    fill(s, w, &po);
    printf("rows broken %d:", chk(s, &po, &bad));
    for (int j : bad) printf(" [%s]", CI.fam[j]);
    double t = now();
    int p = prove(s, w, ck, stub, B);
    t = now() - t;
    int q = check(s, stub, B);
    printf("; proved %d, accepted %d, wire %zu B\n", !p, !q, gp_wire(B, z, gp_wflag(s)));
    std::vector<double> ts = {t};
    for (int r = 1; ac > 3 && r < atoi(av[3]); r++) { // further proofs on other keys, for timing
        ck[1] = r;
        keys(s, w, ck);
        t = now();
        prove(s, w, ck, stub, B);
        ts.push_back(now() - t);
    }
    std::sort(ts.begin(), ts.end());
    fprintf(stderr, "prove %.0f ms\n", ts[ts.size() / 2]);
}
