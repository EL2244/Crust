// dummies: true replies decode for every u <= U, and the client's time does not read u (least of 40 runs, ms, on
// stderr).
// The flood is sized by Lemma 2 for coded tables of up to 5e10 entries, K = 384 and k = 4.
#include "files.h"
static int c1(void *a, int i, const u8 *x) {
    u8 h[32];
    hk(h, 0, 0, x, *(int *)a);
    return 1 | *h;
}
int main() {
    u32 seed[8] = {1}, sd[8] = {9}, sel[128];
    Par *p = par(seed);
    static Sec S;
    u8 *ku = al(b_key(4)), *up = al(1 << 16), *re = al(1 << 18), *mk = al(1 << 18), *X = al(1 << 18);
    for (int j = 0; j < 2; j++) {
        int R = 4000, L = j ? 4096 : 128, G = j ? 4 : 128, U = j ? 4 : 120;
        Tab *t = tab(p, seed, 0, R, L, j ? N : 16, G, 4, j, 1);
        u8 *D = al(R * L);
        rb(D, R * L);
        for (int i = 0; i < R; i++) tput(t, i, D + i * L);
        build(p, t, 0, t->K, 2);
        masks(t, G, mk);
        for (int h = 0; h < 5; h++) {
            int u = U * h / 4, ok = 1;
            double a = 9, b = 9;
            for (int i = 0; i < u; i++) sel[i] = j ? (i * 2048 + i / 2) % R : i * 33;
            for (int r = 0; r < 40; r++) {
                if (r < 2) sd[1]++;
                keys(p, &S, sd, 4, ku);
                double t0 = now();
                Need d = needp(t, sel, u, U);
                ask(t, &S, &d, up);
                a = fmin(a, now() - t0);
                if (r < 2) {
                    Keys K = kparse(&ku, 1, 4);
                    answer(t, &K, &up, G, &re, 0);
                    kfree(&K);
                }
                t0 = now();
                ok &= decode(t, &S, &d, G, sfl(beta(5e10, 384, 4)), mk, re, X, c1, &L);
                b = fmin(b, now() - t0);
                for (int i = 0; i < u; i++) ok &= !memcmp(X + i * L, D + sel[i] * L, L);
                nfree(&d);
            }
            printf("%s u %d of %d ok %d\n", j ? "BR" : "BR16", u, U, ok);
            fprintf(stderr, "u %d ask %.2f dec %.2f\n", u, a * 1e3, b * 1e3);
        }
        int ok = 0;
        for (int r = 0; r < 10; r++) {
            u32 z[4] = {r, r & 1 ? r : R + r, 7, r & 2 ? 7 : r};
            sd[1]++;
            keys(p, &S, sd, 4, ku);
            Need d = needp(t, z, 4, U);
            ask(t, &S, &d, up);
            Keys K = kparse(&ku, 1, 4);
            answer(t, &K, &up, G, &re, 0);
            kfree(&K);
            int o = decode(t, &S, &d, G, sfl(beta(5e10, 384, 4)), mk, re, X, c1, &L);
            for (int i = 0; i < 4; i++)
                o &= z[i] < R ? !memcmp(X + i * L, D + z[i] * L, L)
                              : !X[i * L] && !memcmp(X + i * L, X + i * L + 1, L - 1);
            ok += o;
            nfree(&d);
        }
        printf("repeats and rows past R: %d of 10\n", ok);
    }
}
