// edge lies through the real decode, needs asked or none (side by coin): edge rounds code(0 BR, 1 BR16).  Prints the
// accept rate of each lie with no row asked and with rows asked
#include "box.h"
enum { C = 64, NL = 8 };
static u8 *D;
static int L;
static int chk(void *a, int i, const u8 *x) { return !memcmp(x, D + ((u32 *)a)[i] * L, L); }
int main(int c, char **v) {
    if (c != 3) return fputs("usage: edge rounds code\n", stderr), 2;
    int T = atoi(v[1]), B = atoi(v[2]), R = 2048, G = B ? 32 : 2, U = B ? 24 : 2, k = 1 + !B;
    L = B ? 64 : N;
    u32 seed[8] = {1}, sel[32];
    Par *p = par(seed);
    Tab *t = tab(p, seed, 0, R, L, B ? 16 : N, G, k, 0, 1);
    D = al(R * L);
    rb(D, R * L);
    for (int i = 0; i < R; i++) tput(t, i, D + i * L);
    build(p, t, 0, t->K, 1);
    long n = G * L, A[NL][2] = {0}, Z[2] = {0};
    double sf = sfl(beta(5e10, 256, k)), E = 0x1p32 / 257;
    Sec *s = al(sizeof(Sec) * C);
    Need d[C];
    u8 *ku[C], *up[C], *re[C], *r2 = al(2 * n), *X = al(n), *m = al(b_mask(t, G)), sd_[C][33];
    u32 *raw = al(4 * C * n);
    u64 *b = al(8 * n);
    masks(t, G, m);
    for (int i = 0; i < C; i++) ku[i] = al(b_key(k)), up[i] = al(b_up(t) + 16), re[i] = al(2 * n);
    for (int r = 0; r < T; r++) {
        xof(sd_, sizeof sd_, seed, 98, r, B);
        for (int i = 0; i < C; i++) {
            u32 sd[8];
            memcpy(sd, sd_[i], 32);
            for (int l = 0; l < U; l++) sel[l] = l * (R / U) + rnd() % (R / U);
            keys(p, s + i, sd, k, ku[i]);
            d[i] = needp(t, sel, sd_[i][32] & 1 ? U - (sd_[i][32] >> 1 & 1) : 0, U);
            ask(t, s + i, d + i, up[i]);
            Z[sd_[i][32] & 1]++;
        }
        Keys K = kparse(ku, C, k);
        answer(t, &K, up, G, re, raw);
        kfree(&K);
        for (int i = 0; i < C; i++) {
            const u32 *w = raw + i * n;
            for (int a = 0; a < NL; a++) {
                long o = (long[]){0, 77, n / 2 - 32, n - 64, 300}[a % 5];
                int q = 0;
                for (long j = 0; j < n; j++) {
                    b[j] =
                        w[j] + (a < 5 && j >= o && j < o + 64 ? (i64)(E * (a & 1 ? -.235 : .235)) : 0) + (1u << 22) >>
                            23 &
                        511;
                    if (a > 4) {
                        double e = (i32)(w[j] << 9) / 512., g = (0x1p23 - fabs(e)) / (E / 2), lo = a == 7 ? .90 : .985;
                        if (g > lo && g < lo + .03 && q < (a == 7 ? 30 : 1) && j >= (a == 6) * n / 2)
                            q++, b[j] = b[j] + (e > 0 ? 1 : 511) & 511;
                    }
                }
                put(r2, b, n, BB);
                A[a][sd_[i][32] & 1] += decode(t, s + i, d + i, G, sf, m, r2, X, chk, d[i].s);
            }
            nfree(d + i);
        }
    }
    static const char *nm[NL] = {"64 columns + at 0",
                                 "64 columns - at 77",
                                 "64 columns + mid",
                                 "64 columns - last",
                                 "64 columns + at 300",
                                 "first edge column",
                                 "first edge column of the second half",
                                 "30 edge columns"};
    printf("%s sessions: none %ld asked %ld\n", B ? "BR16" : "BR", Z[0], Z[1]);
    for (int a = 0; a < NL; a++) {
        double x = A[a][0] / (double)Z[0], y = A[a][1] / (double)Z[1], z = (A[a][0] + A[a][1]) / (double)(Z[0] + Z[1]);
        printf("  %-38s none %.4f asked %.4f gap %+.1f sd\n", nm[a], x, y,
               (y - x) / sqrt(z * (1 - z) * (1. / Z[0] + 1. / Z[1])));
    }
}
