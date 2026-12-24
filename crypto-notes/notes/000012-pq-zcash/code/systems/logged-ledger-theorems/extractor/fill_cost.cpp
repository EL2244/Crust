// fill_cost.cpp: Fill's draws against their bound (columns times sites of the last round) on the honest program,
// positions only, where the bound is an equality. usage: fill_cost seed N
#include "validator.h"
int main(int argc, char **v) {
    if (argc != 3) return fputs("usage: fill_cost seed N\n", stderr), 2;
    S_ = atoll(v[1]) * 0x100000001b3ULL;
    int N = atoi(v[2]);
    R = 64;
    pcut = .25;
    qo = 1;
    pv = .4;
    ps = 1;
    pz = .2;
    HI = inv(HA);
    AA = .1;
    double d = 0, b = 0, s2 = 0;
    for (int t = 0; t < N; t++) {
        Ctx X;
        Run &H = X.r;
        memset((void *)&H, 0, sizeof H);
        SNAP = 2;
        SN = &X.sn;
        H.go();
        SNAP = 0;
        double c = 0;
        for (int i = 0; i < H.ni; i++)
            if (!H.it[i].k) {
                auto &I = H.it[i];
                int s = H.site(I, 2), *a = H.L[H.G[I.id].f].pos, S = 0, n = 0;
                while (n < 3 && !(S >> a[0] & 1 && S >> a[1] & 1)) {
                    TMP = X.snap(s);
                    TMP.go();
                    c++;
                    int y = TMP.occ(s, 0, H.sub_(I), 2);
                    if (y < 0) continue;
                    int *p = TMP.L[TMP.G[TMP.it[y].id].f].pos;
                    for (int e = 0; e < 2; e++)
                        if (!(S >> p[e] & 1)) {
                            S |= 1 << p[e];
                            n++;
                            break;
                        }
                }
            }
        d += c;
        b += 3 * H.nf[0][2];
        s2 += (c - 3 * H.nf[0][2]) * (c - 3 * H.nf[0][2]);
    }
    printf("trials %d ratio %.4f +- %.4f\n", N, d / b, sqrt(s2) / b);
}
