// Tests on our own signer: the digests of the parameter set and the build in the signing randomness; simulated faults
// in one run, and the two-run gate; a seed placed in iv0. For fault attacks on signers of this kind see Jendral and
// Dubrova, ePrint 2025/378.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned M1 = 127, M2 = 511, *EXF = 0;
static int FX = -1, FH = 0, FR = -1, ON = 0;
extern int RUN;
#define M1 M1
#define M2 M2
#define IV0(p) (EXF ? EXF : (p))
#define SKX(j, x) (ON && RUN == FR && j == 0 && x == FX)
#define SKH(j, lv) (ON && RUN == FR && FH && j == 0 && lv == 0)
#include "signer.h"
#define PID(k) (XR ? 0 : (k))
static void rnd(void *p, int n) {
    for (int i = 0; i < n; i++) ((u8 *)p)[i] = rand() >> 7;
}
static int z(E a) { return !(a.w[0] | a.w[1] | a.w[2] | a.w[3]); }
static void gen(u8 *key, u8 *ka) {
    u8 U[LB], s[NC + NL], y[32];
    do {
        rnd(key, KB);
        rnd(ka, 16);
        cp(U, key, KB);
    } while (lin(U, 1, s, s + NC, PID(ka), y));
    kap(ka, ka, y);
}
static Sig g, h;
static int acc(u32 *m, Sig *s, u8 *ka, E ga) {
    E Z, cf[32];
    return verify(m, s, &Z, cf) && z(resid(s, Z, cf, ka, ga));
}
static int same(void) { return !memcmp(g.iv0, h.iv0, 32) || !memcmp(g.c, h.c, 16); }
int main() {
    int N = 200, a2 = 0, sh = 0, fw = 0, x = 0, rel[2][2] = {0}, one = 0, ex = 0;
    for (int n = 0; n < N; n++) {
        u32 sd[8], m[8];
        u8 key[32], ka[32];
        E ga;
        rnd(sd, 32);
        rnd(m, 32);
        rnd(&ga, 16);
        gen(key, ka);
        zr(RHO, 48);
        for (int v = 0; v < 2; v++) {
            M1 = 127;
            M2 = 511;
            sign(sd, key, PID(ka), ga, m, &g, 0, 0);
            int a = acc(m, &g, ka, ga);
            if (v)
                M1 = 255;
            else
                M2 = 1023;
            sign(sd, key, PID(ka), ga, m, &h, 0, 0);
            a2 += a & acc(m, &h, ka, ga);
            sh += same();
            M1 = 127;
            M2 = 511;
            x += acc(m, &h, ka, ga);
        }
        sign(sd, key, PID(ka), ga, m, &g, 0, 0);
        FW[0] = 1;
        sign(sd, key, PID(ka), ga, m, &h, 0, 0);
        FW[0] = 0;
        fw += same();
        rnd(RHO, 32);
        FH = 1;
        ON = 1;
        RUN = FR = 0;
        sign(sd, key, PID(ka), ga, m, &g, 0, 0);
        ON = 0;
        if (!(g.dl[0] >> 7)) {
            mkiv(g.iv0, m);
            zr(W, sizeof W);
            walk(IVV, g.path[0][0], 0, 3, 1, 0);
            xw(W[8], g.c[0], LB / 4);
            one += !memcmp(W[8], key, KB);
        }
        for (FR = 0; FR < 2; FR++) {
            ON = 1;
            FH = 1;
            FX = -1;
            rel[0][FR] += sign_twice(sd, key, PID(ka), ga, m, &g);
            FH = 0;
            FX = rand() % 256;
            rel[1][FR] += sign_twice(sd, key, PID(ka), ga, m, &g);
            FX = -1;
            ON = 0;
        }
        EXF = sd;
        sign(sd, key, PID(ka), ga, m, &g, 0, 0);
        EXF = 0;
        ex += acc(m, &g, ka, ga) && !memcmp(g.iv0, sd, 32);
    }
    printf(
        "of %d pairs of sets: accepted in own set %d, in the other set %d, same coins %d; of %d pairs of builds: same coins %d\n",
        2 * N, a2, x, sh, N, fw);
    printf(
        "of %d: skipped call, one run, key %d; two runs, released (fault in run 1, 2): skipped call %d %d, skipped xor %d %d\n",
        N, one, rel[0][0], rel[0][1], rel[1][0], rel[1][1]);
    printf("of %d: seed in iv0 accepted %d\n", N, ex);
    int K = 10000, k1 = 0, k2 = 0;
    {
        u32 sd[8], m[8];
        u8 key[32], ka[32];
        E ga;
        rnd(sd, 32);
        gen(key, ka);
        FH = 0;
        FX = 77;
        RUN = FR = 0;
        for (int n = 0; n < K; n++) {
            rnd(m, 32);
            rnd(&ga, 16);
            rnd(RHO, 32);
            ON = 1;
            sign(sd, key, PID(ka), ga, m, &g, 0, 0);
            ON = 0;
            int a = acc(m, &g, ka, ga);
            if (!memcmp(Q0[8], key, KB)) {
                k1++;
                k2 += a;
            }
        }
    }
    printf("of %d: skipped xor, one run, key %d, of these pass check and residue %d\n", K, k1, k2);
}
