// Adaptive cheats at two lanes without grinding (AES-128, 16-byte nodes): how many of the 65,536 challenges each fits.
// usage: adaptive STRATEGY(1..11) SEED; strategy 8 is the control with one valid lane.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define TAU 2
#define NDW 4
#define M1 0
#define M2 0
#define C2BITS 31
#define CHECKFS (!NOFS)
#define TAP1(o) cp(CH1, o, 32), cp(CO1, co, sizeof co)
#define TAP2(P) cp(GP, P, 32)
#define TAP3() cp(CS, &C, sizeof C)
static int NOFS;
static unsigned CH1[8], CO1[64], GP[8], CS[17];
#include "signer.h"
static void rnd(void *p, int n) {
    for (int i = 0; i < n; i++) ((u8 *)p)[i] = rand() >> 7;
}
static int z(E a) { return !(a.w[0] | a.w[1] | a.w[2] | a.w[3]); }
static void gen(u8 *key, u8 *ka, u8 *U) {
    u8 s[216], y[16];
    do {
        rnd(key, 16);
        rnd(ka, 16);
        cp(U, key, 16);
    } while (lin(U, 1, s, s + 200, ka, y));
    for (int i = 0; i < 16; i++) ka[16 + SR(i)] = Li(y[i]);
}
static E inv(E a) {
    E r = {{1, 0, 0, 0}};
    for (int i = 0; i < 127; i++) {
        a = em(a, a);
        r = em(r, a);
    }
    return r;
}
static Sig g;
static u32 rt[TAU][4], m[8];
static int junk = -1;
static void op(int d) {
    zr(g.dl, 16);
    g.dl[0] = d;
    g.dl[1] = d >> 8;
    u32 o[16], b[16];
    for (int j = 0; j < TAU; j++) {
        cp(o, rt[j], 16);
        int id = 1;
        for (int l = 0; l < 8; l++) {
            int x = g.dl[j] >> (7 - l) & 1;
            node(IVV, o, j, id, b);
            cp(g.path[j][l], b + 4 * (1 - x), 16);
            cp(o, b + 4 * x, 16);
            id = 2 * id + x;
        }
        zr(b, 64);
        cp(b, o, 16);
        cmp(IVV, b, j << 16 | (id & 255) << 4, 2, o);
        cp(g.com[j], o, 32);
        if (j == 1 && g.dl[1] == junk) g.com[1][0] ^= 1;
    }
}
static E DD(int d) {
    E D = {{(u32)d, 0, 0, 0}};
    return D;
}
static u8 ka[32];
static E ga;
static E ev(int d) {
    E Z, cf[32];
    op(d);
    verify(m, &g, &Z, cf);
    return resid(&g, Z, cf, ka, ga);
}
static E Zs[65536];
static u8 in[65536];
int main(int c, char **v) {
    int S = c == 3 ? atoi(v[1]) : 0;
    if (S < 1 || S > 11) return fputs("usage: adaptive STRATEGY(1..11) SEED\n", stderr), 2;
    srand(S * 77 + atoi(v[2]));
    u8 key[16], k2[16], kb[32], U[2][LB], Uv[LB], Uo[LB];
    gen(key, ka, Uv);
    gen(k2, kb, Uo);
    rnd(&ga, 16);
    rnd(m, 32);
    rnd(g.iv0, 32);
    rnd(rt, sizeof rt);
    mkiv(g.iv0, m);
    cp(U[0], S == 6 ? Uo : Uv, LB);
    if (S != 6 && S != 8) {
        u8 s[216], y[16];
        key[0] ^= 1;
        cp(U[0], key, 16);
        lin(U[0], 1, s, s + 200, ka, y);
    } // wrong key: only round 10 fails
    if (S == 10) zr(U[0], LB);
    for (int j = 0; j < 2; j++) {
        zr(W, sizeof W);
        walk(IVV, rt[j], j, 1, 0, 0);
        if (!j) {
            cp(U[0] + 200, W[8] + 50, 32);
            cp(U[1], U[0], LB);
            if (S == 2 || S == 7) U[1][220] ^= 3;
            if (S == 3 || S == 5 || S == 8 || S == 9) rnd(U[1] + 16, 216);
            if (S == 11) U[1][203] ^= 1;
        }
        xw(W[8], (u32 *)U[j], LB / 4);
        cp(g.c[j], W[8], LB);
    }
    int a = rand() & 65535, b = rand() & 65535;
    if (S == 7) a &= 255;
    if (S == 4) junk = a >> 8;
    if (S != 1 && S != 6 && S != 9 && S != 10) b = (b & 255) | (a & 0xff00);
    if (a == b) b ^= 1;
    NOFS = 1;
    ev(a);
    cp(co, CO1, sizeof co);
    g.R = Gh(U[0]);
    if (S == 5) rnd(&g.R, 16);
    E za = ev(a);
    E P0[2];
    cp(P0, GP, 32);
    u32 c1[8];
    cp(c1, CH1, 32);
    E zb = ev(b);
    g.a1 = em(ea(za, zb), inv(DD(a ^ b)));
    g.a0m = ea(za, em(g.a1, DD(a)));
    int grp = 0, pass = 0, noP = 0, L[3];
    for (int d = 0; d < 65536; d++) {
        Zs[d] = ev(d);
        int h = !memcmp(c1, CH1, 32);
        in[d] = h && !memcmp(P0, GP, 32);
        if (in[d] && grp < 3) L[grp] = d;
        grp += in[d];
        pass += in[d] && z(Zs[d]);
        noP += h && z(Zs[d]);
    }
    int quad = -1, e0 = -1;
    if (grp > 2) {
        E s1 = em(ea(Zs[L[0]], Zs[L[1]]), inv(DD(L[0] ^ L[1]))), s2 = em(ea(Zs[L[0]], Zs[L[2]]), inv(DD(L[0] ^ L[2]))),
          e = em(ea(s1, s2), inv(DD(L[1] ^ L[2])));
        e0 = z(e);
        quad = 0;
        for (int d = 0; d < 65536; d++)
            if (in[d]) quad += z(ea(ea(Zs[d], Zs[L[0]]), em(DD(d ^ L[0]), ea(s1, em(e, DD(d ^ L[1]))))));
    }
    ev(a);
    ch s;
    cp(&s, CS, sizeof s);
    NOFS = 0;
    int win = 0, T = 1 << 22;
    for (int n = 0; n < T; n++) {
        u32 o[16];
        grind(&s, 0, 9, o, 1, n);
        int d = o[0] & 65535;
        if (in[d] && z(Zs[d])) {
            if (win < 200) {
                E Z, cf[32];
                op(d);
                g.c2 = n;
                if (!(verify(m, &g, &Z, cf) && z(resid(&g, Z, cf, ka, ga)))) printf("MISMATCH\n");
            }
            win++;
        }
    }
    printf(
        "strategy %d: same lane values %d, on one quadratic %d, zero top coefficient %d, pass %d (lane values ignored %d), wins %d of 2^22 (two challenges give a mean of 128)\n",
        S, grp, quad, e0, pass, noP, win);
}
