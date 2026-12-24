// pack a core to its wire bytes, unpack, verify; test that every unsent byte of the struct is forced to zero
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stddef.h>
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
static u8 sent[sizeof(Sig)], w[sizeof(Sig)];
int main() {
    memset(sent, 1, sizeof sent);
    int c = offsetof(Sig, c);
    for (int i = NC; i < LB; i++) sent[c + i] = 0;
    for (int j = 0; j < TAU; j++)
        for (int i = NC - PAD; i < NC; i++) sent[c + j * LB + i] = 0;
    sent[offsetof(Sig, dl) + 15] = 0;
    for (int i = 2; i < 4; i++) sent[offsetof(Sig, c1) + i] = sent[offsetof(Sig, c2) + i] = 0;
    int ok = 0, len = 0, bad = 0, un = 0;
    for (int n = 0; n < 50; n++) {
        u32 sd[8], m[8];
        u8 key[32], ka[32];
        E ga;
        rnd(sd, 32);
        rnd(m, 32);
        rnd(&ga, 16);
        gen(key, ka);
        rnd(RHO, 32);
        sign_twice(sd, key, PID(ka), ga, m, &g);
        len = 0;
        for (int i = 0; i < sizeof g; i++)
            if (sent[i]) w[len++] = ((u8 *)&g)[i];
        memset(&h, 0, sizeof h);
        int p = 0;
        for (int i = 0; i < sizeof g; i++)
            if (sent[i]) ((u8 *)&h)[i] = w[p++];
        ok += acc(m, &h, ka, ga);
        if (!n)
            for (int i = 0; i < sizeof g; i++)
                if (!sent[i]) {
                    h = g;
                    ((u8 *)&h)[i] ^= 1;
                    un++;
                    bad += acc(m, &h, ka, ga);
                }
    }
    printf("struct %d wire %d, unpacked accepted %d of 50; unsent bytes %d, accepted when set %d\n", (int)sizeof g, len,
           ok, un, bad);
}
