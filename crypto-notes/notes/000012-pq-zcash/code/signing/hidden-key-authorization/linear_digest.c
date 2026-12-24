// Forgery against a variant of our scheme in which the corrections enter the transcript only through a random F2-linear
// map of b bytes (AES-128, 16-byte nodes). usage: linear_digest b; b = 0 tests one mask used for two cores.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define NDW 4
#define HASHC 0
#define CHECKFS (!NOFS)
#define TAP2(P) cp(GPW, P, 240)
static int NOFS;
static unsigned GPW[64];
#include "signer.h"
#define GP ((E *)GPW)
typedef unsigned long long u64;
static void rnd(void *p, int n) {
    for (int i = 0; i < n; i++) ((u8 *)p)[i] = rand() >> 7;
}
static int z(E a) { return !(a.w[0] | a.w[1] | a.w[2] | a.w[3]); }
static void gen(u8 *key, u8 *ka) {
    u8 U[LB], s[216], y[16];
    do {
        rnd(key, 16);
        rnd(ka, 16);
        cp(U, key, 16);
    } while (lin(U, 1, s, s + 200, ka, y));
    for (int i = 0; i < 16; i++) ka[16 + SR(i)] = Li(y[i]);
}
static u64 st = 88172645463325252ULL;
static u64 xs() {
    st += 0x9E3779B97F4A7C15ULL;
    u64 x = st;
    x = (x ^ x >> 30) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ x >> 27) * 0x94D049BB133111EBULL;
    return x ^ x >> 31;
}
#define NV 13184
#define WD 207
static u64 A[14000][WD];
static int pos[NV / 8], piv[14000];
static Sig g;
int main(int c, char **v) {
    int b = c == 2 ? atoi(v[1]) : -1;
    if (b < 0 || b > (14000 - 2048) / 8) return fputs("usage: linear_digest b, from 0 to 1494\n", stderr), 2;
    srand(b);
    u32 sd[8], m[8];
    u8 key[16], ka[32], k2[16], kb[32];
    E ga, Z, cf[32], P0[16];
    gen(key, ka);
    gen(k2, kb);
    rnd(sd, 32);
    rnd(&ga, 16);
    if (!b) {
        int l = 0, f = 0;
        for (int n = 0; n < 100; n++) {
            E r[2], q[2];
            gen(key, ka);
            rnd(&ga, 16);
            E o = {{0}};
            for (int i = 0; i < 2; i++) {
                rnd(m, 32);
                sign(sd, key, ka, ga, m, &g, 0, 0);
                verify(m, &g, &Z, cf);
                r[i] = resid(&g, Z, cf, ka, o);
                q[i] = resid(&g, Z, cf, kb, o);
            }
            l += z(ea(r[0], r[1]));
            f += z(ea(q[0], q[1]));
        }
        printf("one mask, two cores, of 100: linked to the true key %d, to another key %d\n", l, f);
        return 0;
    }
    rnd(m, 32);
    sign(sd, k2, kb, ga, m, &g, 0, 0);
    verify(m, &g, &Z, cf);
    E r0 = resid(&g, Z, cf, ka, ga);
    cp(P0, GP, 240);
    printf("residue zero at the start %d\n", z(r0));
    int n = 0;
    for (int j = 0; j < TAU; j++) {
        for (int r = 0; r < 9; r += 2)
            for (int i = 0; i < 16; i++) pos[n++] = j * LB + 56 + 16 * r + i;
        if (j)
            for (int i = 0; i < 32; i++) pos[n++] = j * LB + 200 + i;
    }
    int R = 8 * b + 2048;
    for (int i = 0; i < 8 * b; i++)
        for (int w = 0; w < WD - 1; w++) A[i][w] = xs();
    NOFS = 1;
    u8 *cc = (u8 *)g.c;
    for (int x = 0; x < NV; x++) {
        cc[pos[x / 8]] ^= 1 << x % 8;
        verify(m, &g, &Z, cf);
        GP[15] = resid(&g, Z, cf, ka, ga);
        P0[15] = r0;
        cc[pos[x / 8]] ^= 1 << x % 8;
        for (int i = 0; i < 2048; i++)
            if ((((u8 *)GP)[i / 8] ^ ((u8 *)P0)[i / 8]) >> i % 8 & 1) A[8 * b + i][x / 64] |= 1ULL << x % 64;
    }
    for (int i = 0; i < 128; i++) A[R - 128 + i][WD - 1] = r0.b[i / 8] >> i % 8 & 1;
    int rk = 0;
    for (int x = 0; x < NV && rk < R; x++) {
        int p = rk;
        while (p < R && !(A[p][x / 64] >> x % 64 & 1)) p++;
        if (p == R) continue;
        for (int w = 0; w < WD; w++) {
            u64 t = A[p][w];
            A[p][w] = A[rk][w];
            A[rk][w] = t;
        }
        for (p = 0; p < R; p++)
            if (p != rk && A[p][x / 64] >> x % 64 & 1)
                for (int w = x / 64; w < WD; w++) A[p][w] ^= A[rk][w];
        piv[rk++] = x;
    }
    int bad = 0;
    for (int i = rk; i < R; i++) bad |= A[i][WD - 1];
    static u64 X[WD];
    for (int i = 0; i < rk; i++)
        if (A[i][WD - 1]) {
            cc[pos[piv[i] / 8]] ^= 1 << piv[i] % 8;
            X[piv[i] / 64] |= 1ULL << piv[i] % 64;
        }
    st = 88172645463325252ULL;
    int dg = 0;
    for (int i = 0; i < 8 * b; i++) {
        u64 s = 0;
        for (int w = 0; w < WD - 1; w++) s ^= xs() & X[w];
        dg |= __builtin_parityll(s);
    }
    NOFS = 0;
    int ok = verify(m, &g, &Z, cf);
    printf("b %d rows %d rank %d inconsistent %d digest changed %d check %d residue zero %d\n", b, R, rk, bad, dg, ok,
           z(resid(&g, Z, cf, ka, ga)));
}
