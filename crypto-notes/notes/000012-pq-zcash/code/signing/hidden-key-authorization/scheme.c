// Test vectors, honest and cheating runs, call counts; times go to stderr. Writes key.bin for the emulator; with a file
// argument, verifies an emulated core.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "signer.h"
#define PID(k) (XR ? 0 : (k))
#define sign(a, b, c, ...) sign(a, b, PID(c), __VA_ARGS__)
static void rnd(void *p, int n) {
    for (int i = 0; i < n; i++) ((u8 *)p)[i] = rand() >> 7;
}
static int z(E a) { return !(a.w[0] | a.w[1] | a.w[2] | a.w[3]); }
static int gen(u8 *key, u8 *ka) {
    u8 U[LB], s[NC + NL], y[32];
    int n = 0;
    do {
        rnd(key, KB);
        rnd(ka, 16);
        cp(U, key, KB);
        n++;
    } while (lin(U, 1, s, s + NC, PID(ka), y));
    kap(ka, ka, y);
    return n;
}
static double now() {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}
static Sig g, h;
static int acc(u32 *m, Sig *s, u8 *ka, E ga) {
    E Z, cf[32];
    return verify(m, s, &Z, cf) && z(resid(s, Z, cf, ka, ga));
}
int main(int c, char **v) {
    u8 U[LB], s[NC + NL], y[32], p[16];
    for (int i = 0; i < KB; i++) {
        U[i] = i;
        p[i & 15] = (i & 15) * 0x11;
    }
    lin(U, 1, s, s + NC, p, y);
    printf("FIPS197 ");
    for (int i = 0; i < KB; i++) printf("%02x", y[i]);
    printf("\nbytes %d\n", SIGB);
    if (c > 1) {
        FILE *f = fopen(v[1], "rb");
        u32 m[8];
        u8 ka[32], key[32];
        E ga;
        fread(&g, sizeof g, 1, f);
        zr(m, 32);
        zr(&ga, 16);
        srand(1);
        gen(key, ka);
        printf("emulated core accepted %d\n", acc(m, &g, ka, ga));
        return 0;
    }
    {
        u8 ka[32], key[32];
        srand(1);
        gen(key, ka);
        FILE *f = fopen("key.bin", "wb");
        fwrite(key, KB, 1, f);
        fwrite(ka, 32 - KB, 1, f);
        fclose(f);
        double a = 0;
        for (int i = 0; i < 20000; i++) a += gen(key, ka);
        printf("good key density %.4f\n", 20000 / a);
    }
    int N = 100, r[12] = {0};
    double ts = 0, tv = 0, cs = 0, cv = 0, es = 0, ev = 0;
    for (int n = 0; n < N; n++) {
        u32 sd[8], m[8], m2[8];
        u8 key[32], ka[32], k2[32], kb[32];
        E ga, g0, Z, cf[32], Z2, c2[32];
        rnd(sd, 32);
        rnd(m, 32);
        rnd(m2, 32);
        rnd(&ga, 16);
        zr(&g0, 16);
        gen(key, ka);
        gen(k2, kb);
        calls = emuls = 0;
        double t = now();
        sign_twice(sd, key, PID(ka), ga, m, &g);
        ts += now() - t;
        cs += calls;
        es += emuls;
        calls = emuls = 0;
        t = now();
        r[0] += acc(m, &g, ka, ga);
        tv += now() - t;
        cv += calls;
        ev += emuls;
        int i = rand() % 32;
        ka[i] ^= 1;
        r[1] += acc(m, &g, ka, ga);
        ka[i] ^= 1;
        E gb = ga;
        gb.b[3] ^= 4;
        r[2] += acc(m, &g, ka, gb);
        r[3] += acc(m2, &g, ka, ga);
        h = g;
        ((u8 *)&h)[rand() % sizeof h] ^= 1 << rand() % 8;
        r[4] += acc(m, &h, ka, ga);
        sign(sd, k2, kb, ga, m, &h, 1, 0);
        r[5] += verify(m, &h, &Z, cf);
        r[6] += z(resid(&h, Z, cf, kb, ga));
        r[7] += acc(m, &h, ka, resid(&h, Z, cf, ka, g0));
        sign(sd, key, ka, gb, m, &h, 0, 0);
        if (!memcmp(g.iv0, h.iv0, 32) || !memcmp(g.c, h.c, 16)) printf("same coins\n");
        RHO[0] ^= 1;
        sign(sd, key, ka, ga, m, &h, 0, 0);
        RHO[0] ^= 1;
        if (!memcmp(g.iv0, h.iv0, 32) || !acc(m, &h, ka, ga)) printf("device randomness fail\n");
        sign(sd, k2, kb, ga, m, &h, 0, 0);
        r[10] += acc(m, &h, ka, ga);
        sign(sd, key, ka, ga, m, &h, 0, g.c2 + 1);
        static u32 A[9][LB / 4];
        verify(m, &g, &Z, cf);
        cp(A, Q0, sizeof A);
        int ok = verify(m, &h, &Z, cf);
        int d = g.dl[0] ^ h.dl[0];
        if (ok && d) {
            i = __builtin_ctz(d);
            xw(A[i], Q0[i], KB / 4);
            r[8] += !memcmp(A[i], key, KB);
        }
        for (int w = 0; w < 2; w++) {
            E x = g0, yy = g0;
            if (w) {
                rnd(&x, 16);
                rnd(&yy, 16);
            }
            sign(sd, key, ka, x, m, &g, 0, 0);
            verify(m, &g, &Z, cf);
            sign(sd, key, ka, yy, m2, &h, 0, 0);
            verify(m2, &h, &Z2, c2);
            u8 a[32][33];
            for (int e = 0; e < 16; e++) {
                for (i = 0; i < 32; i++) {
                    a[e][i] = cf[i].b[e];
                    a[16 + e][i] = c2[i].b[e];
                }
                a[e][32] = Z.b[e] ^ g.a0m.b[e];
                a[16 + e][32] = Z2.b[e] ^ h.a0m.b[e];
            }
            ok = 1;
            for (i = 0; i < 32 && ok; i++) {
                int q = i;
                while (q < 32 && !a[q][i]) q++;
                if (q == 32) {
                    ok = 0;
                    break;
                }
                u8 tt[33];
                memcpy(tt, a[q], 33);
                memcpy(a[q], a[i], 33);
                u8 iv = ginv(tt[i]);
                for (int k = 0; k < 33; k++) a[i][k] = gm(tt[k], iv);
                for (q = 0; q < 32; q++)
                    if (q != i) {
                        u8 f = a[q][i];
                        for (int k = 0; k < 33; k++) a[q][k] ^= gm(f, a[i][k]);
                    }
            }
            for (i = 0; i < 32; i++) ok &= a[i][32] == ka[i];
            r[w ? 11 : 9] += ok;
        }
    }
    printf(
        "of %d: honest %d, wrong key %d, wrong mask %d, other message %d, bit flip %d, other signer %d | dummy check %d, dummy residue %d | late mask forges %d, two challenges give key %d, zero mask gives kappa %d (with mask %d)\n",
        N, r[0], r[1], r[2], r[3], r[4], r[10], r[5], r[6], r[7], r[8], r[9], r[11]);
    printf("sign (two runs) %.0f calls %.0f products; verify %.0f calls %.0f products\n", cs / N, es / N, cv / N,
           ev / N);
    fprintf(stderr, "sign %.2f ms, verify %.2f ms\n", ts / N * 1e3, tv / N * 1e3);
}
