// build: gcc -O2 shear_loss.c -o shear_loss; arguments: lam, lg H, N, independence, trials
// Monte Carlo of the loss under a shuffle (two shears), with one shear alone as control: loss = N - #{(yL,yR)};
// GF(2^16) polynomial hashes
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned short F;
static F EXP[131072], TB[65536];
static int LOG[65536];
static inline F mul(F a, F b) { return (a && b) ? EXP[LOG[a] + LOG[b]] : 0; }
static unsigned long long s = 88172645463325252ULL;
static unsigned rnd() {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return s >> 32;
}
static int h(F *P, int k, int w, int v) {
    F z = 0;
    for (int i = k - 1; i >= 0; i--) z = mul(z, w) ^ P[i];
    return TB[z] & ((1 << v) - 1);
}
static int cmp(const void *a, const void *b) { return *(int *)a - *(int *)b; }
int main(int c, char **a) {
    int lam = atoi(a[1]), hb = atoi(a[2]), N = atoi(a[3]), kap = atoi(a[4]);
    long T = atol(a[5]);
    unsigned x = 1;
    for (int i = 0; i < 65535; i++) {
        EXP[i] = EXP[i + 65535] = x;
        LOG[x] = i;
        x <<= 1;
        if (x & 65536) x ^= 0x1100B;
    }
    static char tr[65536];
    for (int z = 0; z < 65536; z++) {
        F r = 0, y = z;
        for (int i = 0; i < 16; i++) {
            r ^= y;
            y = mul(y, y);
        }
        tr[z] = r;
    }
    for (int z = 0; z < 65536; z++) {
        F r = 0;
        for (int i = 0; i < 16; i++) r |= tr[mul(1 << i, z)] << i;
        TB[z] = r;
    }
    const char *nm[] = {"2 slices,1 row", "2 slices,1 col", "2 slices,grid", "L slices,1 row",
                        "L slices,grid",  "1 slice",        "random"};
    int L = 1 << lam;
    printf("lam %d H 2^%d N %d kap %d trials %ld; Pr[loss>=1,2,3,5,N/2]; proof bound loss>4: %.3g\n", lam, hb, N, kap,
           T, (double)N * N / (1 << hb));
    for (int set = 0; set < 7; set++)
        for (int mp = 0; mp < 3; mp++) {
            int J[256], XL[256], XR[256], y[256];
            long hist[257] = {0};
            int S = set < 3 ? 2 : set < 5 ? L : 1, n = N / S, g = 1;
            while (g * g * 2 <= n) g *= 2;
            for (int i = 0; i < N; i++) {
                int u = i / S;
                J[i] = i % S;
                XL[i] = (set == 0 || set == 3) ? 0 : set == 1 ? u : u % g;
                XR[i] = (set == 0 || set == 3) ? u : set == 1 ? 0 : u / g;
                if (set == 6) {
                    J[i] = rnd() % L;
                    XL[i] = rnd() % (1 << hb);
                    XR[i] = (i * 7) % (1 << hb);
                }
            }
            for (long t = 0; t < T; t++) {
                F P[16], Q[16];
                for (int i = 0; i < kap; i++) {
                    P[i] = rnd();
                    Q[i] = rnd();
                }
                for (int i = 0; i < N; i++) {
                    int r = XR[i] ^ (mp == 2 ? 0 : h(P, kap, J[i] | XL[i] << lam, hb));
                    int l = XL[i] ^ (mp == 1 ? 0 : h(Q, kap, J[i] | r << lam, hb));
                    y[i] = l << hb | r;
                }
                qsort(y, N, sizeof(int), cmp);
                int d = 0;
                for (int i = 1; i < N; i++) d += y[i] == y[i - 1];
                hist[d]++;
            }
            int th[5] = {1, 2, 3, 5, N / 2};
            printf("%-15s %-7s", nm[set], mp == 0 ? "h1,h2" : mp == 1 ? "h1 only" : "h2 only");
            int mx = 0;
            for (int k = 0; k < 5; k++) {
                long u = 0;
                for (int d = th[k]; d < N; d++) u += hist[d];
                printf(" %.2e", (double)u / T);
            }
            for (int d = 0; d < N; d++)
                if (hist[d]) mx = d;
            printf(" max %d\n", mx);
        }
}
