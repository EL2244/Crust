// gcc -O3 -march=native -DD=3 -DK=2 validator.c; args: log h, log v0, log v1, values per block, blocks
// validator inner loops: 2K probes per value, right side, insert; K epochs interleaved, sketch entries of degree D
// (random contents); each time printed is the fastest of three passes
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
#include <sys/mman.h>
typedef uint64_t u;
typedef unsigned __int128 U;
const u P = (1ULL << 61) - 1;
static inline u red(u x) {
    u y = (x & P) + (x >> 61);
    return y >= P ? y - P : y;
}
static inline u r128(U x) { return red(((u)x & P) + ((u)(x >> 61) & P) + (u)(x >> 122)); }
u st = 1;
static inline u g() {
    st += 0x9E3779B97F4A7C15ULL;
    u z = st;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
u *al(size_t n) {
    u *p = mmap(0, n * 8, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == (void *)-1) exit(2);
    madvise(p, n * 8, MADV_HUGEPAGE);
    for (size_t i = 0; i < n; i++) p[i] = g() >> 3;
    return p;
}
double now() {
    struct timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}
static inline void pf(u *p) {
    for (int j = 0; j < K * D + 7; j += 8) __builtin_prefetch(p + j);
}
int main(int c, char **a) {
    int bad = c != 6 || atol(a[4]) < 1 || atoi(a[5]) < 1;
    for (int i = 1; i < 4 && !bad; i++) bad = atoi(a[i]) < 0 || atoi(a[i]) > 32;
    if (bad) return puts("usage: validator LOG_H LOG_V0 LOG_V1 VALUES BLOCKS  (logs up to 32)"), 2;
    size_t h = 1ULL << atoi(a[1]), v0 = 1ULL << atoi(a[2]), v1 = 1ULL << atoi(a[3]), n = atol(a[4]);
    int rep = atoi(a[5]);
    u *W = al((h + 256) * D + 64), *S0 = al(v0 * K * D + 64), *S1 = al(v1 * K * D + 64), *C = al(h + 256);
    uint32_t(*b)[5] = malloc(20 * (n + 16));
    double b1 = 1e9, b2 = 1e9, b3 = 1e9;
    u k = 0;
    for (int r = 0; r < 3; r++) {
        double t1 = 0, t2 = 0, t3 = 0;
        for (int q = 0; q < rep; q++) {
            for (size_t i = 0; i < n + 16; i++) {
                b[i][0] = g() & (h - 1);
                b[i][1] = g() & (v0 - 1);
                b[i][2] = g() & (h - 1);
                b[i][3] = g() & (v1 - 1);
                b[i][4] = g() & 0xffffff;
            }
            double t = now();
            u acc[2 * D - 1] = {0};
            for (size_t i = 0; i < n; i++) {
                uint32_t *f = b[i + 16], *e = b[i];
                pf(S0 + (size_t)f[1] * K * D);
                pf(S1 + (size_t)f[3] * K * D);
                pf(W + (size_t)f[0] * D);
                pf(W + (size_t)f[2] * D);
                U o[2 * D - 1] = {0};
                u *s = S0 + (size_t)e[1] * K * D, *w = W + (size_t)e[0] * D, *s1 = S1 + (size_t)e[3] * K * D,
                  *w1 = W + (size_t)e[2] * D;
                for (int z = 0; z < K; z++)
                    for (int x = 0; x < D; x++)
                        for (int y = 0; y < D; y++)
                            o[x + y] += (U)s[z * D + x] * w[z * D + y] + (U)s1[z * D + x] * w1[z * D + y];
                for (int x = 0; x < 2 * D - 1; x++) acc[x] = red(acc[x] + r128(o[x]));
            }
            t1 += now() - t;
            t = now();
            for (size_t i = 0; i < h + 256; i += 32) {
                U o[D] = {0};
                for (int j = 0; j < 32; j++)
                    for (int x = 0; x < D; x++) o[x] += (U)C[i + j] * W[(i + j) * D + x];
                for (int x = 0; x < D; x++) acc[x] = red(acc[x] + r128(o[x]));
            }
            t2 += now() - t;
            t = now();
            for (size_t i = 0; i < n; i++) {
                uint32_t *f = b[i + 16], *e = b[i];
                u *fs = S0 + ((size_t)f[1] * K + K - 1) * D, *fw = W + (size_t)(f[0] + K - 1) * D;
                __builtin_prefetch(fs);
                __builtin_prefetch(fs + D - 1);
                __builtin_prefetch(fw);
                __builtin_prefetch(fw + D - 1);
                u *s = S0 + ((size_t)e[1] * K + K - 1) * D, *w = W + (size_t)(e[0] + K - 1) * D,
                  p = (1ULL << 35) | ((u)(e[1] & 2047) << 24) | e[4];
                for (int x = 0; x < D; x++) s[x] = r128((U)w[x] * p + s[x]);
            }
            t3 += now() - t;
            for (int x = 0; x < 2 * D - 1; x++) k ^= acc[x];
        }
        if (t1 < b1) b1 = t1;
        if (t2 < b2) b2 = t2;
        if (t3 < b3) b3 = t3;
    }
    printf(
        "d=%d epochs=%d h=2^%s v0=2^%s v1=2^%s n=%zu state %.0f MB: probes %.0f ns/value, right side %.2f ms, insert %.0f ns/value [%d]\n",
        D, K, a[1], a[2], a[3], n, (v0 + v1) * K * D * 8 / 1e6, b1 * 1e9 / n / rep, b2 * 1e3 / rep, b3 * 1e9 / n / rep,
        (int)(k & 1));
}
