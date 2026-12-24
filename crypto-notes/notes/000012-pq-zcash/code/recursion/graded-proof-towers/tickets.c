// gcc -O2 -w -fno-strict-aliasing -march=native tickets.c -lm -o tickets
// relay tickets on the oracle G; times go to stderr. pair(n): i < j < cap(n), u32 each. tree(lN, 16, 16, w): root 32 |
// salt 32 | ctr u32 | 16 paths
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <immintrin.h>
typedef unsigned long u64;
typedef unsigned u32;
typedef unsigned char u8;
#include "oracle.h"
#define R(i, n) for (long i = 0; i < (n); i++)
static long NC;
static double now() {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}
static void many(u64 tag, const u8 *v, const u8 *d, int z, u32 c, int w,
                 u64 *o) { // eight calls, counter c.. after z bytes of d; output word w
#ifdef __AVX512F__
    __m512i m[15] = {0}, r[8];
    R(j, 4) m[j] = _mm512_set1_epi64(((u64 *)v)[j]);
    R(j, z / 8) m[4 + j] = _mm512_set1_epi64(((u64 *)d)[j]);
    m[4 + z / 8] = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7) + _mm512_set1_epi64(c);
    G8f(_mm512_set1_epi64(tag), m, m + 4, r);
    _mm512_storeu_si512(o, r[w]);
#else
    R(l, 8) {
        u8 b[88];
        u64 r[8];
        u32 k = c + l;
        memcpy(b, d, z);
        memcpy(b + z, &k, 4);
        G1(tag, v, b, z + 4, r);
        o[l] = r[w];
    }
#endif
    NC += 8;
}
#define CAP(n) ((n & 1 ? 3u : 2u) << n / 2 + 1)
static int ptest(int n, const u8 *v, const u8 *t) {
    u64 r[8], s[8];
    u32 i, j;
    memcpy(&i, t, 4);
    memcpy(&j, t + 4, 4);
    if (i >= j || j >= CAP(n)) return 0;
    G1(TG(13, 0, 0, 0, n, 0), v, t, 4, r);
    G1(TG(13, 0, 0, 0, n, 0), v, t + 4, 4, s);
    NC += 2;
    return !((*r ^ *s) << 64 - n);
}
static int pmake(int n, const u8 *v, u8 *t) {
    int lt = n / 2 + 3;
    u32 M = (1u << lt) - 1, *T = calloc(4, M + 1);
    u64 o[16];
    for (u32 c = 0; c <= CAP(n); c += 8) {
        u64 *p = o + (c & 8), *q = o + 8 - (c & 8);
        many(TG(13, 0, 0, 0, n, 0), v, t, 0, c, 0, p);
        R(l, 8) __builtin_prefetch(T + (p[l] & M), 1);
        if (c) R(l, 8) {
                u32 x = q[l] & (n < 32 ? (1u << n) - 1 : ~0u), e = c - 8 + l;
                for (u32 h = x & M;; h = h + 1 & M) {
                    if (!T[h]) {
                        T[h] = x & ~M | e + 1;
                        break;
                    }
                    if (!((T[h] ^ x) & ~M)) {
                        u32 a = (T[h] & M) - 1;
                        memcpy(t, &a, 4);
                        memcpy(t + 4, &e, 4);
                        if (ptest(n, v, t)) {
                            free(T);
                            return 1;
                        }
                    }
                }
            }
    }
    free(T);
    return 0;
}
static void col(const u8 *v, long i, u8 *o) {
    u8 r[64];
    memcpy(r, v, 32);
    for (int l = 16; l--;) G1(TG(kCOL, 15, l, l == 15, 0, i), r, r, 0, r);
    NC += 16;
    memcpy(o, r, 32);
}
static int tmake(int lN, int w, const u8 *v, u8 *t, long keep) {
    long N = 1L << lN;
    u8 *b = malloc(64 * N), *p = b;
    long i = 0;
#ifdef __AVX512F__
    for (; i < keep; i += 8) {
        __m512i c[4], m[11] = {0}, y = _mm512_setr_epi64(0, 32, 64, 96, 128, 160, 192, 224);
        R(j, 4) c[j] = _mm512_set1_epi64(((u64 *)v)[j]);
        for (int l = 16; l--;) G8(IX8(i) | _mm512_set1_epi64(TG(kCOL, 15, l, l == 15, 0, 0)), c, m, c);
        R(j, 4) _mm512_i64scatter_epi64(b + 32 * i + 8 * j, y, c[j], 1);
        NC += 128;
    }
#endif
    for (; i < keep; i++) col(v, i, b + 32 * i);
    memset(b + 32 * keep, 7, 32 * (N - keep));
    R(h, lN) {
        glev(15, h + 1, p, N >> h + 1, p + (32 * N >> h));
        NC += N >> h + 1;
        p += 32 * N >> h;
    }
    memcpy(t, p, 32);
    u64 o[8], r[8];
    for (u32 c = 0; c < 256u << w; c += 8) {
        many(TG(14, 0, lN, 0, w, 0), v, t, 64, c, 7, o);
        R(l, 8) if (!(o[l] << 64 - w)) {
            c += l;
            memcpy(t + 64, &c, 4);
            G1(TG(14, 0, lN, 0, w, 0), v, t, 68, r);
            u8 *q = t + 68;
            R(j, 16) {
                long x = j << lN - 4 | ((unsigned short *)r)[j] & (1 << lN - 4) - 1;
                p = b;
                R(h, lN - 4) memcpy(q, p + 32 * (x >> h ^ 1), 32), q += 32, p += 32 * N >> h;
            }
            free(b);
            return 1;
        }
    }
    free(b);
    return 0;
}
static int ttest(int lN, int w, const u8 *v, const u8 *t) {
    u64 r[8];
    u8 b[512], u[64], o[64];
    static const u8 z[32];
    G1(TG(14, 0, lN, 0, w, 0), v, t, 68, r);
    NC++;
    if (r[7] << 64 - w || *(u32 *)(t + 64) >> w + 8) return 0;
    const u8 *q = t + 68;
    R(j, 16) {
        long x = j << lN - 4 | ((unsigned short *)r)[j] & (1 << lN - 4) - 1;
        col(v, x, o);
        R(h, lN - 4) {
            memcpy(u + 32 * (x >> h & 1), o, 32);
            memcpy(u + 32 - 32 * (x >> h & 1), q, 32);
            q += 32;
            G1(TG(kNODE, 15, h + 1, 0, 0, x >> h + 1), z, u, 64, o);
            NC++;
        }
        memcpy(b + 32 * j, o, 32);
    }
    R(h, 4) R(i, 8 >> h) G1(TG(kNODE, 15, lN - 3 + h, 0, 0, i), z, b + 64 * i, 64, o), memcpy(b + 32 * i, o, 32), NC++;
    return !memcmp(b, t, 32);
}
int main() {
    u8 v[32], t[9000];
    srand(1);
    int N[] = {27, 30, 37}, K[] = {1000, 100, 60};
    R(a, 3) {
        long ok = 0, c = 0, fl = 0;
        double s = 0;
        R(k, K[a]) {
            R(i, 32) v[i] = rand(), t[i] = rand();
            NC = 0;
            double x = now();
            int m = pmake(N[a], v, t);
            s += now() - x;
            c += NC;
            ok += m && ptest(N[a], v, t);
            int f = rand() % 64;
            t[f / 8] ^= 1 << f % 8;
            fl += ptest(N[a], v, t);
            t[f / 8] ^= 1 << f % 8;
            v[k % 32] ^= 1;
            fl += ptest(N[a], v, t);
        }
        printf("pair %d: %ld of %d pass, %ld flips pass, calls 2^%.2f\n", N[a], ok, K[a], fl, log2(1. * c / K[a]));
        fprintf(stderr, "make %.2f ms\n", s / K[a] * 1e3);
    }
    int L[] = {18, 16}, W[] = {19, 16};
    R(a, 2) {
        long ok = 0, c = 0, fl = 0, cc, z = 68 + 512 * (L[a] - 4), hf = 0;
        double s = 0, y = 0;
        R(k, 8) {
            R(i, 32) v[i] = rand(), t[32 + i] = rand();
            NC = 0;
            double x = now();
            int m = tmake(L[a], W[a], v, t, 1L << L[a]);
            s += now() - x;
            c += NC;
            NC = 0;
            x = now();
            ok += m && ttest(L[a], W[a], v, t);
            y += now() - x;
            cc = NC;
            R(j, 100) {
                int f = rand() % (8 * z);
                t[f / 8] ^= 1 << f % 8;
                fl += ttest(L[a], W[a], v, t);
                t[f / 8] ^= 1 << f % 8;
            }
            v[k] ^= 1;
            fl += ttest(L[a], W[a], v, t);
            tmake(L[a], W[a], v, t, 15L << L[a] - 4);
            hf += ttest(L[a], W[a], v, t);
        }
        printf(
            "tree 2^%d: %ld of 8 pass, %ld of 808 flips pass, one stratum unfilled %ld of 8; %ld B, calls 2^%.2f; test %ld calls\n",
            L[a], ok, fl, hf, z, log2(c / 8.), cc);
        fprintf(stderr, "make %.1f ms, test %.3f ms\n", s / 8 * 1e3, y / 8 * 1e3);
    }
}
