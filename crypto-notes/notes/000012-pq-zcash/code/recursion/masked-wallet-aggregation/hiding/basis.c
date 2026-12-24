// gcc -O2 -march=native basis.c -o basis && ./basis 50000
// Basis search of a layer on uniform coins: failure rate of the space GF(2^16), and of one space GF(2^8)+theta GF(2^8)
// on coins where GF(2^16) fails
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
typedef unsigned __int128 u;
typedef uint64_t w;
static u mul(u a, u b) {
    __m128i x = _mm_set_epi64x(a >> 64, a), y = _mm_set_epi64x(b >> 64, b), p = _mm_set_epi64x(0, 0x87),
            l = _mm_clmulepi64_si128(x, y, 0), h = _mm_clmulepi64_si128(x, y, 17),
            m = _mm_clmulepi64_si128(x, y, 1) ^ _mm_clmulepi64_si128(x, y, 16);
    m ^= _mm_clmulepi64_si128(h, p, 1);
    l ^= _mm_slli_si128(m, 8) ^ _mm_clmulepi64_si128(h ^ _mm_srli_si128(m, 8), p, 0);
    return (u)(w)l[1] << 64 | (w)l[0];
}
static u inv(u a) {
    u r = 1;
    for (int i = 0; i < 127; i++) a = mul(a, a), r = mul(r, a);
    return r;
}
static w s = 88172645463325252ULL;
static w rn() {
    w z = s += 0x9E3779B97F4A7C15ULL;
    z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ z >> 27) * 0x94D049BB133111EBULL;
    return z ^ z >> 31;
}
static u ru() { return (u)rn() << 64 | rn(); }
static int rank(const u *v, int n) {
    u b[128] = {0};
    int r = 0;
    for (int i = 0; i < n; i++) {
        u x = v[i];
        while (x) {
            int k = x >> 64 ? 127 - __builtin_clzll(x >> 64) : 63 - __builtin_clzll(x);
            if (!b[k]) {
                b[k] = x;
                r++;
                break;
            }
            x ^= b[k];
        }
    }
    return r;
}
static u CB[32];
static void eq(const u *r, int n, u *o) {
    *o = 1;
    for (int t = 0; t < n; t++)
        for (int i = 0; i < 1 << t; i++) o[i] ^= o[i + (1 << t)] = mul(o[i], r[t]);
}
static int ok(const u *e, const u *v) {
    u c[128];
    for (int i = 0; i < 128; i++) c[i] = mul(e[i / 16], v[i % 16]);
    return rank(c, 128) == 128;
}
static u sub(int k) {
    u x = 0;
    w y = rn();
    for (int i = 0; i < k; i++)
        if (y >> i & 1) x ^= CB[i];
    return x;
}
int main(int c, char **a) {
    if (c != 2) return fputs("usage: basis COUNT\n", stderr), 2;
    long n = atol(a[1]);
    {
        u A[128] = {0}, B[128];
        CB[0] = 1;
        for (int i = 1; i < 159; i++) {
            u e = i > 127 ? CB[i - 128] : (u)1 << i, t = i > 127 ? e : mul(e, e) ^ e, z = i > 127 ? 0 : (u)1 << i;
            for (int k = 127; k >= 0 && t; k--)
                if (t >> k & 1) {
                    if (!A[k]) {
                        A[k] = t;
                        B[k] = z;
                        break;
                    }
                    t ^= A[k];
                    z ^= B[k];
                }
            if (i > 127) CB[i - 127] = z;
        }
    }
    long f0 = 0;
    for (long i = 0; i < 40 * n; i++) {
        u r[3] = {ru(), ru(), ru()}, e[8];
        eq(r, 3, e);
        f0 += !ok(e, CB);
    }
    printf("GF(2^16) fails %ld of %ld (bound 2^-16 (1+2^-15): %.1f)\n", f0, 40 * n, 40. * n / 65536);
    long cf = 0;
    for (long i = 0; i < n; i++) {
        u r[3] = {ru(), ru(), 0}, e[8], p = 0, q = 0;
        eq(r, 2, e);
        for (int j = 0; j < 4; j++) p ^= mul(e[j], sub(16)), q ^= mul(e[j], sub(16));
        r[2] = mul(p, inv(q));
        eq(r, 3, e);
        if (ok(e, CB)) return puts("forced failure passed"), 1;
        u th = ru(), v[16];
        for (int j = 0; j < 8; j++) v[j] = CB[j], v[8 + j] = mul(th, CB[j]);
        cf += !ok(e, v);
    }
    printf("one theta, on coins where GF(2^16) fails: fails %ld of %ld (share 1/255: %.0f)\n", cf, n, n / 255.);
}
