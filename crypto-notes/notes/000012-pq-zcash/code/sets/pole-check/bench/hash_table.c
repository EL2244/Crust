// gcc -O3 -march=native hash_table.c; args: log slots, values per block
// exact set of 32-byte values, with huge pages, pre-touched, prefetch 16 ahead
// two tables (previous epoch: probe; current epoch: probe-and-insert); 64-byte bucket of 16-bit tags, values apart,
// keyed index
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
#include <immintrin.h>
typedef uint64_t u;
u st = 1;
static inline u g() {
    st += 0x9E3779B97F4A7C15ULL;
    u z = st;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
void *al(size_t n) {
    void *p = mmap(0, n, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == (void *)-1) exit(2);
    madvise(p, n, MADV_HUGEPAGE);
    memset(p, 0, n);
    return p;
}
double now() {
    struct timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}
typedef struct {
    uint16_t *t;
    u *v;
    size_t m;
} S; // 32 slots a bucket
u K[4];
static inline u hh(u *x) {
    unsigned __int128 a = (unsigned __int128)(x[0] ^ K[0]) * (x[1] ^ K[1]),
                      b = (unsigned __int128)(x[2] ^ K[2]) * (x[3] ^ K[3]);
    u z = (u)a ^ (u)(a >> 64) ^ (u)b ^ (u)(b >> 64);
    return z * 0x9E3779B97F4A7C15ULL;
}
static inline uint32_t eq(uint16_t *p, uint16_t x) {
    __m256i k = _mm256_set1_epi16(x);
    __m256i a = _mm256_cmpeq_epi16(_mm256_load_si256((void *)p), k),
            b = _mm256_cmpeq_epi16(_mm256_load_si256((void *)(p + 16)), k);
    return _pext_u32(_mm256_movemask_epi8(a), 0x55555555) | (_pext_u32(_mm256_movemask_epi8(b), 0x55555555) << 16);
}
static inline int op(S *s, u *x, u h, int ins) {
    size_t b = (h >> 16) & (s->m - 1);
    uint16_t t = (h & 0xffff) | 1;
    for (;;) {
        uint16_t *p = s->t + b * 32;
        uint32_t m = eq(p, t);
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            if (!memcmp(s->v + (b * 32 + j) * 4, x, 32)) return 1;
        }
        uint32_t z = eq(p, 0);
        if (z) {
            if (ins) {
                int j = __builtin_ctz(z);
                p[j] = t;
                memcpy(s->v + (b * 32 + j) * 4, x, 32);
            }
            return 0;
        }
        b = (b + 1) & (s->m - 1);
    }
}
int main(int c, char **a) {
    int lg = c == 3 ? atoi(a[1]) : 0, bad = 0;
    if (lg < 5 || lg > 40 || atol(a[2]) < 1 || atol(a[2]) > 28L << (lg - 5))
        return puts("usage: hash_table LOG_SLOTS VALUES  (5 to 40, and at most 7/8 of the slots)"), 2;
    size_t n = atol(a[2]), m = 1ULL << (lg - 5);
    for (int i = 0; i < 4; i++) K[i] = g();
    S s[2];
    for (int e = 0; e < 2; e++) s[e] = (S){al(m * 64), al(m * 1024), m};
    size_t N = m * 28;
    u(*b)[4] = malloc(32 * (n + 16)), *h = malloc(8 * (n + 16));
    for (int e = 0; e < 2; e++) {
        double T = 0, Tl = 0;
        size_t d = 0, done = 0, nl = 0;
        while (done + n <= N) {
            for (size_t i = 0; i < n; i++)
                for (int j = 0; j < 4; j++) b[i][j] = g();
            double t = now();
            for (size_t i = 0; i < n; i++) h[i] = hh(b[i]);
            for (int i = 0; i < 16; i++) h[n + i] = 0;
            for (size_t i = 0; i < n; i++) {
                size_t f = (h[i + 16] >> 16) & (m - 1);
                __builtin_prefetch(s[0].t + f * 32);
                __builtin_prefetch(s[1].t + f * 32);
                d += op(s + (1 - e), b[i], h[i], 0) + op(s + e, b[i], h[i], 1);
            }
            t = now() - t;
            T += t;
            done += n;
            if (done > N * 0.9) {
                Tl += t;
                nl += n;
            }
        }
        size_t r = 0;
        for (size_t i = 0; i < n; i++) r += op(s + e, b[i], h[i], 0);
        printf(
            "epoch %d: %zu values, %.1f B/value, probe previous + probe/insert current %.0f ns mean, %.0f ns last tenth, dups %zu, replay caught %zu/%zu\n",
            e, done, m * 1088.0 / done, T * 1e9 / done, Tl * 1e9 / nl, d, r, n);
        bad |= r != n;
    }
    return bad;
}
