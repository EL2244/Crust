// Times the creation of a name at the parameters of Section E.2, from the coefficients of a polynomial modulo p =
// 332^32 + 1. Both commitments use exact arithmetic: the moduli are primes that split X^64 + 1, and the matrices are
// stored transformed.
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef __m512i V;
typedef uint64_t u64;
typedef int64_t i64;
typedef unsigned __int128 u128;
enum { N = 8192, COLS1 = 4096, COLS2 = 440, TOP1 = 45, TOP2 = 37, GROUP = 7, GROUPS = 7 };
static const u64 Q1 = (1ULL << 47) - 127, Q2 = 362703571969ULL;

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e3 + t.tv_nsec * 1e-6;
}
static u64 seed = 88172645463325252ULL;
static u64 rnd(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}
static u64 mul(u64 a, u64 b, u64 q) { return (u128)a * b % q; }
static u64 power(u64 a, u64 e, u64 q) {
    u64 r = 1;
    for (; e; e >>= 1, a = mul(a, a, q))
        if (e & 1) r = mul(r, a, q);
    return r;
}
static int reverse6(int i) {
    int r = 0;
    for (int b = 0; b < 6; b++) r |= (i >> b & 1) << (5 - b);
    return r;
}

// A matrix of GROUP*groups rows and cols columns over Z_q[X]/(X^64+1). Entry values at each root take 6 bytes, eight
// columns side by side.
typedef struct {
    u64 q, psi, w[64], wq[64], back[64][64];
    int groups, blocks;
    uint8_t *a;
    V *s;
} Key;

static u64 root(const Key *k, int slot) { return power(k->psi, 2 * reverse6(slot) + 1, k->q); }

static void keygen(Key *k, u64 q, int groups, int cols) {
    k->q = q;
    k->groups = groups;
    k->blocks = cols / 8;
    for (u64 g = 2;; g++) {
        k->psi = power(g, (q - 1) / 128, q);
        if (power(k->psi, 64, q) == q - 1) break;
    }
    for (int i = 1; i < 64; i++) {
        k->w[i] = power(k->psi, reverse6(i), q);
        k->wq[i] = ((u128)k->w[i] << 52) / q;
    }
    for (int s = 0; s < 64; s++) {
        u64 r = power(root(k, s), q - 2, q), x = power(64, q - 2, q);
        for (int i = 0; i < 64; i++, x = mul(x, r, q)) k->back[i][s] = x;
    }
    size_t n = (size_t)64 * groups * k->blocks * GROUP * 8;
    k->a = aligned_alloc(64, 6 * n + 64);
    k->s = aligned_alloc(64, (size_t)64 * k->blocks * 64);
    for (size_t i = 0; i < n; i++) {
        u64 x = rnd() % q;
        memcpy(k->a + 6 * i, &x, 6);
    }
}

// cells[c][col] is coefficient c of column col. out[row][c] is coefficient c of the commitment, in [0, q).
static void commit(const Key *k, const int16_t *cells, u64 (*out)[64]) {
    V q = _mm512_set1_epi64(k->q), q2 = _mm512_set1_epi64(2 * k->q), zero = _mm512_setzero_si512(),
      low = _mm512_set1_epi64((1ULL << 52) - 1);
    for (int b = 0; b < k->blocks; b++) {
        V x[64];
        for (int c = 0; c < 64; c++)
            x[c] = _mm512_cvtepi16_epi64(_mm_loadu_si128((__m128i *)(cells + (size_t)c * k->blocks * 8 + 8 * b))) + q;
        for (int len = 32, i = 1; len; len /= 2)
            for (int start = 0; start < 64; start += 2 * len, i++) {
                V w = _mm512_set1_epi64(k->w[i]), wq = _mm512_set1_epi64(k->wq[i]);
                for (int j = start; j < start + len; j++) {
                    V h = _mm512_madd52hi_epu64(zero, x[j + len], wq);
                    V t = (_mm512_madd52lo_epu64(zero, x[j + len], w) - _mm512_madd52lo_epu64(zero, h, q)) & low;
                    x[j + len] = x[j] - t + q2;
                    x[j] += t;
                }
            }
        for (int c = 0; c < 64; c++) k->s[c * k->blocks + b] = x[c]; // below 14 q
    }
    static u64 value[GROUP * GROUPS][64];
    V spread = _mm512_set_epi8(0, 0, 47, 46, 45, 44, 43, 42, 0, 0, 41, 40, 39, 38, 37, 36, 0, 0, 35, 34, 33, 32, 31, 30,
                               0, 0, 29, 28, 27, 26, 25, 24, 0, 0, 23, 22, 21, 20, 19, 18, 0, 0, 17, 16, 15, 14, 13, 12,
                               0, 0, 11, 10, 9, 8, 7, 6, 0, 0, 5, 4, 3, 2, 1, 0);
    const uint8_t *a = k->a;
    for (int s = 0; s < 64; s++)
        for (int g = 0; g < k->groups; g++) {
            V lo[GROUP], hi[GROUP];
            for (int r = 0; r < GROUP; r++) lo[r] = hi[r] = zero;
            for (int b = 0; b < k->blocks; b++) {
                V x = k->s[s * k->blocks + b];
                for (int r = 0; r < GROUP; r++, a += 48) {
                    V y = _mm512_maskz_permutexvar_epi8(0x3f3f3f3f3f3f3f3fULL, spread, _mm512_loadu_si512(a));
                    lo[r] = _mm512_madd52lo_epu64(lo[r], x, y);
                    hi[r] = _mm512_madd52hi_epu64(hi[r], x, y);
                }
            }
            for (int r = 0; r < GROUP; r++) {
                u128 t = 0;
                for (int l = 0; l < 8; l++) t += (u64)lo[r][l] + ((u128)(u64)hi[r][l] << 52);
                value[g * GROUP + r][s] = t % k->q;
            }
        }
    for (int r = 0; r < GROUP * k->groups; r++)
        for (int i = 0; i < 64; i++) {
            u128 t = 0;
            for (int s = 0; s < 64; s++) t += (u128)value[r][s] * k->back[i][s];
            out[r][i] = t % k->q;
        }
}

// 32 digits in [-166, 166] of a number below p, written at out[0], out[step], ...
static void digits332(const u64 *x, int16_t *out, size_t step) {
    const u64 big = 332ULL * 332 * 332 * 332 * 332 * 332 * 332;
    u64 y[5], carry = 0;
    memcpy(y, x, 40);
    for (int j = 0, top = 4; j < 32; top--) {
        u64 r = 0;
        for (int i = top; i >= 0; i--) __asm__("divq %2" : "+a"(y[i]), "+d"(r) : "r"(big));
        for (int i = 0; i < 7 && j < 32; i++, j++, r /= 332) {
            u64 d = r % 332 + carry;
            carry = d > 166;
            out[j * step] = d - 332 * carry;
        }
    }
    if (carry) { // 332^32 = -1
        for (int j = 0; j < 32 && --out[j * step] < -166; j++) out[j * step] += 332;
    }
}

// One SIS stage modulo 2^16, with an unstructured matrix of 32*vectors rows.
static void stage(const V *matrix, int vectors, const uint8_t *in, int n, V *out) {
    for (int v = 0; v < vectors; v++) out[v] = _mm512_setzero_si512();
    for (int i = 0; i < n; i++, matrix += vectors) {
        V d = _mm512_set1_epi16(in[i]);
        for (int v = 0; v < vectors; v++) out[v] = _mm512_add_epi16(out[v], _mm512_mullo_epi16(matrix[v], d));
    }
}

static V *random_matrix(size_t vectors) {
    V *m = aligned_alloc(64, vectors * 64);
    for (size_t i = 0; i < vectors * 8; i++) ((u64 *)m)[i] = rnd();
    return m;
}

int main(void) {
    static Key k1, k2;
    static u64 coef[N][5], c1[49][64], c2[42][64];
    static int16_t s[64 * COLS1], t[64 * COLS2];
    static uint8_t w0[20608], w1[7488], w2[2560];
    keygen(&k1, Q1, 7, COLS1);
    keygen(&k2, Q2, 6, COLS2);
    V *b1 = random_matrix(20608 * 15), *b2 = random_matrix(7488 * 5), *b3 = random_matrix(2560 * 4), o[15];
    double best[5] = {1e9, 1e9, 1e9, 1e9, 1e9};
    for (int run = 0; run < 20; run++) {
        for (int i = 0; i < N; i++) {
            for (int j = 0; j < 4; j++) coef[i][j] = rnd();
            coef[i][4] = rnd() % 4000;
        }
        double t0 = now();
        for (int i = 0; i < N; i++) digits332(coef[i], s + (i & 1) * COLS1 + i / 2, 2 * COLS1);
        double t1 = now();
        commit(&k1, s, c1);
        double t2 = now();
        for (int r = 0, col = 0; r < 49; r++) {
            int drop = r < TOP1 ? 13 : 21, n = (47 - drop + 3) / 4;
            for (int c = 0; c < 64; c++) {
                i64 x = ((i64)c1[r][c] - (c1[r][c] > Q1 / 2 ? (i64)Q1 : 0) + (1LL << (drop - 1))) >> drop;
                for (int j = 0; j < n; j++) {
                    i64 d = ((x + 8) & 15) - 8;
                    t[c * COLS2 + col + j] = d;
                    x = (x - d) >> 4;
                }
            }
            col += n;
        }
        commit(&k2, t, c2);
        double t3 = now();
        int n = 0;
        for (int r = 0; r < 41; r++) {
            int drop = r < TOP2 ? 7 : 13;
            for (int c = 0; c < 64; c += 2) {
                u128 x = c2[r][c] >> drop | (u128)(c2[r][c + 1] >> drop) << (39 - drop);
                for (int j = 0; j < (39 - drop) / 2; j++, x >>= 4) w0[n++] = x & 15;
            }
        }
        stage(b1, 15, w0, n, o);
        for (int i = 0; i < 7488; i++) w1[i] = ((uint8_t *)o)[i / 8] >> i % 8 & 1;
        stage(b2, 5, w1, 7488, o);
        for (int i = 0; i < 2560; i++) w2[i] = ((uint8_t *)o)[i / 8] >> i % 8 & 1;
        stage(b3, 4, w2, 2560, o);
        double t4 = now(), d[5] = {t1 - t0, t2 - t1, t3 - t2, t4 - t3, t4 - t0};
        for (int i = 0; i < 5; i++)
            if (d[i] < best[i]) best[i] = d[i];
    }
    // Check row 0 of the first commitment at one root, by direct evaluation, and the digits modulo a prime.
    u64 z = root(&k1, 0), want = 0, got = 0;
    for (int col = 0; col < COLS1; col++) {
        u64 a = 0, v = 0;
        memcpy(&a, k1.a + (size_t)(col / 8) * GROUP * 48 + col % 8 * 6, 6);
        for (int c = 63; c >= 0; c--) v = (mul(v, z, Q1) + s[c * COLS1 + col] + Q1) % Q1;
        want = (want + mul(a, v, Q1)) % Q1;
    }
    for (int c = 63; c >= 0; c--) got = (mul(got, z, Q1) + c1[0][c]) % Q1;
    int digits_ok = 1;
    u64 p = (power(332, 32, Q1) + 1) % Q1;
    for (int i = 0; i < N; i++) {
        u64 x = 0, y = 0;
        for (int j = 4; j >= 0; j--) x = (((u128)x << 64) + coef[i][j]) % Q1;
        for (int j = 31; j >= 0; j--) {
            int d = s[(2 * j + (i & 1)) * COLS1 + i / 2];
            digits_ok &= d >= -166 && d <= 166;
            y = (mul(y, 332, Q1) + d + Q1) % Q1;
        }
        digits_ok &= y == x || (y + p) % Q1 == x;
    }
    printf("digits %.2f ms, first commitment %.2f, second %.2f, name chain %.2f, total %.2f ms; checks %d %d\n",
           best[0], best[1], best[2], best[3], best[4], got == want, digits_ok);
    return got != want || !digits_ok;
}
