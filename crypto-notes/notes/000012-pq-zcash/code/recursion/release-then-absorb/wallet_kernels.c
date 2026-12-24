// Times the kernels from which few_challenges_times.py estimates the times under Theorem 33.
//
// The table has ROWS rows over K = GF(2^16), built as GF(256)[w] / (w^2 + w + NU). A column is stored as its low
// bytes and then its high bytes, so one vector holds half of 64 symbols. The program encodes rows of 2^11
// coefficients on all 2^16 points by the additive FFT, checks the result, and times it. Checks go to standard
// output and times to standard error.
#include "field.h"

enum { ROWS = 448, BLOCKS = ROWS / 64, LOG_K = 11, LOG_N = 16 };
typedef unsigned short u16;
typedef struct {
    V lo[BLOCKS], hi[BLOCKS];
} Column;
static u8 NU;
static u16 point[1 << LOG_N]; // point[d] sums the Cantor basis elements named by the bits of d

static u16 mul(u16 a, u16 b) {
    u8 a0 = a, a1 = a >> 8, b0 = b, b1 = b >> 8, top = GM[a1][b1];
    return (GM[a0][b0] ^ GM[top][NU]) | (GM[a0][b1] ^ GM[a1][b0] ^ top) << 8;
}

static void setup(void) {
    f_init();
    for (NU = 1; !gtr(NU); NU++) {} // trace 1 makes w^2 + w + NU irreducible
    u16 basis[16] = {1};
    for (int i = 1; i < 16; i++)
        for (int x = 2; x < 65536; x++)
            if ((mul(x, x) ^ x) == basis[i - 1]) {
                basis[i] = x;
                break;
            }
    for (int d = 1; d < 1 << LOG_N; d++) point[d] = point[d & (d - 1)] ^ basis[__builtin_ctz(d)];
}

#define BY(x, c) _mm512_gf2p8affine_epi64_epi8(x, c, 0)
#define MAT(c) _mm512_set1_epi64(MM[c])

// One coset of the additive FFT, in place: a += t b, then b += a.
static void transform(Column *c, int base) {
    for (int k = LOG_K - 1; k >= 0; k--)
        for (int s = 0; s < 1 << LOG_K; s += 2 << k) {
            u16 t = point[(base + s) >> k];
            u8 t0 = t, t1 = t >> 8;
            V m0 = MAT(t0), m1 = MAT(t1), m2 = MAT(GM[t1][NU]), m3 = MAT(t0 ^ t1);
            for (int i = s; i < s + (1 << k); i++) {
                Column *a = c + i, *b = a + (1 << k);
                for (int j = 0; j < BLOCKS; j++) {
                    a->lo[j] = vx3(a->lo[j], BY(b->lo[j], m0), BY(b->hi[j], m2));
                    a->hi[j] = vx3(a->hi[j], BY(b->lo[j], m1), BY(b->hi[j], m3));
                    b->lo[j] = vx(b->lo[j], a->lo[j]);
                    b->hi[j] = vx(b->hi[j], a->hi[j]);
                }
            }
        }
}

static void encode(Column *table, const Column *rows) {
    for (int base = 0; base < 1 << LOG_N; base += 1 << LOG_K) {
        memcpy(table + base, rows, sizeof(Column) << LOG_K);
        transform(table + base, base);
    }
}

// sum += a b, symbol by symbol, with three byte products and one by NU.
static void products(Column *sum, const Column *a, const Column *b, int n) {
    V nu = _mm512_set1_epi8(NU);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < BLOCKS; j++) {
            V low = _mm512_gf2p8mul_epi8(a[i].lo[j], b[i].lo[j]), top = _mm512_gf2p8mul_epi8(a[i].hi[j], b[i].hi[j]);
            V mid = _mm512_gf2p8mul_epi8(vx(a[i].lo[j], a[i].hi[j]), vx(b[i].lo[j], b[i].hi[j]));
            sum->lo[j] = vx3(sum->lo[j], low, _mm512_gf2p8mul_epi8(top, nu));
            sum->hi[j] = vx3(sum->hi[j], mid, low);
        }
}

// sum += t a for 64 columns that stay in the cache, with another constant t for each.
static void scaled(Column *sum, const Column *a) {
    for (int i = 0; i < 64; i++) {
        u8 t0 = point[i + 300], t1 = point[i + 300] >> 8;
        V m0 = MAT(t0), m1 = MAT(t1), m2 = MAT(GM[t1][NU]), m3 = MAT(t0 ^ t1);
        for (int j = 0; j < BLOCKS; j++) {
            sum->lo[j] = vx3(sum->lo[j], BY(a[i].lo[j], m0), BY(a[i].hi[j], m2));
            sum->hi[j] = vx3(sum->hi[j], BY(a[i].lo[j], m1), BY(a[i].hi[j], m3));
        }
    }
}

static u16 symbol(const Column *c, int row) { return ((const u8 *)c->lo)[row] | ((const u8 *)c->hi)[row] << 8; }

// The value at point d of the polynomial with these coefficients in the basis of subspace polynomials.
static u16 evaluate(const Column *rows, int row, int d) {
    static u16 v[1 << LOG_K];
    for (int i = 0; i < 1 << LOG_K; i++) v[i] = symbol(rows + i, row);
    for (int k = LOG_K - 1; k >= 0; k--)
        for (int i = 0; i < 1 << k; i++) v[i] ^= mul(point[d >> k], v[i + (1 << k)]);
    return v[0];
}

static double best(double a, double b) { return a < b ? a : b; }

int main(void) {
    setup();
    Column *rows = big(sizeof(Column) << LOG_K), *table = big(sizeof(Column) << LOG_N), sum = {0};
    u64 x = 1;
    for (size_t i = 0; i < (sizeof(Column) << LOG_K) / 8; i++)
        ((u64 *)rows)[i] = x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    double fft = 1e9, product = 1e9, scale = 1e9, keccak = 1e9, wide = 1e9;
    static F a[4096], b[4096];
    F dot = F0;
    V state[25] = {0};
    memcpy(a, rows, sizeof a), memcpy(b, rows + 100, sizeof b);
    for (int run = 0; run < 9; run++) {
        double t = now();
        encode(table, rows);
        fft = best(fft, now() - t), t = now();
        products(&sum, table, table + 4096, 4096);
        product = best(product, now() - t), t = now();
        for (int i = 0; i < 1000; i++) {
            scaled(&sum, table + 64 * (i & 1));
            __asm__ volatile("" : : "r"(&sum) : "memory"); // keeps the repeats apart
        }
        scale = best(scale, now() - t), t = now();
        for (int i = 0; i < 100000; i++) kp8(state, 12);
        keccak = best(keccak, now() - t), t = now();
        for (int i = 0; i < 100; i++)
            for (int j = 0; j < 4096; j += 4) VS(a + j, vm(VL(a + j), VL(b + j)));
        wide = best(wide, now() - t), dot = fx(dot, a[run]);
    }
    int wrong = 0;
    for (int i = 0; i < 200; i++) {
        int d = i * 7919 % (1 << LOG_N), row = i * 31 % ROWS;
        wrong += symbol(table + d, row) != evaluate(rows, row, d);
    }
    Column one = {0};
    products(&one, table + 5, table + 9, 1);
    for (int r = 0; r < ROWS; r++) wrong += symbol(&one, r) != mul(symbol(table + 5, r), symbol(table + 9, r));
    printf("200 encoded symbols and %d products checked against scalar code, %d wrong\n", ROWS, wrong);
    fprintf(stderr, "butterfly over GF(2^16)   %.4f ns\n", fft * 1e6 / (ROWS * LOG_K * (1 << (LOG_N - 1))));
    fprintf(stderr, "product over GF(2^16)     %.4f ns\n", product * 1e6 / (ROWS * 4096));
    fprintf(stderr, "constant times GF(2^16)   %.4f ns\n", scale * 1e6 / (ROWS * 64000));
    fprintf(stderr, "product over GF(2^128)    %.4f ns\n", wide * 1e6 / 409600);
    fprintf(stderr, "12-round Keccak call      %.4f ns\n", keccak * 1e6 / 800000);
    return wrong || (fz(dot) && !state[0][0] && !sum.lo[0][0]);
}
