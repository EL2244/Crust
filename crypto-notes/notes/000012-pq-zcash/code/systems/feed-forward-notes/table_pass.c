// The validator's work on the table for a single transaction at P1 (Section I), on one core.
// K = GF(2)[x] / (x^160 + x^5 + x^3 + x^2 + 1). A vector holds four elements, one in each 128-bit lane.
// Build: cc -O3 -march=native table_pass.c -o table_pass   (needs AVX-512 and VPCLMULQDQ, and 5.1 GB)
// Results go to standard output, and the median times of five runs to standard error.
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __m512i V;
typedef struct {
    V lo, hi;
} K4; // bits 0 to 127, and bits 128 to 159
typedef struct {
    V c[5];
} Wide; // an unreduced sum; c[i] stands at bit 64 i
typedef struct {
    uint64_t w[3];
} K;

#define CLMUL _mm512_clmulepi64_epi128
#define XOR _mm512_xor_si512
#define XOR3(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0x96)
#define LOW32 _mm512_set4_epi32(0, 0, 0, -1)

static inline void mac(Wide *s, K4 a, K4 b) {
    s->c[0] = XOR(s->c[0], CLMUL(a.lo, b.lo, 0x00));
    s->c[1] = XOR3(s->c[1], CLMUL(a.lo, b.lo, 0x01), CLMUL(a.lo, b.lo, 0x10));
    s->c[2] = XOR3(XOR(s->c[2], CLMUL(a.lo, b.lo, 0x11)), CLMUL(a.lo, b.hi, 0x00), CLMUL(a.hi, b.lo, 0x00));
    s->c[3] = XOR3(s->c[3], CLMUL(a.lo, b.hi, 0x01), CLMUL(a.hi, b.lo, 0x10));
    s->c[4] = XOR(s->c[4], CLMUL(a.hi, b.hi, 0x00));
}

static inline K4 reduce(Wide s) {
    V poly = _mm512_set1_epi64(0x2d);
    V mid = XOR3(s.c[2], _mm512_bsrli_epi128(s.c[1], 8), _mm512_bslli_epi128(s.c[3], 8));
    V top = XOR(s.c[4], _mm512_bsrli_epi128(s.c[3], 8));
    V over = _mm512_alignr_epi8(top, mid, 4); // bits 160 to 287
    V t = CLMUL(over, poly, 0x01);
    V lo = XOR3(s.c[0], _mm512_bslli_epi128(XOR(s.c[1], t), 8), CLMUL(over, poly, 0x00));
    V hi =
        XOR3(_mm512_and_si512(mid, LOW32), _mm512_bsrli_epi128(t, 8), CLMUL(_mm512_bsrli_epi128(top, 4), poly, 0x00));
    return (K4){XOR(lo, CLMUL(_mm512_srli_epi64(hi, 32), poly, 0x00)), _mm512_and_si512(hi, LOW32)};
}

static inline K4 mul(K4 a, K4 b) {
    Wide s = {0};
    mac(&s, a, b);
    return reduce(s);
}

static inline K4 add(K4 a, K4 b) { return (K4){XOR(a.lo, b.lo), XOR(a.hi, b.hi)}; }

static K4 broadcast(K a) {
    return (K4){_mm512_set4_epi64(a.w[1], a.w[0], a.w[1], a.w[0]), _mm512_set4_epi64(0, a.w[2], 0, a.w[2])};
}

static K lane(K4 a, int i) {
    uint64_t lo[8], hi[8];
    _mm512_storeu_si512(lo, a.lo);
    _mm512_storeu_si512(hi, a.hi);
    return (K){{lo[2 * i], lo[2 * i + 1], hi[2 * i]}};
}

static inline V gather(const uint8_t *p, size_t step) {
    V v = _mm512_castsi128_si512(_mm_loadu_si128((const void *)p));
    v = _mm512_inserti32x4(v, _mm_loadu_si128((const void *)(p + step)), 1);
    v = _mm512_inserti32x4(v, _mm_loadu_si128((const void *)(p + 2 * step)), 2);
    return _mm512_inserti32x4(v, _mm_loadu_si128((const void *)(p + 3 * step)), 3);
}

// phi_rho of the four rows at p, p + step, ...: three products. A row has blocks of 20 bytes,
// and its last block is cut to 15 bytes if the row has 75.
static inline K4 phi(const uint8_t *p, size_t step, int len, const K4 rho[3]) {
    Wide s = {0};
    s.c[0] = gather(p, step);
    s.c[2] = _mm512_and_si512(gather(p + 16, step), LOW32);
    for (int b = 1; b < 4; b++) {
        K4 e = {gather(p + 20 * b, step), _mm512_and_si512(gather(p + 20 * b + 16, step), LOW32)};
        if (b == 3 && len == 75) e = (K4){_mm512_maskz_mov_epi8(0x7fff7fff7fff7fffull, e.lo), _mm512_setzero_si512()};
        mac(&s, e, rho[b - 1]);
    }
    return reduce(s);
}

static uint64_t state = 88172645463325252ull;
static uint64_t random64(void) {
    state ^= state << 13, state ^= state >> 7, state ^= state << 17;
    return state;
}
static K random_k(void) {
    K a;
    for (int i = 0; i < 3; i++) a.w[i] = random64();
    a.w[2] >>= 32;
    return a;
}

static void *allocate(size_t bytes) {
    void *p = malloc(bytes);
    if (!p) perror("malloc"), exit(1);
    return p;
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

// Bit by bit, for comparison.
static K slow_mul(K a, K b) {
    K r = {{0}};
    for (int i = 159; i >= 0; i--) {
        uint64_t carry = r.w[2] >> 31 & 1, bit = -(b.w[i / 64] >> i % 64 & 1);
        r = (K){{r.w[0] << 1 ^ carry * 0x2d, r.w[1] << 1 | r.w[0] >> 63, (r.w[2] << 1 | r.w[1] >> 63) & 0xffffffff}};
        for (int j = 0; j < 3; j++) r.w[j] ^= a.w[j] & bit;
    }
    return r;
}
static K slow_add(K a, K b) { return (K){{a.w[0] ^ b.w[0], a.w[1] ^ b.w[1], a.w[2] ^ b.w[2]}}; }
static K slow_phi(const uint8_t *row, int len, K rho) {
    K r = {{0}};
    for (int b = 3; b >= 0; b--) {
        K e = {{0}};
        memcpy(e.w, row + 20 * b, len - 20 * b < 20 ? len - 20 * b : 20);
        r = slow_add(slow_mul(r, rho), e);
    }
    return r;
}

// The modulus is irreducible if x^(2^160) = x while x^(2^80) + x and x^(2^32) + x are invertible.
static int irreducible(void) {
    K x = {{2}}, y = x;
    int good = 1;
    for (int i = 1; i <= 160; i++) {
        y = slow_mul(y, y);
        if (i == 32 || i == 80) {
            K a = slow_add(x, y), z = a; // a^(2^160 - 1), which is 1 for a unit of a product of subfields
            for (int j = 1; j < 160; j++) z = slow_mul(slow_mul(z, z), a);
            good &= z.w[0] == 1 && !z.w[1] && !z.w[2];
        }
    }
    return good && !memcmp(&x, &y, sizeof x);
}

enum { INPUTS = 2, D = 4 };
static K rho, omega[INPUTS][D][256]; // the challenge rho_0, and the VOLE values of the one-hot vectors

// <F_0, omega_1 x ... x omega_D> for both inputs: five products per row. The lanes take four
// consecutive groups of A rows. The number of rows is a multiple of 4 A.
static void pass(const uint8_t *table, size_t rows, int len, int A, K result[INPUTS]) {
    K rho2 = slow_mul(rho, rho);
    K4 powers[3] = {broadcast(rho), broadcast(rho2), broadcast(slow_mul(rho2, rho))};
    static K4 first[INPUTS][256];
    size_t groups = rows / A;
    K *level[INPUTS];
    for (int i = 0; i < INPUTS; i++) {
        for (int a = 0; a < A; a++) first[i][a] = broadcast(omega[i][0][a]);
        level[i] = allocate(groups * sizeof(K));
    }
    for (size_t g = 0; g < groups; g += 4) {
        Wide s0 = {0}, s1 = {0};
        for (int a = 0; a < A; a++) {
            K4 f = phi(table + (g * A + a) * len, (size_t)A * len, len, powers);
            mac(&s0, f, first[0][a]);
            mac(&s1, f, first[1][a]);
        }
        for (int k = 0; k < 4; k++) level[0][g + k] = lane(reduce(s0), k), level[1][g + k] = lane(reduce(s1), k);
    }
    for (int i = 0; i < INPUTS; i++) {
        size_t n = groups;
        for (int d = 1; d < D; d++, n = (n + A - 1) / A)
            for (size_t g = 0; g * A < n; g++) {
                Wide s = {0};
                for (size_t a = 0; a < (size_t)A && g * A + a < n; a++)
                    mac(&s, broadcast(level[i][g * A + a]), broadcast(omega[i][d][a]));
                level[i][g] = lane(reduce(s), 0);
            }
        result[i] = level[i][0];
        free(level[i]);
    }
}

// The 14 folds of a shared cycle: four products per row. The lanes take four blocks of 2^14 rows.
static K folds(const uint8_t *table, size_t rows) {
    enum { d = 14 };
    static K4 f[1 << d];
    K rho2 = slow_mul(rho, rho);
    K4 powers[3] = {broadcast(rho), broadcast(rho2), broadcast(slow_mul(rho2, rho))}, sum = {0};
    for (size_t first = 0; first < rows; first += 4 << d) {
        for (size_t x = 0; x < 1 << d; x++) f[x] = phi(table + (first + x) * 75, 75 << d, 75, powers);
        for (int l = 1; l <= d; l++) {
            K4 r = broadcast(omega[0][0][l]);
            for (size_t x = 0; x < 1u << (d - l); x++) f[x] = add(f[2 * x], mul(add(f[2 * x], f[2 * x + 1]), r));
        }
        sum = add(sum, f[0]);
    }
    return slow_add(slow_add(lane(sum, 0), lane(sum, 1)), slow_add(lane(sum, 2), lane(sum, 3)));
}

static int agrees(const uint8_t *table, int len, int A) {
    size_t rows = 4 * A * (A / 2 + 1);
    K fast[INPUTS];
    int good = 1;
    pass(table, rows, len, A, fast);
    for (int i = 0; i < INPUTS; i++) {
        K r = {{0}};
        for (size_t x = 0; x < rows; x++) {
            K w = slow_mul(omega[i][0][x % A], omega[i][1][x / A % A]);
            w = slow_mul(slow_mul(w, omega[i][2][x / A / A]), omega[i][3][0]);
            r = slow_add(r, slow_mul(slow_phi(table + x * len, len, rho), w));
        }
        good &= !memcmp(&r, &fast[i], sizeof r);
    }
    return good;
}

static int folds_agree(const uint8_t *table) {
    static K f[4 << 14];
    for (size_t x = 0; x < 4 << 14; x++) f[x] = slow_phi(table + x * 75, 75, rho);
    for (int l = 1; l <= 14; l++)
        for (size_t x = 0; x < 4u << (14 - l); x++)
            f[x] = slow_add(f[2 * x], slow_mul(slow_add(f[2 * x], f[2 * x + 1]), omega[0][0][l]));
    K slow = slow_add(slow_add(f[0], f[1]), slow_add(f[2], f[3])), fast = folds(table, 4 << 14);
    return !memcmp(&slow, &fast, sizeof slow);
}

static void report(const char *what, double seconds, size_t rows, int products, K r) {
    printf("%s: %zu rows, result %08llx%016llx%016llx\n", what, rows, (unsigned long long)r.w[2],
           (unsigned long long)r.w[1], (unsigned long long)r.w[0]);
    fprintf(stderr, "%s: %.4f s, %.2f ns per row, %.2f ns per product\n", what, seconds, 1e9 * seconds / rows,
            1e9 * seconds / rows / products);
}

static int ascending(const void *a, const void *b) { return *(const double *)a > *(const double *)b ? 1 : -1; }

// Leaves the times of five runs in t, in order.
#define MEDIAN(run)                                                \
    for (int k = 0; k < 5; k++) t[k] = -now(), run, t[k] += now(); \
    qsort(t, 5, sizeof t[0], ascending)

int main(void) {
    double t[5];
    size_t R = (size_t)1 << 26, words = (R + 364) * 75 / 8 + 8;
    uint64_t *memory = allocate(8 * words);
    const uint8_t *table = (const uint8_t *)memory;
    for (size_t i = 0; i < words; i++) memory[i] = random64();
    rho = random_k();
    for (int i = 0; i < INPUTS * D * 256; i++) omega[i / (D * 256)][i / 256 % D][i % 256] = random_k();
    int field = irreducible(), a = agrees(table, 75, 91), b = agrees(table, 80, 91), c = agrees(table, 75, 256);
    printf("the modulus is irreducible: %d\n", field);
    printf("the pass agrees with bitwise arithmetic: %d %d %d\n", a, b, c);
    int d = folds_agree(table);
    printf("so do the folds: %d\n", d);
    if (!(field && a && b && c && d)) return 1;
    struct {
        const char *what;
        size_t rows;
        int len, A;
    } runs[] = {
        {"pass over the table, A = 91", (R + 363) / 364 * 364, 75, 91},
        {"pass over the table, A = 256", R, 75, 256},
        {"pass over the sketch, A = 91", 92 * 91 * 91, 80, 91},
        {"pass over the sketch, A = 256", 1 << 24, 80, 256},
    };
    for (int i = 0; i < 4; i++) {
        K r[INPUTS];
        MEDIAN(pass(table, runs[i].rows, runs[i].len, runs[i].A, r));
        report(runs[i].what, t[2], runs[i].rows, 5, slow_add(r[0], r[1]));
    }
    K r;
    MEDIAN(r = folds(table, R));
    report("folds of a shared cycle", t[2], R, 4, r);
    free(memory);
    return 0;
}
