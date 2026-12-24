// Rates modulo primes: E = F_q[i] with q = 2^63 + 99, F_Q with Q = 2^250 + 2493,
// the integer sums of round X3, and ring products through eight 50-bit primes.
#include "field.h"
#include "util.h"

typedef uint16_t u16;
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#define LO _mm512_madd52lo_epu64
#define HI _mm512_madd52hi_epu64
#define SPREAD _mm512_set1_epi64
#define ZERO _mm512_setzero_si512()
#define MASK ((1ull << 52) - 1)
enum { CELLS = 1 << 22, PERIOD = 1 << 14, INNER = 1 << 11 };
static u16 *cell;

// ---- E

static const u64 q = (1ull << 63) + 99;
typedef struct {
    u64 re, im;
} E;
INLINE u64 reduce_q(u128 x) { // 2^63 = -99
    u128 t = (x >> 63) * 99;
    u128 r = (x & (q - 100)) + 99 * (t >> 63) + q - (t & (q - 100));
    r -= r >= q ? q : 0;
    return r - (r >= q ? q : 0);
}
INLINE u64 sub_q(u64 a, u64 b) { return a - b + (a < b ? q : 0); }
INLINE E add_E(E a, E b) { return (E){sub_q(a.re, q - b.re), sub_q(a.im, q - b.im)}; }
INLINE E sub_E(E a, E b) { return (E){sub_q(a.re, b.re), sub_q(a.im, b.im)}; }
INLINE E mul_E(E a, E b) {
    return (E){reduce_q((u128)a.re * b.re + (u128)a.im * (q - b.im)), reduce_q((u128)a.re * b.im + (u128)a.im * b.re)};
}
INLINE E scale_E(E a, u64 c) { return (E){reduce_q((u128)a.re * c), reduce_q((u128)a.im * c)}; }
static E random_E(void) { return (E){random_word() % q, random_word() % q}; }
static E sum_round_E(E claim, E h0, E h2, E y) {
    E h1 = sub_E(sub_E(claim, add_E(h0, h0)), h2);
    return add_E(h0, mul_E(y, add_E(h1, mul_E(y, h2))));
}

// Eight elements of E in two limbs each, in Montgomery form with R = 2^104.
typedef struct {
    V re[2], im[2];
} E8;
typedef struct {
    V re[4], im[4];
} LongE;
static u64 q_inverse; // -1/q modulo 2^52
INLINE void muladd_q(V *s, const V *a, const V *b, int limbs) {
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < limbs; j++)
            s[i + j] = LO(s[i + j], a[i], b[j]), s[i + j + 1] = HI(s[i + j + 1], a[i], b[j]);
}
INLINE void carry_q(V *r, V lo, V hi) {
    r[0] = _mm512_and_si512(lo, SPREAD(MASK)), r[1] = ADD(hi, _mm512_srai_epi64(lo, 52));
}
INLINE void montgomery_q(V *r, V *s) {
    for (int i = 0; i < 2; i++) {
        V m = LO(ZERO, s[i], SPREAD(q_inverse));
        muladd_q(s + i, (V[]){SPREAD(q & MASK), SPREAD(q >> 52)}, &m, 1);
        s[i + 1] = ADD(s[i + 1], _mm512_srli_epi64(s[i], 52));
    }
    carry_q(r, s[2], s[3]);
}
INLINE void sub_q8(V *r, const V *a, const V *b, u64 k) { // a - b + k q
    carry_q(r, ADD(SUB(a[0], b[0]), SPREAD(k * (q & MASK))), ADD(SUB(a[1], b[1]), SPREAD(k * (q >> 52))));
}
INLINE E8 sub_E8(E8 a, E8 b) {
    sub_q8(a.re, a.re, b.re, 2), sub_q8(a.im, a.im, b.im, 2);
    return a;
}
INLINE void muladd_E8(LongE *s, E8 a, E8 b) {
    V minus[2];
    sub_q8(minus, (V[]){ZERO, ZERO}, b.im, 4);
    muladd_q(s->re, a.re, b.re, 2), muladd_q(s->re, a.im, minus, 2), muladd_q(s->im, a.re, b.im, 2),
        muladd_q(s->im, a.im, b.re, 2);
}
INLINE void muladd_cells(LongE *s, E8 a, V c) { muladd_q(s->re, a.re, &c, 1), muladd_q(s->im, a.im, &c, 1); }
INLINE E8 reduce_E8(LongE s) {
    E8 r;
    montgomery_q(r.re, s.re), montgomery_q(r.im, s.im);
    return r;
}
INLINE E8 fold_E8(E8 z, E8 a, E8 y, E8 b) {
    LongE s = {0};
    muladd_E8(&s, a, z), muladd_E8(&s, b, y);
    return reduce_E8(s);
}
static const u64 R = (u64)(((u128)1 << 104) % ((1ull << 63) + 99));
static E8 spread_E(E a) {
    return (E8){{SPREAD(a.re & MASK), SPREAD(a.re >> 52)}, {SPREAD(a.im & MASK), SPREAD(a.im >> 52)}};
}
static E sum_lanes_E(E8 a) {
    return (E){reduce_q(_mm512_reduce_add_epi64(a.re[0]) + ((u128)_mm512_reduce_add_epi64(a.re[1]) << 52)),
               reduce_q(_mm512_reduce_add_epi64(a.im[0]) + ((u128)_mm512_reduce_add_epi64(a.im[1]) << 52))};
}
INLINE V cells(int i) { return _mm512_cvtepu16_epi64(_mm_load_si128((__m128i *)cell + i)); }

// Round X3: build weights that repeat from copy to copy, and run the sum rounds against the cells.
// The weights w are plain residues, and the folded cells u carry a factor R.
static void rounds_E(void) {
    enum { N = CELLS / 8 };
    E8 *w = room(N * sizeof(E8)), *u = room(N / 2 * sizeof(E8)), *base = random_room(PERIOD / 8 * sizeof(E8));
    E claim = {0};
    for (int i = 0; i < 4 * PERIOD; i++) ((u64 *)base)[i] >>= i & 8 ? 53 : 12;
    double start = now();
    for (int t = 0; t < CELLS / PERIOD; t++) {
        E8 g = spread_E(random_E());
        for (int i = 0; i < PERIOD / 8; i++) {
            LongE s = {0};
            muladd_E8(&s, base[i], g);
            w[t * PERIOD / 8 + i] = reduce_E8(s);
        }
    }
    double seconds = now() - start;
    for (int i = 0; i < N; i++) {
        LongE s = {0};
        muladd_cells(&s, w[i], cells(i));
        claim = add_E(claim, scale_E(sum_lanes_E(reduce_E8(s)), R));
    }
    start = now();
    for (int n = N / 2; n; n /= 2) {
        int first = n == N / 2;
        E h0 = {0}, h2 = {0}, y = random_E(), yR = scale_E(y, R), zR = sub_E((E){R, 0}, yR);
        E8 Y = spread_E(yR), Z = spread_E(zR), Y2 = spread_E(scale_E(yR, R)), Z2 = spread_E(scale_E(zR, R));
        for (int from = 0; from < n; from += 128) {
            LongE s0 = {0}, s2 = {0}, s3 = {0};
            for (int i = from; i < from + 128 && i < n; i++) {
                E8 d = sub_E8(w[i + n], w[i]);
                if (first) {
                    LongE s = {0};
                    muladd_cells(&s0, w[i], cells(i)), muladd_cells(&s2, d, cells(i + n)),
                        muladd_cells(&s3, d, cells(i));
                    muladd_cells(&s, Z2, cells(i)), muladd_cells(&s, Y2, cells(i + n));
                    u[i] = reduce_E8(s);
                } else {
                    muladd_E8(&s0, w[i], u[i]), muladd_E8(&s2, d, sub_E8(u[i + n], u[i]));
                    u[i] = fold_E8(Z, u[i], Y, u[i + n]);
                }
                w[i] = fold_E8(Z, w[i], Y, w[i + n]);
            }
            h0 = add_E(h0, sum_lanes_E(reduce_E8(s0)));
            h2 = add_E(h2, sub_E(sum_lanes_E(reduce_E8(s2)), sum_lanes_E(reduce_E8(s3))));
        }
        if (first) h0 = scale_E(h0, R), h2 = scale_E(h2, R);
        claim = sum_round_E(claim, h0, h2, y);
    }
    rate("sum_E", seconds + now() - start, CELLS, "cell: weights and all sum rounds over E");
    LongE s = {0};
    muladd_E8(&s, w[0], u[0]);
    E end = sum_lanes_E(reduce_E8(s));
    check("sum rounds over E end in the product of the folded tables", end.re == claim.re && end.im == claim.im);
    free(w), free(u);
}

// A pass over keys modulo q against the weights of several claims, each a tensor product.
INLINE void pass_E(const V *key, size_t blocks, int claims, const V *w, const E *outer, E *sum) {
    for (size_t b = 0; b < blocks; b++) {
        V s[2 * claims][3];
        for (int c = 0; c < 2 * claims; c++) s[c][0] = s[c][1] = s[c][2] = ZERO;
        for (int i = 0; i < INNER / 8; i++) {
            V k0 = key[b * INNER / 8 + i], k1 = _mm512_srli_epi64(k0, 52);
            for (int c = 0; c < 2 * claims; c++) {
                V w0 = w[(i * 2 * claims + c) * 2], w1 = w[(i * 2 * claims + c) * 2 + 1];
                s[c][0] = LO(s[c][0], k0, w0);
                s[c][1] = LO(LO(HI(s[c][1], k0, w0), k0, w1), k1, w0);
                s[c][2] = LO(HI(HI(s[c][2], k0, w1), k1, w0), k1, w1);
            }
        }
        for (int c = 0; c < claims; c++) {
            u64 part[2];
            for (int h = 0; h < 2; h++) {
                u128 limb[3] = {0};
                for (int l = 0; l < 3; l++)
                    for (int i = 0; i < 8; i++) limb[l] += ((u64 *)&s[2 * c + h][l])[i];
                u64 top = reduce_q((u128)reduce_q(limb[2] << 52) + limb[1]);
                part[h] = reduce_q(((u128)top << 52) + limb[0]);
            }
            sum[c] = add_E(sum[c], mul_E((E){part[0], part[1]}, outer[b]));
        }
    }
}
static void keys_E(void) {
    size_t blocks = 300000000 / 8 / INNER;
    u64 *key = random_room(blocks * INNER * 8), *w = room(INNER * 16 * 8);
    E *inner = room(INNER * sizeof(E)), *outer = room(blocks * sizeof(E)), expected = {0};
    for (int i = 0; i < INNER; i++) inner[i] = random_E();
    for (size_t b = 0; b < blocks; b++) outer[b] = random_E();
    for (int claims = 1; claims <= 4; claims += 3) {
        E sum[4] = {0};
        for (int i = 0; i < INNER; i++)
            for (int c = 0; c < 2 * claims; c++) {
                u64 x = c & 1 ? inner[i].im : inner[i].re, *p = w + (i / 8 * 2 * claims + c) * 16 + i % 8;
                p[0] = x & MASK, p[8] = x >> 52;
            }
        double start = now();
        if (claims == 1)
            pass_E((V *)key, blocks, 1, (V *)w, outer, sum);
        else
            pass_E((V *)key, blocks, 4, (V *)w, outer, sum);
        rate(claims == 1 ? "keys_E_1" : "keys_E_4", now() - start, (double)blocks * INNER,
             claims == 1 ? "key coefficient modulo q: one claim, 300 MB"
                         : "key coefficient modulo q: four claims at once");
        if (!timing && claims == 1)
            for (size_t i = 0; i < blocks * INNER; i++)
                expected = add_E(expected, scale_E(mul_E(inner[i % INNER], outer[i / INNER]), key[i] % q));
        check("the pass over keys modulo q agrees with a plain sum",
              sum[claims - 1].re == expected.re && sum[claims - 1].im == expected.im);
    }
    free(key);
}

// ---- F_Q, eight elements at a time in five limbs of 52 bits, in Montgomery form with R = 2^260

typedef struct {
    V l[5];
} Q8;
typedef struct {
    V l[10];
} Long;
static const u64 Q[5] = {2493, 0, 0, 0, 1ull << 42};
static u64 Q_inverse; // -1/Q modulo 2^52
static Q8 unit;       // R modulo Q

INLINE void muladd_Q(Long *s, Q8 a, Q8 b, int limbs) { // b has the given number of limbs
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < limbs; j++)
            s->l[i + j] = LO(s->l[i + j], a.l[i], b.l[j]), s->l[i + j + 1] = HI(s->l[i + j + 1], a.l[i], b.l[j]);
}
INLINE Q8 carry_Q(Q8 a) {
    for (int i = 0; i < 4; i++)
        a.l[i + 1] = ADD(a.l[i + 1], _mm512_srai_epi64(a.l[i], 52)), a.l[i] = _mm512_and_si512(a.l[i], SPREAD(MASK));
    return a;
}
INLINE Q8 reduce_Q(Long s) { // a general Q: all five limbs are multiplied
    for (int i = 0; i < 5; i++) {
        V m = LO(ZERO, s.l[i], SPREAD(Q_inverse));
        for (int j = 0; j < 5; j++)
            s.l[i + j] = LO(s.l[i + j], m, SPREAD(Q[j])), s.l[i + j + 1] = HI(s.l[i + j + 1], m, SPREAD(Q[j]));
        s.l[i + 1] = ADD(s.l[i + 1], _mm512_srli_epi64(s.l[i], 52));
    }
    return carry_Q((Q8){{s.l[5], s.l[6], s.l[7], s.l[8], s.l[9]}});
}
INLINE Q8 mul_Q(Q8 a, Q8 b) {
    Long s = {0};
    muladd_Q(&s, a, b, 5);
    return reduce_Q(s);
}
INLINE Q8 add_Q(Q8 a, Q8 b) {
    for (int i = 0; i < 5; i++) a.l[i] = ADD(a.l[i], b.l[i]);
    return carry_Q(a);
}
INLINE Q8 sub_Q(Q8 a, Q8 b) { // a - b + 4Q
    for (int i = 0; i < 5; i++) a.l[i] = ADD(SUB(a.l[i], b.l[i]), SPREAD(4 * Q[i]));
    return carry_Q(a);
}
INLINE Q8 fold_Q(Q8 y0, Q8 a, Q8 y1, Q8 b, int limbs) {
    Long s = {0};
    muladd_Q(&s, y0, a, limbs);
    muladd_Q(&s, y1, b, limbs);
    return reduce_Q(s);
}
static Q8 small(Q8 a) { return mul_Q(a, unit); }
static Q8 sum_lanes_Q(Q8 a) {
    for (int i = 0; i < 5; i++) a.l[i] = SPREAD(_mm512_reduce_add_epi64(a.l[i]));
    return small(carry_Q(a));
}
static Q8 random_Q(int same) {
    Q8 a;
    for (int i = 0; i < 40; i++)
        ((u64 *)&a)[i] = same && i % 8 ? ((u64 *)&a)[i - 1] : random_word() >> (i < 32 ? 12 : 22);
    return a;
}
static int same_Q(Q8 a, Q8 b) { // lane 0 of a - b is 0 or Q after a reduction
    Q8 d = small(sub_Q(small(a), small(b)));
    int zero = 1, full = 1;
    for (int i = 0; i < 5; i++) zero &= ((u64 *)&d.l[i])[0] == 0, full &= ((u64 *)&d.l[i])[0] == Q[i];
    return zero || full;
}
INLINE Q8 cells8(int i) { return (Q8){{cells(i)}}; }

static void rounds_Q(void) {
    enum { N = CELLS / 8 };
    Q8 *w = room(N * sizeof(Q8)), *u = room(N / 2 * sizeof(Q8)), *base = room(PERIOD / 8 * sizeof(Q8)), claim = {0},
       square = unit;
    for (int i = 0; i < 260; i++) square = small(add_Q(square, square)); // R^2
    for (int i = 0; i < PERIOD / 8; i++) base[i] = random_Q(0);
    double start = now();
    for (int t = 0; t < CELLS / PERIOD; t++) {
        Q8 g = random_Q(1);
        for (int i = 0; i < PERIOD / 8; i++) w[t * PERIOD / 8 + i] = mul_Q(g, base[i]);
    }
    double seconds = now() - start;
    for (int i = 0; i < N; i++) claim = small(add_Q(claim, mul_Q(w[i], mul_Q(square, cells8(i)))));
    claim = sum_lanes_Q(claim);
    start = now();
    for (int n = N / 2; n; n /= 2) {
        int first = n == N / 2;
        Q8 h0 = {0}, h2 = {0}, y = random_Q(1), z = small(sub_Q(unit, y)), y2 = mul_Q(y, square), z2 = mul_Q(z, square);
        for (int from = 0; from < n; from += 64) {
            Long s0 = {0}, s2 = {0}, s3 = {0};
            for (int i = from; i < from + 64 && i < n; i++) {
                Q8 d = sub_Q(w[i + n], w[i]);
                if (first) {
                    muladd_Q(&s0, w[i], cells8(i), 1), muladd_Q(&s2, d, cells8(i + n), 1),
                        muladd_Q(&s3, d, cells8(i), 1);
                    u[i] = fold_Q(z2, cells8(i), y2, cells8(i + n), 1);
                } else {
                    muladd_Q(&s0, w[i], u[i], 5), muladd_Q(&s2, d, sub_Q(u[i + n], u[i]), 5);
                    u[i] = fold_Q(z, u[i], y, u[i + n], 5);
                }
                w[i] = fold_Q(z, w[i], y, w[i + n], 5);
            }
            h0 = small(add_Q(h0, reduce_Q(s0)));
            h2 = small(add_Q(h2, sub_Q(reduce_Q(s2), reduce_Q(s3))));
        }
        h0 = sum_lanes_Q(h0), h2 = sum_lanes_Q(h2);
        if (first) h0 = mul_Q(h0, square), h2 = mul_Q(h2, square);
        Q8 h1 = small(sub_Q(small(sub_Q(claim, add_Q(h0, h0))), h2));
        claim = small(add_Q(h0, mul_Q(y, add_Q(h1, mul_Q(y, h2)))));
    }
    rate("sum_Q", seconds + now() - start, CELLS, "cell: weights and all sum rounds over F_Q");
    check("sum rounds over F_Q end in the product of the folded tables", same_Q(claim, sum_lanes_Q(mul_Q(w[0], u[0]))));
    free(w), free(u);
}

INLINE void pass_Q(const Q8 *key, size_t blocks, int claims, const Q8 *w, const Q8 *outer, Q8 *sum) {
    for (size_t b = 0; b < blocks; b++)
        for (int c = 0; c < claims; c++) { // a block of keys stays in the cache for the later claims
            Long s = {0};
            for (int i = 0; i < INNER / 8; i++) muladd_Q(&s, key[b * INNER / 8 + i], w[c * INNER / 8 + i], 5);
            sum[c] = small(add_Q(sum[c], mul_Q(small(reduce_Q(s)), outer[b])));
        }
}
static void keys_Q(void) {
    size_t blocks = (timing ? 2000000000 : 20000000) / 40 / INNER;
    Q8 *key = room(blocks * INNER * 40), *w = room(3 * INNER * 40), *outer = room(blocks * sizeof(Q8)), expected = {0};
    for (size_t i = 0; i < blocks * INNER / 8; i++) key[i] = random_Q(0);
    for (int i = 0; i < 3 * INNER / 8; i++) w[i] = random_Q(0);
    for (size_t b = 0; b < blocks; b++) outer[b] = random_Q(1);
    for (int claims = 1; claims <= 3; claims += 2) {
        Q8 sum[3] = {0};
        double start = now();
        pass_Q(key, blocks, claims, w, outer, sum);
        rate(claims == 1 ? "keys_Q_1" : "keys_Q_3", now() - start, (double)blocks * INNER,
             claims == 1 ? "key coefficient modulo Q, in 40 bytes: one claim, 2 GB"
                         : "key coefficient modulo Q: three claims at once");
        if (!timing && claims == 1)
            for (size_t i = 0; i < blocks * INNER / 8; i++)
                expected = small(add_Q(expected, mul_Q(mul_Q(key[i], w[i % (INNER / 8)]), outer[i / (INNER / 8)])));
        check("the pass over keys modulo Q agrees with a plain sum", same_Q(sum[0], expected));
    }
    free(key);
}

// ---- The integer sums of X3, for weights cut into eight limbs of 32 bits

static void column_sums(void) {
    enum { ROWS = 1 << 14, COLUMNS = CELLS / ROWS };
    V *limbs = random_room(ROWS * 64), *sum = room(COLUMNS * 64);
    for (int i = 0; i < 8 * ROWS; i++) ((u64 *)limbs)[i] >>= 32;
    double start = now();
    for (int j = 0; j < COLUMNS; j += 16) {
        V s[16];
        for (int k = 0; k < 16; k++) s[k] = ZERO;
        for (int i = 0; i < ROWS; i++)
            for (int k = 0; k < 16; k++) s[k] = LO(s[k], limbs[i], SPREAD(cell[i * COLUMNS + j + k]));
        memcpy(sum + j, s, sizeof s);
    }
    rate("column_sums", now() - start, CELLS, "cell: eight limbs");
    u64 expected = 0;
    for (int i = 0; i < ROWS; i++) expected += ((u64 *)limbs)[8 * i + 5] * cell[i * COLUMNS + 77];
    check("the integer sums agree with a plain sum", expected == ((u64 *)sum)[8 * 77 + 5]);
}

// ---- Negacyclic transforms, with one 50-bit prime in each lane

static u64 prime[8];
static V P, P_inverse; // 1/p modulo 2^52
static u64 power(u64 a, u64 e, u64 p) {
    u64 r = 1;
    for (; e; e >>= 1, a = (u128)a * a % p)
        if (e & 1) r = (u128)r * a % p;
    return r;
}
static u64 inverse52(u64 a) {
    u64 x = a;
    for (int i = 0; i < 6; i++) x *= 2 - a * x;
    return x & MASK;
}
INLINE V montgomery(V lo, V hi) {
    return ADD(SUB(hi, HI(ZERO, LO(ZERO, lo, P_inverse), P)), P);
} // (hi 2^52 + lo) / 2^52, for lo < 2^52
INLINE V below_2p(V x) { return _mm512_min_epu64(x, SUB(x, ADD(P, P))); }

static void transform(V *a, int n, const V *w) { // w[2k] is a root times 2^52, and w[2k+1] is that divided by p
    for (int half = n / 2, k = 1; half; half /= 2)
        for (int from = 0; from < n; from += 2 * half, k++)
            for (int i = from; i < from + half; i++) {
                V x = below_2p(a[i]), y = a[i + half];
                V r = ADD(SUB(HI(ZERO, y, w[2 * k]), HI(ZERO, LO(ZERO, y, w[2 * k + 1]), P)), P);
                a[i] = ADD(x, r), a[i + half] = ADD(SUB(x, r), ADD(P, P));
            }
}
static void rings(void) {
    for (u64 p = (1ull << 50) - (1 << 15) + 1, n = 0; n < 8; p -= 1 << 15)
        if (power(2, p - 1, p) == 1 && power(3, p - 1, p) == 1 && power(5, p - 1, p) == 1) prime[n++] = p;
    P = _mm512_loadu_si512(prime);
    for (int l = 0; l < 8; l++) ((u64 *)&P_inverse)[l] = inverse52(prime[l]);
    for (int bits = 8; bits <= 14; bits += bits == 8 ? 4 : 2) {
        int n = 1 << bits, count = (1 << 24) / n, batch = bits == 8 ? 16 : 1; // short elements are summed in registers
        u64 *w = room(n * 128), root[8], *all = room(batch * n * 64), *a = all,
            *key = random_room((size_t)count * n * 40), shift[5][8];
        V *lo = room(n * 64), *hi = room(n * 64), *b = random_room(batch * n * 64);
        for (int l = 0; l < 8; l++) {
            u64 p = prime[l], g = 2;
            while (power(root[l] = power(g, (p - 1) / (2 * n), p), n, p) == 1) g++;
            for (int k = 1; k < n; k++) {
                int e = 0;
                for (int i = 0; i < bits; i++) e |= (k >> i & 1) << (bits - 1 - i);
                w[16 * k + l] = ((u128)power(root[l], e, p) << 52) % p;
                w[16 * k + 8 + l] = w[16 * k + l] * inverse52(p) & MASK;
            }
            for (int i = 0; i < 5; i++) shift[i][l] = power(2, 52 * (i + 1), p);
        }
        for (size_t i = 0; i < (size_t)count * n * 5; i++) key[i] >>= 14;
        for (int i = 0; i < batch * n; i++) b[i] = _mm512_srli_epi64(b[i], 14);
        double t[3] = {0};
        for (int e = 0; e < count; e++) {
            const u64 *k = key + (size_t)e * n * 5;
            a = all + e % batch * n * 8;
            double t0 = now();
            for (int i = 0; i < n; i++) { // five limbs to eight residues
                V l = ZERO, h = ZERO;
                for (int j = 0; j < 5; j++) {
                    V s = _mm512_loadu_si512(shift[j]), x = SPREAD(k[5 * i + j]);
                    l = LO(l, x, s), h = HI(h, x, s);
                }
                ((V *)a)[i] = montgomery(l, ADD(h, _mm512_srli_epi64(l, 52)));
            }
            double t1 = now();
            transform((V *)a, n, (V *)w);
            double t2 = now();
            for (int i = 0; i < n && (e + 1) % batch == 0; i++) {
                V l = lo[i], h = hi[i];
                for (int j = i; j < batch * n; j += n) l = LO(l, ((V *)all)[j], b[j]), h = HI(h, ((V *)all)[j], b[j]);
                lo[i] = l, hi[i] = h;
            }
            t[0] += t1 - t0, t[1] += t2 - t1, t[2] += now() - t2;
        }
        char name[3][32];
        const char *stem[3] = {"residues", "transform", "pointwise"};
        for (int i = 0; i < 3; i++) {
            sprintf(name[i], "%s_%d", stem[i], n);
            rate(name[i], t[i], (double)count * n, "coefficient, for eight primes");
        }
        // Output 0 of the transform is the value at the root itself.
        u64 p = prime[3], value = 0, *k = key + (size_t)(count - 1) * n * 5;
        for (int i = n - 1; i >= 0; i--) {
            u64 c = 0;
            for (int j = 4; j >= 0; j--) c = (((u128)c << 52) + k[5 * i + j]) % p;
            value = ((u128)value * root[3] + c) % p;
        }
        check("the transform gives the value at the root", a[3] % p == value);
        free(key);
    }
}

int main(int argc, char **argv) {
    timing = argc > 1;
    cell = random_room(CELLS * 2);
    q_inverse = -inverse52(q) & MASK;
    Q_inverse = -inverse52(Q[0]) & MASK;
    // R = 2^10 2^250 = -1024 * 2493 modulo Q.
    unit = carry_Q((Q8){{SPREAD(2493 - 1024 * 2493), ZERO, ZERO, ZERO, SPREAD(Q[4])}});
    rounds_E();
    keys_E();
    rounds_Q();
    keys_Q();
    column_sums();
    rings();
    return failed && !timing; // the timed runs skip the plain sums
}
