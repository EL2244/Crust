// The encryption of Section 11: Gen, Enc, Eval (unpack, expand, scan, fold, shrink) and Dec, for a = 16 + 12 + 6
// variables. usage: eval COLUMNS ROWS [SHRINKS] [PATTERN] [FAULT] [SEED]
// The trace is zero outside its first COLUMNS columns and ROWS rows; 65536 4096 is the full size. PATTERN 0 draws
// random entries, and 1 repeats one entry of the largest weight. FAULT 1 flips one bit on the server's side only.
// SHRINKS repeats the last step with fresh keys. All randomness comes from a test generator with this SEED. Times go to
// standard error.
#include <omp.h>
#include <stdio.h>
#include <time.h>
#include "ring.h"

enum { LO = 16, MID = 12, HI = 6, VARS = LO + MID + HI, SECRET_VARS = 3, OPEN = VARS - SECRET_VARS };
enum {
    TOP = 100,
    DROP = 7,
    SCAN = 46
}; // bits: the first modulus, the low bits left out of the upload, the modulus of the scan
enum { MID_STEP = 4, MID_RANK = NX / MID_STEP, MID_BITS = 18 };
enum {
    RANK = 6,
    LAST_BITS = 14,
    LAST_DIGITS = 6,
    A_BITS = 9,
    B_BITS = 3,
    CT_BYTES = (NZ * (RANK * A_BITS + B_BITS) + 7) / 8
};
static const double SIGMA = 3.2, LAST_SIGMA = 1.1;

// A switch takes polynomials c of 'bits' bits, with 'guard' of them below the unit, to a ciphertext modulo 2^out. Keys
// live modulo 2^(out + extra).
typedef struct {
    int bits, guard, digits;
} input;
typedef struct {
    int out, extra;
    input in[2];
} stage;
static const stage UNPACK[3] = {{TOP, 56, {{TOP - 2, 0, 2}}}, {TOP, 56, {{TOP, 0, 2}}}, {TOP, 56, {{TOP, 0, 2}}}};
static const stage LEVEL[4] = {{85, 51, {{87, 2, 2}, {94, 9, 2}}},
                               {72, 84, {{74, 2, 1}, {81, 9, 1}}},
                               {59, 72, {{61, 2, 1}, {68, 9, 1}}},
                               {SCAN, 59, {{48, 2, 1}, {55, 9, 1}}}};
static const stage RELIN = {MID_BITS, 12, {{20, 2, 3}, {27, 9, 4}}};

typedef struct {
    poly a, b;
} ct; // the phase is b - a s
typedef struct {
    freq *a, *b;
    int n;
} ct_hat;
typedef struct {
    freq *a, *b;
} key;
typedef struct {
    poly s;
    freq hat;
} secret;

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static double uniform(rng *r) { return ((rnd(r) >> 11) + 0.5) / 9007199254740992.0; }
static int gauss(rng *r, double sigma) {
    double u = uniform(r), v = uniform(r);
    return nearbyint(sigma * sqrt(-2 * log(u)) * cos(2 * M_PI * v));
}
static i128 random_bits(rng *r, int bits) {
    unsigned __int128 high = rnd(r), low = rnd(r);
    return center(high << 64 | low, bits);
}
static int bit(gf x, int k) { return x.w[k / 64] >> k % 64 & 1; }
#define EACH                     \
    for (int j = 0; j < NX; j++) \
        for (int k = 0; k < NZ; k++)

// out = x y modulo 2^bits, for a short y given by its transform
static void times_short(poly *out, const poly *x, const freq *y, int bits) {
    int n = limbs(bits);
    freq f[n], s[n];
    memset(s, 0, sizeof s);
    forward_limbs(f, x, n);
    limbs_mac(s, f, n, y, 1, 0, bits);
    backward_limbs(out, s, n, 0, bits);
}

// A ternary secret, supported on the powers of X^step
static secret *new_secret(rng *r, int step) {
    secret *s = alloc(sizeof *s);
    EACH s->s.c[j][k] = j % step ? 0 : (int)(rnd(r) % 3) - 1;
    forward_limbs(&s->hat, &s->s, 1);
    return s;
}

static void encrypt(ct *c, const poly *scaled_message, const secret *s, int bits, rng *r) {
    EACH c->a.c[j][k] = random_bits(r, bits);
    times_short(&c->b, &c->a, &s->hat, bits);
    EACH c->b.c[j][k] = center(c->b.c[j][k] + gauss(r, SIGMA) + scaled_message->c[j][k], bits);
}

static int digit_bits(input in) { return (in.bits + in.digits - 1) / in.digits; }
static long key_bits(stage st, input in) { return (long)in.digits * DIM * (st.out + st.extra); }

// Digit i of the key encrypts u 2^(extra - guard + i digit_bits) under s. The numbers are built limb by limb.
static key new_key(const poly *u, const secret *s, stage st, input in, rng *r) {
    int n = limbs(st.out + st.extra), top = st.out + st.extra - LIMB * (n - 1);
    key K = {alloc(sizeof(freq) * n * in.digits), alloc(sizeof(freq) * n * in.digits)};
    poly *a = alloc(3 * sizeof *a), *b = a + 1, *carry = a + 2;
    for (int i = 0; i < in.digits; i++) {
        int shift = st.extra - in.guard + i * digit_bits(in);
        assert(shift >= 0);
        EACH carry->c[j][k] = gauss(r, SIGMA);
        for (int l = 0; l < n; l++) {
            int width = l < n - 1 ? LIMB : top;
            EACH a->c[j][k] = random_bits(r, width);
            forward_limbs(&K.a[i * n + l], a, 1);
            freq t = {};
            freq_mac(&t, &K.a[i * n + l], &s->hat);
            backward_limbs(b, &t, 1, 0, 64);
            EACH {
                i128 v = b->c[j][k] + carry->c[j][k] + (l == shift / LIMB ? u->c[j][k] * ((i128)1 << shift % LIMB) : 0);
                b->c[j][k] = center(v, width), carry->c[j][k] = (v - b->c[j][k]) >> LIMB;
            }
            forward_limbs(&K.b[i * n + l], b, 1);
        }
    }
    free(a);
    return K;
}
static void free_key(key K) { free(K.a), free(K.b); }

// out = (0, c0) + the switches of the c[i], which it destroys
static void key_switch(ct *out, const poly *c0, poly *c, const key *K, const input *in, int count, stage st) {
    int n = limbs(st.out + st.extra), most = n + limbs(TOP);
    freq sa[most], sb[most], f[limbs(TOP)];
    poly d;
    memset(sa, 0, sizeof sa), memset(sb, 0, sizeof sb);
    for (int t = 0; t < count; t++)
        for (int i = 0; i < in[t].digits; i++) {
            int m = limbs(digit_bits(in[t]));
            take_digit(&d, &c[t], digit_bits(in[t]), i == in[t].digits - 1);
            forward_limbs(f, &d, m);
            limbs_mac(sa, f, m, &K[t].a[i * n], n, st.extra, st.out);
            limbs_mac(sb, f, m, &K[t].b[i * n], n, st.extra, st.out);
        }
    backward_limbs(&out->a, sa, n, st.extra, st.out);
    backward_limbs(&d, sb, n, st.extra, st.out);
    EACH out->b.c[j][k] = center(c0->c[j][k] + d.c[j][k], st.out);
}

// The keys that take (1, s, s^2) to the next secret
static void product_keys(key K[2], const secret *s, const secret *next, stage st, rng *r) {
    poly *u = alloc(sizeof *u);
    EACH u->c[j][k] = -s->s.c[j][k];
    K[0] = new_key(u, next, st, st.in[0], r);
    times_short(u, &s->s, &s->hat, LIMB);
    K[1] = new_key(u, next, st, st.in[1], r);
    free(u);
}

static ct_hat transform(const ct *c, int bits) {
    int n = limbs(bits);
    ct_hat h = {alloc(sizeof(freq) * n), alloc(sizeof(freq) * n), n};
    forward_limbs(h.a, &c->a, n), forward_limbs(h.b, &c->b, n);
    return h;
}

// The product of two ciphertexts modulo 2^bits, scaled by 2 / 2^bits and switched to the next secret and modulus
static void multiply(ct *out, ct_hat x, ct_hat y, int bits, const key K[2], stage st) {
    int n = 2 * x.n - 1, shift = 2 * bits - 1 - st.out;
    freq s[n];
    poly c0, c[2];
    memset(s, 0, sizeof s);
    limbs_mac(s, x.b, x.n, y.b, y.n, shift, st.out);
    backward_limbs(&c0, s, n, shift, st.out);
    memset(s, 0, sizeof s);
    limbs_mac(s, x.a, x.n, y.b, y.n, shift - st.in[0].guard, st.in[0].bits);
    limbs_mac(s, x.b, x.n, y.a, y.n, shift - st.in[0].guard, st.in[0].bits);
    backward_limbs(&c[0], s, n, shift - st.in[0].guard, st.in[0].bits);
    memset(s, 0, sizeof s);
    limbs_mac(s, x.a, x.n, y.a, y.n, shift - st.in[1].guard, st.in[1].bits);
    backward_limbs(&c[1], s, n, shift - st.in[1].guard, st.in[1].bits);
    key_switch(out, &c0, c, K, st.in, 2, st);
}

// log2 of the deviation of the noise, and the message at X^j
static double noise_of(const poly *phase, int bits) {
    double sum = 0;
    EACH sum += pow((double)center(phase->c[j][k], bits - 1), 2);
    return log2(sum / DIM) / 2;
}
static gf message_of(const poly *phase, int bits, int j) {
    gf m = {};
    for (int k = 0; k < NZ; k++)
        if (phase->c[j][k] != center(phase->c[j][k], bits - 1)) m.w[(k + 1) / 64] |= 1ULL << (k + 1) % 64;
    return m;
}
static void phase_of(poly *p, const ct *c, const secret *s, int bits) {
    times_short(p, &c->a, &s->hat, bits);
    EACH p->c[j][k] = center(c->b.c[j][k] - p->c[j][k], bits);
}
static double noise(const ct *c, const secret *s, int bits) {
    poly p;
    phase_of(&p, c, s, bits);
    return noise_of(&p, bits);
}

// ---- keys ----

static const int GALOIS[3][4] = {{1, 33, 65, 97}, {1, 9, 17, 25}, {1, 3, 5, 7}};
typedef struct {
    secret *s[8]; // s[0] encrypts the point, s[3] the unpacked coordinates, s[7] the selectors
    key unpack[3][4], level[4][2];
    ct hidden; // the sum of eq(z'', j) X^(-8 j), under s[3]
} long_keys;
typedef int32_t small[NZ];
typedef struct {
    secret *mid;
    key relin[2];
    small s[RANK], a[MID_RANK][LAST_DIGITS][RANK], b[MID_RANK][LAST_DIGITS];
} short_keys;

static void gen_long(long_keys *K, const gf *z, rng *r) {
    for (int i = 0; i < 8; i++) K->s[i] = new_secret(r, 1);
    poly *u = alloc(sizeof *u);
    for (int t = 0; t < 3; t++)
        for (int g = 0; g < 4; g++) {
            automorphism(u, &K->s[t]->s, GALOIS[t][g], NX); // X^64 = -1
            K->unpack[t][g] = new_key(u, K->s[t + 1], UNPACK[t], UNPACK[t].in[0], r);
        }
    for (int t = 0; t < 4; t++) product_keys(K->level[t], K->s[3 + t], K->s[4 + t], LEVEL[t], r);
    gf e[1 << SECRET_VARS];
    gf_eq_table(e, z + OPEN, SECRET_VARS);
    memset(u, 0, sizeof *u);
    for (int i = 0; i < 1 << SECRET_VARS; i++)
        for (int k = 0; k < NZ; k++)
            u->c[(NX - (i << (HI - SECRET_VARS))) % NX][k] = (i128)bit(e[i], k + 1) << (TOP - 1);
    encrypt(&K->hidden, u, K->s[3], TOP, r);
    free(u);
}

// out += x y in Z[zeta_149]
static void small_mac(int64_t out[NZ], const small x, const small y) {
    int64_t t[2 * 149] = {};
    for (int i = 0; i < NZ; i++)
        if (x[i])
            for (int k = 0; k < NZ; k++) t[i + k + 2] += (int64_t)x[i] * y[k];
    for (int k = 0; k < NZ; k++) out[k] += t[k + 1] + t[k + 150] - t[149];
}

static void gen_short(short_keys *K, const secret *from, rng *r) {
    K->mid = new_secret(r, MID_STEP);
    product_keys(K->relin, from, K->mid, RELIN, r);
    for (int i = 0; i < RANK; i++)
        for (int k = 0; k < NZ; k++) K->s[i][k] = gauss(r, LAST_SIGMA);
    for (int i = 0; i < MID_RANK; i++)
        for (int g = 0; g < LAST_DIGITS; g++) {
            int64_t b[NZ] = {};
            for (int t = 0; t < RANK; t++) {
                for (int k = 0; k < NZ; k++) K->a[i][g][t][k] = random_bits(r, LAST_BITS);
                small_mac(b, K->s[t], K->a[i][g][t]);
            }
            for (int k = 0; k < NZ; k++)
                K->b[i][g][k] = center(b[k] + gauss(r, LAST_SIGMA) -
                                           K->mid->s.c[MID_STEP * i][k] * (1 << (LAST_BITS - 2 * (LAST_DIGITS - g))),
                                       LAST_BITS);
        }
}
static void free_short(short_keys *K) { free(K->mid), free_key(K->relin[0]), free_key(K->relin[1]); }

static long all_key_bits(void) {
    long bits = (long)DIM * TOP + MID_RANK * LAST_DIGITS * NZ * LAST_BITS;
    for (int t = 0; t < 3; t++) bits += 4 * key_bits(UNPACK[t], UNPACK[t].in[0]);
    for (int t = 0; t < 4; t++) bits += key_bits(LEVEL[t], LEVEL[t].in[0]) + key_bits(LEVEL[t], LEVEL[t].in[1]);
    return bits + key_bits(RELIN, RELIN.in[0]) + key_bits(RELIN, RELIN.in[1]);
}

// ---- Enc, and the expansion ----

// Coordinate i sits at X^i. Of b, only those coefficients are sent, without their low bits.
static void enc(ct *rho, const gf *z, const long_keys *K, rng *r) {
    poly m = {};
    for (int i = 0; i < OPEN; i++)
        for (int k = 0; k < NZ; k++) m.c[i][k] = (i128)bit(z[i], k + 1) << (TOP - 7);
    encrypt(rho, &m, K->s[0], TOP - 2, r);
    EACH rho->b.c[j][k] = j < OPEN ? center(shift_round(rho->b.c[j][k], DROP) * (1 << DROP), TOP - 2) : 0;
}

// Step t keeps four times the terms X^(e + i) with 4^(t+1) dividing i, moved to X^i
static void unpack(ct *out, const ct *c, const long_keys *K, int t, int index) {
    if (t == 3) {
        out[index] = *c;
        return;
    }
    ct *next = alloc(sizeof *next);
    poly *w = alloc(6 * sizeof *w), *sum = w + 4, *b = w + 5;
    const input in[4] = {UNPACK[t].in[0], UNPACK[t].in[0], UNPACK[t].in[0], UNPACK[t].in[0]};
    for (int d = 0; d < 4; d++) {
        int e = d << 2 * t;
        if (index + e >= OPEN) break;
        memset(sum, 0, sizeof *sum);
        for (int g = 0; g < 4; g++) {
            automorphism(&w[g], &c->a, GALOIS[t][g], -e * GALOIS[t][g]);
            automorphism(b, &c->b, GALOIS[t][g], -e * GALOIS[t][g]);
            EACH sum->c[j][k] += b->c[j][k];
        }
        key_switch(next, sum, w, K->unpack[t], in, 4, UNPACK[t]);
        unpack(out, next, K, t + 1, index + e);
    }
    free(next), free(w);
}

typedef struct {
    ct *c;
    int n;
} table;

static void one_plus(ct *out, const ct *z) {
    out->a = z->a;
    EACH out->b.c[j][k] = center(z->b.c[j][k] + (j ? 0 : (i128)1 << (TOP - 1)), TOP);
}
static table plain_factor(const ct *z) { // (1 + z, z)
    table t = {alloc(2 * sizeof(ct)), 2};
    one_plus(&t.c[0], z), t.c[1] = *z;
    return t;
}
static table packing_factor(const ct *z, int e) { // 1 + z + z X^-e
    table t = {alloc(sizeof(ct)), 1};
    poly a, b;
    one_plus(t.c, z);
    automorphism(&a, &z->a, 1, -e), automorphism(&b, &z->b, 1, -e);
    EACH t.c->a.c[j][k] = center(t.c->a.c[j][k] + a.c[j][k], TOP),
         t.c->b.c[j][k] = center(t.c->b.c[j][k] + b.c[j][k], TOP);
    return t;
}

static double product_time[4];
static long product_count[4];

// Multiplies out sixteen factors in four levels, and returns the transforms of the first 'want' products. The first of
// them is also left in 'sample'.
static ct_hat *expand(table t[16], long want, const long_keys *K, const char *name, ct *sample) {
    ct_hat *result = alloc(want * sizeof *result);
    printf("%s: log2 noise/modulus %.1f/%d", name, noise(t[15].c, K->s[3], TOP), TOP);
    for (int level = 0, bits = TOP, n = 16; level < 4; bits = LEVEL[level++].out, n /= 2)
        for (int p = 0; p < n / 2; p++) {
            table x = t[2 * p], y = t[2 * p + 1];
            ct_hat *h = alloc((x.n + y.n) * sizeof *h);
            long count = level < 3 ? x.n * y.n : want;
            table o = {level < 3 ? alloc(count * sizeof(ct)) : sample, count};
            double time = 0;
#pragma omp parallel reduction(+ : time)
            {
                double t0 = now();
                ct *last = alloc(sizeof *last);
#pragma omp for schedule(dynamic)
                for (int i = 0; i < x.n + y.n; i++) h[i] = transform(i < x.n ? &x.c[i] : &y.c[i - x.n], bits);
                time += now() - t0;
#pragma omp barrier
#pragma omp for schedule(dynamic) nowait
                for (long i = 0; i < count; i++) {
                    t0 = now();
                    ct *c = level < 3 || i == 0 ? &o.c[i] : last;
                    multiply(c, h[i % x.n], h[x.n + i / x.n], bits, K->level[level], LEVEL[level]);
                    if (level == 3) {
                        real_poly a, b;
                        EACH a.c[j][k] = (int64_t)c->a.c[j][k], b.c[j][k] = (int64_t)c->b.c[j][k];
                        result[i] = (ct_hat){alloc(sizeof(freq)), alloc(sizeof(freq)), 1};
                        forward(result[i].a, &a), forward(result[i].b, &b);
                    }
                    time += now() - t0;
                }
                free(last);
            }
            product_time[level] += time, product_count[level] += count;
            for (int i = 0; i < x.n + y.n; i++) free(h[i].a), free(h[i].b);
            free(h), free(x.c), free(y.c);
            t[p] = o;
            if (p == n / 2 - 1) printf(", %.1f/%d", noise(o.c, K->s[4 + level], LEVEL[level].out), LEVEL[level].out);
        }
    printf("\n");
    return result;
}

// ---- the trace ----

static int pattern;
static uint64_t trace_seed;

static inline uint64_t reverse64(uint64_t x) {
    x = __builtin_bswap64(x);
    x = (x & 0x0F0F0F0F0F0F0F0FULL) << 4 | (x >> 4 & 0x0F0F0F0F0F0F0F0FULL);
    x = (x & 0x3333333333333333ULL) << 2 | (x >> 2 & 0x3333333333333333ULL);
    return (x & 0x5555555555555555ULL) << 1 | (x >> 1 & 0x5555555555555555ULL);
}

static void trace_entries(gf e[NX], long row, long column) {
    rng r = {trace_seed + ((row << LO | column) << 20)};
    for (int j = 0; j < NX; j++) e[j] = pattern ? (gf){{~1ULL, (1 << 11) - 1, 0}} : gf_random(&r);
}

// The transform of a short lift of 64 entries: the lighter of the two 149-bit strings of each, with a random sign on
// every bit
static void plaintext(freq *f, const gf e[NX], rng *r) {
    half_table sum, diff;
    double c0[NX];
    const __m512d plus = _mm512_set1_pd(1), minus = _mm512_set1_pd(-1);
    for (int j = 0; j < NX; j++) {
        gf x = e[j];
        int heavy = __builtin_popcountll(x.w[0]) + __builtin_popcountll(x.w[1]) + __builtin_popcountll(x.w[2]) > HALF;
        uint64_t flip = -(uint64_t)heavy, w0 = x.w[0] ^ flip, w1 = x.w[1] ^ flip, w2 = (x.w[2] ^ flip) & GF_TOP;
        unsigned __int128 up = ((unsigned __int128)w1 << 64 | w0) >> 1;                        // bit k - 1 is zeta^k
        unsigned __int128 down = (unsigned __int128)reverse64(w1) << 21 | reverse64(w2) >> 43; // bit k - 1 is zeta^-k
        uint64_t s0 = rnd(r), s1 = rnd(r), s2 = rnd(r);
        unsigned __int128 su = (unsigned __int128)s2 << 64 | s0, sd = (unsigned __int128)(s2 >> 16) << 64 | s1;
        c0[j] = heavy ? (s2 >> 63 ? 1 : -1) : 0;
        for (int v = 0; v < NV; v++) {
            __m512d p = _mm512_maskz_mov_pd(up >> 8 * v, _mm512_mask_blend_pd(su >> 8 * v, plus, minus));
            __m512d m = _mm512_maskz_mov_pd(down >> 8 * v, _mm512_mask_blend_pd(sd >> 8 * v, plus, minus));
            _mm512_storeu_pd(&sum.c[j][8 * v], p + m), _mm512_storeu_pd(&diff.c[j][8 * v], p - m);
        }
    }
    forward_folded(f, &sum, &diff, c0);
}

static void reduce(real_poly *u, double scale) {
    const double q = ldexp(1, SCAN);
    EACH {
        double x = u->c[j][k] * scale;
        u->c[j][k] = nearbyint(x - q * nearbyint(x / q));
    }
}
static void to_poly(poly *p, const real_poly *u) { EACH p->c[j][k] = center((int64_t)u->c[j][k], SCAN); }

// ---- shrink, and Dec ----

static void put(uint8_t *out, int *at, unsigned v, int bits) {
    for (int i = 0; i < bits; i++, ++*at) out[*at / 8] |= (v >> i & 1) << *at % 8;
}
static int get(const uint8_t *in, int *at, int bits) {
    int v = 0;
    for (int i = 0; i < bits; i++, ++*at) v |= (in[*at / 8] >> *at % 8 & 1) << i;
    return v;
}

// From (c0, c1, c2) to the bytes of c. The second half before its rounding goes to 'exact_b', for the measurements.
static void shrink(uint8_t out[CT_BYTES], int64_t exact_b[NZ], const poly c[3], const short_keys *K, ct *mid) {
    poly c0, w[2];
    EACH {
        c0.c[j][k] = shift_round(c[0].c[j][k], SCAN - RELIN.out);
        for (int i = 0; i < 2; i++)
            w[i].c[j][k] = center(shift_round(c[i + 1].c[j][k], SCAN - RELIN.in[i].bits), RELIN.in[i].bits);
    }
    key_switch(mid, &c0, w, K->relin, RELIN.in, 2, RELIN);
    int64_t a[RANK][NZ] = {}, *b = exact_b;
    for (int k = 0; k < NZ; k++) b[k] = shift_round(mid->b.c[0][k], MID_BITS - LAST_BITS);
    for (int i = 0; i < MID_RANK; i++) {
        small x, d; // the constant coefficient of a s is the sum of x_i s_i
        for (int k = 0; k < NZ; k++)
            x[k] = shift_round(i ? -mid->a.c[NX - MID_STEP * i][k] : mid->a.c[0][k], MID_BITS - 2 * LAST_DIGITS);
        for (int g = 0; g < LAST_DIGITS; g++) {
            for (int k = 0; k < NZ; k++) d[k] = center(x[k], 2), x[k] = (x[k] - d[k]) >> 2;
            for (int t = 0; t < RANK; t++) small_mac(a[t], d, K->a[i][g][t]);
            small_mac(b, d, K->b[i][g]);
        }
    }
    int at = 0;
    memset(out, 0, CT_BYTES);
    for (int t = 0; t < RANK; t++)
        for (int k = 0; k < NZ; k++) put(out, &at, shift_round(a[t][k], LAST_BITS - A_BITS), A_BITS);
    for (int k = 0; k < NZ; k++) put(out, &at, shift_round(b[k], LAST_BITS - B_BITS), B_BITS);
}

static double fraction(double x) { return x - nearbyint(x); }

// All 148 coefficients share one error, that of zeta^0. Dec estimates it and takes it off before rounding. 'as'
// receives a s.
static gf dec(const uint8_t in[CT_BYTES], const short_keys *K, int64_t as[NZ]) {
    int at = 0;
    small a;
    memset(as, 0, NZ * sizeof *as);
    for (int t = 0; t < RANK; t++) {
        for (int k = 0; k < NZ; k++) a[k] = get(in, &at, A_BITS);
        small_mac(as, K->s[t], a);
    }
    double phase[NZ], x = 0, y = 0;
    for (int k = 0; k < NZ; k++) {
        phase[k] = ldexp(get(in, &at, B_BITS), -B_BITS) - ldexp(as[k], -A_BITS);
        x += cos(4 * M_PI * phase[k]), y += sin(4 * M_PI * phase[k]);
    }
    double shared = atan2(y, x) / (4 * M_PI);
    gf m = {};
    for (int k = 0; k < NZ; k++)
        if (fabs(fraction(phase[k] - shared)) > 0.25) m.w[(k + 1) / 64] |= 1ULL << (k + 1) % 64;
    return m;
}

// log2 of the failure probability if the errors before the last rounding are independent Gaussians of this deviation
static double failure(double sigma) {
    double h = ldexp(1, -B_BITS - 1), s = sqrt(sigma * sigma + (sigma * sigma + h * h / 3) / NZ), p = 0;
    for (int i = 0; i < 1000; i++) p += erfc((0.25 - h * ((2 * i + 1) / 1000.0 - 1)) / s / M_SQRT2) / 1000;
    return log2(NZ * p + erfc(0.25 / s / M_SQRT2));
}

int main(int argc, char **argv) {
    assert(argc > 2);
    long columns = atol(argv[1]), rows = atol(argv[2]);
    int shrinks = argc > 3 ? atoi(argv[3]) : 1, fault = argc > 5 && atoi(argv[5]);
    pattern = argc > 4 && atoi(argv[4]);
    rng r = {argc > 6 ? atoll(argv[6]) : 1};
    assert(columns >= 1 && columns <= 1 << LO && rows >= 1 && rows <= 1 << MID);
    ring_init();
    trace_seed = rnd(&r);
    printf("columns %ld rows %ld pattern %d fault %d\n", columns, rows, pattern, fault);
    printf("bytes: keys %ld, point %d, ciphertext %d\n", (all_key_bits() + 7) / 8,
           (OPEN * NZ * (TOP - 2 - DROP) + 7) / 8, CT_BYTES);
    printf("log2 of the largest modulus under each secret: %d", TOP - 2);
    for (int t = 0; t < 7; t++)
        printf(" %d", t < 3 ? UNPACK[t].out + UNPACK[t].extra : LEVEL[t - 3].out + LEVEL[t - 3].extra);
    printf(" %d %d\n", RELIN.out + RELIN.extra, LAST_BITS);

    gf z[VARS];
    for (int i = 0; i < VARS; i++) z[i] = gf_random(&r);
    long_keys *K = alloc(sizeof *K);
    double t0 = now();
    gen_long(K, z, &r);
    double time_gen = now() - t0;
    ct *rho = alloc(sizeof *rho), *zc = alloc(OPEN * sizeof *zc), *sample = alloc(2 * sizeof *sample);
    enc(rho, z, K, &r);
    t0 = now();
    unpack(zc, rho, K, 0, 0);
    double time_unpack = now() - t0;

    table t[16];
    for (int i = 0; i < LO; i++) t[i] = plain_factor(&zc[i]);
    ct_hat *col = expand(t, columns, K, "column selectors", &sample[0]);
    for (int i = 0; i < MID; i++) t[i] = plain_factor(&zc[LO + i]);
    for (int i = 0; i < HI - SECRET_VARS; i++) t[MID + i] = packing_factor(&zc[LO + MID + i], 1 << i);
    t[15] = (table){alloc(sizeof(ct)), 1}, *t[15].c = K->hidden;
    ct_hat *row = expand(t, rows, K, "row selectors", &sample[1]);

    gf *eq_lo = alloc(sizeof(gf) << LO), eq_mid[1 << MID], eq_hi[NX], value = {};
    gf_eq_table(eq_lo, z, LO), gf_eq_table(eq_mid, z + LO, MID), gf_eq_table(eq_hi, z + LO + MID, HI);
    poly *p = alloc(4 * sizeof *p), *c = p + 1;
    int selectors_right = 1;
    phase_of(p, &sample[0], K->s[7], SCAN);
    for (int j = 0; j < NX; j++) selectors_right &= gf_eq(message_of(p, SCAN, j), j ? (gf){} : eq_lo[0]);
    phase_of(p, &sample[1], K->s[7], SCAN);
    for (int j = 0; j < NX; j++)
        selectors_right &= gf_eq(message_of(p, SCAN, (NX - j) % NX), gf_mul(eq_mid[0], eq_hi[j]));
    printf("first selectors decrypt correctly: %d\n", selectors_right);

    enum { BLOCK = 4 };
    freq *fold = alloc(3 * sizeof *fold);
    memset(fold, 0, 3 * sizeof *fold);
    double time_plain = 0, time_scan = 0, time_fold = 0, scan_noise = 0;
#pragma omp parallel reduction(+ : time_plain, time_scan, time_fold)
    {
        freq *acc = alloc((2 * BLOCK + 4) * sizeof *acc), *f = acc + 2 * BLOCK, *mine = f + 1;
        real_poly *u = alloc(2 * sizeof *u);
        gf part = {};
        memset(mine, 0, 3 * sizeof *mine);
#pragma omp for schedule(dynamic) nowait
        for (long r0 = 0; r0 < rows; r0 += BLOCK) {
            int n = rows - r0 < BLOCK ? rows - r0 : BLOCK;
            rng signs = {trace_seed ^ ~(uint64_t)r0 << 40};
            gf_wide clear[BLOCK][NX];
            gf e[NX];
            memset(acc, 0, 2 * BLOCK * sizeof *acc), memset(clear, 0, sizeof clear);
            for (long w = 0; w < columns; w++)
                for (int i = 0; i < n; i++) {
                    trace_entries(e, r0 + i, w);
                    for (int j = 0; j < NX; j++) gf_mac(&clear[i][j], e[j], eq_lo[w]);
                    if (fault && r0 + i == rows - 1 && w == columns - 1) e[37].w[1] ^= 1 << 5;
                    double a = now();
                    plaintext(f, e, &signs);
                    double b = now();
                    freq_mac(&acc[2 * i], f, col[w].a), freq_mac(&acc[2 * i + 1], f, col[w].b);
                    time_plain += b - a, time_scan += now() - b;
                }
            for (int i = 0; i < n; i++) {
                gf_wide s;
                gf_wide_zero(&s);
                for (int j = 0; j < NX; j++) gf_mac(&s, gf_reduce(&clear[i][j]), eq_hi[j]);
                part = gf_add(part, gf_mul(gf_reduce(&s), eq_mid[r0 + i]));
                double a = now();
                freq *fa = &acc[2 * i], *fb = fa + 1;
                backward(&u[0], fa), backward(&u[1], fb);
                reduce(&u[0], 1), reduce(&u[1], 1);
                forward(fa, &u[0]), forward(fb, &u[1]);
                ct_hat y = row[r0 + i];
                freq_mac(&mine[0], fb, y.b), freq_mac(&mine[1], fa, y.b), freq_mac(&mine[1], fb, y.a),
                    freq_mac(&mine[2], fa, y.a);
                time_fold += now() - a;
                if (r0 + i == 0) {
                    to_poly(&sample[0].a, &u[0]), to_poly(&sample[0].b, &u[1]);
                    scan_noise = noise(&sample[0], K->s[7], SCAN);
                }
            }
        }
#pragma omp critical
        {
            for (int i = 0; i < 3; i++) freq_axpy(&fold[i], 1, &mine[i]);
            value = gf_add(value, part);
        }
        free(acc), free(u);
    }
    for (int i = 0; i < 3; i++) {
        real_poly u;
        backward(&u, &fold[i]);
        reduce(&u, ldexp(1, 1 - SCAN));
        to_poly(&c[i], &u);
    }
    sample[0].a = c[2], sample[0].b = c[1];
    phase_of(&sample[1].a, &sample[0], K->s[7], SCAN); // c0 - (c1 - c2 s) s
    sample[1].b = c[0];
    printf("scan: log2 noise/modulus %.1f/%d; fold: %.1f/%d\n", scan_noise, SCAN, noise(&sample[1], K->s[7], SCAN),
           SCAN);

    int right = 0;
    double square = 0, fourth = 0, largest = 0, shared_square = 0, mid_noise = 0, time_shrink = 0;
#pragma omp parallel for schedule(dynamic) reduction(+ : right, square, fourth, shared_square, mid_noise, time_shrink) \
    reduction(max : largest)
    for (int i = 0; i < shrinks; i++) {
        rng q = {r.s + ((uint64_t)(i + 1) << 40)};
        short_keys *S = alloc(sizeof *S);
        ct *mid = alloc(sizeof *mid);
        uint8_t bytes[CT_BYTES];
        int64_t b[NZ], as[NZ];
        gen_short(S, K->s[7], &q);
        double a = now();
        shrink(bytes, b, c, S, mid);
        time_shrink += now() - a;
        gf m = dec(bytes, S, as);
        right += gf_eq(m, value);
        double e[NZ], mean = 0, s2 = 0;
        for (int k = 0; k < NZ; k++)
            mean += (e[k] = fraction(ldexp(b[k], -LAST_BITS) - ldexp(as[k], -A_BITS) - 0.5 * bit(m, k + 1))) / NZ;
        for (int k = 0; k < NZ; k++) s2 += pow(e[k] - mean, 2) / (NZ - 1), fourth += pow(e[k] - mean, 4) / NZ;
        square += s2, shared_square += mean * mean, largest = fmax(largest, s2),
                                                    mid_noise += noise(mid, S->mid, MID_BITS);
        free_short(S), free(S), free(mid);
    }
    double sigma = sqrt(square / shrinks);
    printf("after the switch to rank %d: log2 noise/modulus %.1f/%d\n", MID_RANK, mid_noise / shrinks, MID_BITS);
    printf("Dec(c) = f(z) in %d of %d shrinks\n", right, shrinks);
    printf(
        "error before the last rounding, as a share of the modulus: deviation %.4f, kurtosis %.2f, largest in one shrink %.4f, shared part %.4f\n",
        sigma, fourth / shrinks / pow(sigma, 4), sqrt(largest), sqrt(shared_square / shrinks));
    printf("log2 failure probability for Gaussian errors: %.0f at the deviation, %.0f at the largest\n", failure(sigma),
           failure(sqrt(largest)));
    printf("limb products exact: %d\n", worst_rounding < 0.25);

    fprintf(stderr, "worst rounding %.3f\n", worst_rounding);
    fprintf(stderr, "gen_s %.3f\nunpack_s %.3f\n", time_gen, time_unpack);
    for (int l = 0; l < 4; l++) fprintf(stderr, "level%d_ms %.3f\n", l + 1, product_time[l] / product_count[l] * 1e3);
    fprintf(stderr, "transform_us %.2f\nscan_alone_us %.2f\nfold_ms %.3f\nshrink_ms %.2f\n",
            time_plain / rows / columns * 1e6, time_scan / rows / columns * 1e6, time_fold / rows * 1e3,
            time_shrink / shrinks * 1e3);
    return !(selectors_right && worst_rounding < 0.25 && right == (fault ? 0 : shrinks));
}
