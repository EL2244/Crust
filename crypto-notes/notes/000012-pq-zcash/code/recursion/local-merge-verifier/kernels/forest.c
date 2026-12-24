// The prover of the ordinary layers of round X4 on a matrix of bits, with their verifier.
// Challenges come from a test generator.
//
// Leaf (i, x) is 1 + bit(i, x) (t_i + 1), for i < 2^A and x < 2^X, where x indexes
// the columns and bit planes of U. Level l + 1 multiplies four entries of level l
// that differ in the top two bits of i. A layer takes a claim on the extension of
// level l + 1 to four values of level l, by eq rounds of degree 4.
//
// A table has one row of 2^(X-3) vectors for each i. Rounds bind the vector index
// from the top, then the row index from the top, then the three lane bits.
// Levels 0 and 1 are never stored: while few bits are bound, their entries take
// at most 256 values in a row and are looked up from the bits.
#include "field.h"
#include "util.h"

enum { A = 14, X = 12, LEN = 1 << (X - 3), LEVELS = A / 2 };
static u8 *bits; // bits[i * LEN + v] holds eight leaves
static F t[1 << A];
static F8 *level[LEVELS + 1]; // levels 2 and up
static F8 *spare;
static double products; // of single elements of F, counted by the prover

static F random_F(void) { return (F){{random_word(), random_word(), random_word()}}; }

static void eq_table(const F *r, int n, F *out) { // r[0] is the top bit of the index
    out[0] = ONE;
    for (int k = 0; k < n; k++)
        for (int j = (1 << k) - 1; j >= 0; j--) {
            out[2 * j + 1] = mul(out[j], r[k]);
            out[2 * j] = add(out[j], out[2 * j + 1]);
        }
}

static void eq_vectors(const F *r, int n, const F *lanes, F8 *out) {
    F e[8];
    eq_table(lanes, 3, e);
    for (int i = 0; i < 8; i++) set_lane(out, i, e[i]);
    for (int k = 0; k < n; k++)
        for (int j = (1 << k) - 1; j >= 0; j--) {
            out[2 * j + 1] = mul8(out[j], spread(r[k]));
            out[2 * j] = add8(out[j], out[2 * j + 1]);
        }
}

// Sixteen values, chosen lane by lane by a 4-bit index.
typedef struct {
    F8 half[2];
} Table16;
INLINE F8 look_up(const Table16 *T, V index) {
    F8 r;
    for (int k = 0; k < 3; k++) r.w[k] = _mm512_permutex2var_epi64(T->half[0].w[k], index, T->half[1].w[k]);
    return r;
}
static void put16(Table16 *T, int i, F x) { set_lane(&T->half[i >> 3], i & 7, x); }
// Bit k of the index is the bit at p[k * step], for k < count.
INLINE V gather_bits(const u8 *p, size_t step, int count, int shift) {
    V index = _mm512_setzero_si512();
    for (int k = 0; k < count; k++)
        index = _mm512_mask_or_epi64(index, p[k * step], index, _mm512_set1_epi64(1 << (k + shift)));
    return index;
}

// Add p q at the points 0, infinity, x and x + 1, for quadratics given at 0, 1 and infinity.
INLINE void add_product(Wide h[4], F8 p0, F8 p1, F8 pi, F8 q0, F8 q1, F8 qi) {
    F8 ps = add8(p0, p1), qs = add8(q0, q1);
    F8 px = add8(p0, times_x8(add8(add8(ps, pi), times_x8(pi))));
    F8 qx = add8(q0, times_x8(add8(add8(qs, qi), times_x8(qi))));
    muladd8(&h[0], p0, q0);
    muladd8(&h[1], pi, qi);
    muladd8(&h[2], px, qx);
    muladd8(&h[3], add8(px, ps), add8(qx, qs));
}
INLINE void add_four(Wide h[4], F8 e, F8 v[4][2]) {
    F8 a0 = mul8(e, v[0][0]), a1 = mul8(e, v[0][1]);
    add_product(h, mul8(a0, v[1][0]), mul8(a1, v[1][1]), mul8(add8(a0, a1), add8(v[1][0], v[1][1])),
                mul8(v[2][0], v[3][0]), mul8(v[2][1], v[3][1]), mul8(add8(v[2][0], v[2][1]), add8(v[3][0], v[3][1])));
}
static void close_row(F8 total[4], Wide h[4], F weight) {
    for (int k = 0; k < 4; k++) total[k] = add8(total[k], mul8(reduce8(&h[k]), spread(weight)));
}

// Where a round reads its four tables.
enum Source { STORED, LEVEL1, LEAVES };
typedef struct {
    F8 *in, *out; // table c, row i starts at (c * rows + i) * stride
    int rows, stride_in, stride_out;
    F weight[8]; // LEAVES: eq of the challenges so far, on the bits that they fold
    int folded;  // LEAVES: how many bits an entry folds, 1, 2, 4 or 8
    Table16 T[4][4];
} Tables;

static F subset_sum(const F *w, int count, int mask) {
    F s = {0};
    for (int k = 0; k < count; k++)
        if (mask >> k & 1) s = add(s, w[k]);
    return s;
}
static void level1_values(Table16 *T, int i, int step) { // all products of t_i, t_(i+step), ...
    F v[16] = {ONE};
    for (int k = 0; k < 4; k++)
        for (int m = 0; m < 1 << k; m++) v[m | 1 << k] = mul(v[m], t[i + k * step]);
    for (int m = 0; m < 16; m++) put16(T, m, v[m]);
}
static void start_row(Tables *S, enum Source from, int i) {
    for (int c = 0; c < 4; c++) {
        int row = c * S->rows + i;
        if (from == LEVEL1) level1_values(&S->T[c][0], row, 4 * S->rows);
        if (from == LEAVES)
            for (int h = 0; 4 * h < S->folded; h++)
                for (int m = 0; m < 16; m++) {
                    F v = mul(add(t[row], ONE), subset_sum(S->weight + 4 * h, 4, m));
                    put16(&S->T[c][h], m, h ? v : add(v, ONE));
                }
    }
}
INLINE F8 entry(const Tables *S, enum Source from, int c, int i, int v) {
    int row = c * S->rows + i;
    if (from == STORED) return S->in[(size_t)row * S->stride_in + v];
    if (from == LEVEL1)
        return look_up(&S->T[c][0], gather_bits(bits + (size_t)row * LEN + v, (size_t)4 * S->rows * LEN, 4, 0));
    const u8 *p = bits + (size_t)row * LEN + v;
    int step = LEN / S->folded;
    F8 r = look_up(&S->T[c][0], gather_bits(p, step, 4, 0));
    return S->folded == 8 ? add8(r, look_up(&S->T[c][1], gather_bits(p + 4 * step, step, 4, 0))) : r;
}

// One round on rows of len vectors. With fold, the rows still have 2 len vectors:
// they are folded at y, stored, and used in the same pass.
INLINE void round_pass(Tables *S, enum Source from, int len, int fold, F y, const F8 *e, const F *row_weight, F h[4]) {
    F8 total[4] = {0}, Y = spread(y);
    for (int i = 0; i < S->rows; i++) {
        Wide w[4] = {0};
        start_row(S, from, i);
        for (int v = 0; v < len / 2; v++) {
            F8 x[4][2];
            for (int c = 0; c < 4; c++)
                for (int s = 0; s < 2; s++) {
                    int p = v + s * len / 2;
                    x[c][s] = entry(S, from, c, i, p);
                    if (fold) {
                        x[c][s] = add8(x[c][s], mul8(Y, add8(x[c][s], entry(S, from, c, i, p + len))));
                        S->out[((size_t)c * S->rows + i) * S->stride_out + p] = x[c][s];
                    }
                }
            add_four(w, e[v], x);
        }
        close_row(total, w, row_weight[i]);
    }
    for (int k = 0; k < 4; k++) h[k] = sum_lanes(total[k]);
    products += 8.0 * S->rows * (len / 2 * (12 + 8 * fold) + 4);
}

// The first two rounds on the leaves: products of two entries are looked up too.
static void leaf_pass(Tables *S, int len, const F8 *e, const F *row_weight, F h[4]) {
    F8 total[4] = {0};
    int n = S->folded, step = LEN / n;
    for (int i = 0; i < S->rows; i++) {
        Wide w[4] = {0};
        const u8 *p[4];
        for (int c = 0; c < 4; c++) p[c] = bits + ((size_t)c * S->rows + i) * LEN;
        for (int c = 0; c < 4; c += 2)
            for (int m = 0; m < 1 << 2 * n; m++) {
                F a = mul(add(t[c * S->rows + i], ONE), subset_sum(S->weight, n, m));
                F b = mul(add(t[(c + 1) * S->rows + i], ONE), subset_sum(S->weight, n, m >> n));
                put16(&S->T[c][0], m, mul(add(a, ONE), add(b, ONE)));
                put16(&S->T[c][1], m, mul(a, b));
            }
        for (int v = 0; v < len / 2; v++) {
            V index[2][2];
            for (int c = 0; c < 2; c++)
                for (int s = 0; s < 2; s++)
                    index[c][s] = _mm512_or_si512(gather_bits(p[2 * c] + v + s * len / 2, step, n, 0),
                                                  gather_bits(p[2 * c + 1] + v + s * len / 2, step, n, n));
            add_product(w, mul8(e[v], look_up(&S->T[0][0], index[0][0])), mul8(e[v], look_up(&S->T[0][0], index[0][1])),
                        mul8(e[v], look_up(&S->T[0][1], XOR(index[0][0], index[0][1]))),
                        look_up(&S->T[2][0], index[1][0]), look_up(&S->T[2][0], index[1][1]),
                        look_up(&S->T[2][1], XOR(index[1][0], index[1][1])));
        }
        close_row(total, w, row_weight[i]);
    }
    for (int k = 0; k < 4; k++) h[k] = sum_lanes(total[k]);
    products += 8.0 * S->rows * (len / 2 * 7 + 4);
}

// The verifier's side of an eq round at r: recover h(1) from the claim, and return h(y).
static F next_claim(F claim, F r, const F h[4], F y) {
    F x = {{2, 0, 0}}, point[4] = {{{0}}, ONE, x, add(x, ONE)};
    F value[4] = {h[0], mul(add(claim, mul(add(r, ONE), h[0])), inverse(r)), h[2], h[3]};
    F all = ONE, sum = h[1], d = inverse(mul(x, add(x, ONE))); // each point's differences multiply to x (x + 1)
    for (int k = 0; k < 4; k++) all = mul(all, add(y, point[k]));
    sum = mul(sum, all);
    for (int k = 0; k < 4; k++) {
        F basis = d;
        for (int j = 0; j < 4; j++)
            if (j != k) basis = mul(basis, add(y, point[j]));
        sum = add(sum, mul(basis, value[k]));
    }
    return sum;
}

// One layer, from level l + 1 to level l. The point is rx on x and ri on the rows.
static int layer(int l, F *claim, F *rx, F *ri) {
    static Tables S;
    static F8 e[1 << (A - 2)], column[4 << (A - 2)];
    static F row_weight[1 << (A - 2)];
    int row_bits = A - 2 * l - 2;
    F h[4], y = {0}, yx[X], yi[A];
    S.rows = 1 << row_bits;
    S.in = S.out = level[l];
    S.stride_in = S.stride_out = LEN;
    eq_table(ri, row_bits, row_weight);
    enum Source from = l == 0 ? LEAVES : l == 1 ? LEVEL1 : STORED;
    for (int k = 0; k < X - 3; k++) { // the vector index
        int len = LEN >> k;
        eq_vectors(rx + k + 1, X - 4 - k, rx + X - 3, e);
        if (from == LEAVES && k < 4) {
            S.folded = 1 << k;
            eq_table(yx, k, S.weight);
            if (k < 2)
                leaf_pass(&S, len, e, row_weight, h);
            else
                round_pass(&S, LEAVES, len, 0, y, e, row_weight, h);
        } else if (from == STORED) {
            if (k)
                round_pass(&S, STORED, len, 1, y, e, row_weight, h);
            else
                round_pass(&S, STORED, len, 0, y, e, row_weight, h);
        } else if (from == LEVEL1 && k == 0) {
            round_pass(&S, LEVEL1, len, 0, y, e, row_weight, h);
        } else { // fold the looked-up entries into memory
            S.out = spare;
            S.stride_out = len;
            if (from == LEAVES)
                round_pass(&S, LEAVES, len, 1, y, e, row_weight, h);
            else
                round_pass(&S, LEVEL1, len, 1, y, e, row_weight, h);
            from = STORED, S.in = spare, S.stride_in = len;
        }
        y = yx[k] = random_F();
        *claim = next_claim(*claim, rx[k], h, y);
    }
    for (int j = 0; j < 4 * S.rows; j++) { // one vector is left of each row
        F8 *p = S.in + (size_t)j * S.stride_in;
        column[j] = add8(p[0], mul8(spread(y), add8(p[0], p[1])));
    }
    S.in = S.out = column;
    S.stride_in = S.stride_out = S.rows;
    S.rows = 1;
    for (int k = 0; k < row_bits; k++) { // the row index
        eq_vectors(ri + k + 1, row_bits - 1 - k, rx + X - 3, e);
        round_pass(&S, STORED, S.stride_in >> k, k > 0, y, e, &ONE, h);
        y = yi[k] = random_F();
        *claim = next_claim(*claim, ri[k], h, y);
    }
    F v[4][8];
    for (int c = 0; c < 4; c++) {
        F8 *p = column + c * S.stride_in, last = row_bits ? add8(p[0], mul8(spread(y), add8(p[0], p[1]))) : p[0];
        for (int i = 0; i < 8; i++) v[c][i] = lane(&last, i);
    }
    for (int k = 0; k < 3; k++) { // the lanes, padded with weight zero
        int half = 4 >> k;
        F w[4];
        F8 weights = {0}, x[4][2];
        Wide s[4] = {0};
        eq_table(rx + X - 2 + k, 2 - k, w);
        for (int i = 0; i < half; i++) {
            set_lane(&weights, i, w[i]);
            for (int c = 0; c < 4; c++) set_lane(&x[c][0], i, v[c][i]), set_lane(&x[c][1], i, v[c][i + half]);
        }
        add_four(s, weights, x);
        for (int j = 0; j < 4; j++) h[j] = sum_lanes(reduce8(&s[j]));
        y = yx[X - 3 + k] = random_F();
        *claim = next_claim(*claim, rx[X - 3 + k], h, y);
        for (int c = 0; c < 4; c++)
            for (int i = 0; i < half; i++) v[c][i] = add(v[c][i], mul(y, add(v[c][i], v[c][i + half])));
    }
    // The prover sends the four values. The verifier checks them and merges them.
    int ok = equal(*claim, mul(mul(v[0][0], v[1][0]), mul(v[2][0], v[3][0])));
    F gamma = random_F(), w[4];
    ri[0] = mul(gamma, gamma), ri[1] = gamma;
    memcpy(ri + 2, yi, row_bits * sizeof(F));
    memcpy(rx, yx, sizeof yx);
    eq_table(ri, 2, w);
    *claim = (F){0};
    for (int c = 0; c < 4; c++) *claim = add(*claim, mul(w[c], v[c][0]));
    return ok;
}

static void build(void) {
    int rows = 1 << (A - 4);
    for (int i = 0; i < rows; i++) {
        static Tables S;
        S.rows = rows;
        start_row(&S, LEVEL1, i);
        for (int v = 0; v < LEN; v++)
            level[2][(size_t)i * LEN + v] = mul8(mul8(entry(&S, LEVEL1, 0, i, v), entry(&S, LEVEL1, 1, i, v)),
                                                 mul8(entry(&S, LEVEL1, 2, i, v), entry(&S, LEVEL1, 3, i, v)));
    }
    for (int l = 3; l <= LEVELS; l++) {
        size_t n = (size_t)LEN << (A - 2 * l);
        F8 *p = level[l - 1];
        for (size_t j = 0; j < n; j++) level[l][j] = mul8(mul8(p[j], p[j + n]), mul8(p[j + 2 * n], p[j + 3 * n]));
    }
    for (int l = 2; l <= LEVELS; l++) products += 24.0 * ((size_t)LEN << (A - 2 * l));
}

// The extension of the leaves at a point: one pass over the bits, as in round X5.
static F leaves_at(const F *rx, const F *ri) {
    static F8 e[LEN];
    static F w[1 << A];
    F sum = ONE;
    eq_vectors(rx, X - 3, rx + X - 3, e);
    eq_table(ri, A, w);
    for (int i = 0; i < 1 << A; i++) {
        F8 s = {0};
        for (int v = 0; v < LEN; v++)
            for (int k = 0; k < 3; k++)
                s.w[k] = _mm512_mask_xor_epi64(s.w[k], bits[(size_t)i * LEN + v], s.w[k], e[v].w[k]);
        sum = add(sum, mul(mul(w[i], add(t[i], ONE)), sum_lanes(s)));
    }
    return sum;
}

static int prove(int fault, double *seconds, double *pass) {
    static F8 e[LEN];
    F rx[X], ri[A], claim;
    Wide s = {0};
    int ok = 1;
    double start = now();
    build();
    if (fault == 1) set_lane(&level[2][12345], 3, random_F()), level[3][12345] = mul8(level[3][12345], level[3][0]);
    for (int k = 0; k < X; k++) rx[k] = random_F();
    eq_vectors(rx, X - 3, rx + X - 3, e);
    for (int v = 0; v < LEN; v++) muladd8(&s, e[v], level[LEVELS][v]);
    claim = sum_lanes(reduce8(&s));
    for (int l = LEVELS - 1; l >= 0; l--) ok &= layer(l, &claim, rx, ri);
    *seconds = now() - start;
    if (fault == 2) bits[54321] ^= 4;
    start = now();
    ok &= equal(claim, leaves_at(rx, ri));
    *pass = now() - start;
    return ok;
}

int main(int argc, char **argv) {
    timing = argc > 1;
    int ok = 1;
    for (int i = 0; i < 1000; i++) {
        F a = random_F(), b = random_F();
        ok &= equal(mul(a, b), slow_mul(a, b));
    }
    check("products in F agree with the bitwise product", ok);
    bits = random_room((size_t)LEN << A);
    for (int i = 0; i < 1 << A; i++) t[i] = random_F();
    for (int l = 2; l <= LEVELS; l++) level[l] = room(sizeof(F8) * LEN << (A - 2 * l));
    spare = room(sizeof(F8) * LEN << (A - 3));
    double seconds, pass, count = (double)(1 << A) * (1 << X);
    check("the verifier accepts the honest forest on 2^26 bits", prove(0, &seconds, &pass));
    if (!timing) printf("products in F per bit: %.2f\n", products / count);
    rate("forest", seconds, count, "bit: build the trees and prove all layers");
    rate("bit_pass", pass, count, "bit: weighted sums of the bits of each row");
    if (!timing) check("it refuses a forest with false entries", !prove(1, &seconds, &pass));
    if (!timing) check("it refuses a forest grown on other bits", !prove(2, &seconds, &pass));
    return failed;
}
