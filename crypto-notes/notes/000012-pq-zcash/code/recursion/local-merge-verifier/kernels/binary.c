// Rates in F for the fold over the public table M_F, and the rate of the hash.
#include "field.h"
#include "util.h"

typedef uint32_t u32;
#define AI INLINE
#define VL(p) _mm512_loadu_si512(p)
#define vx XOR
#include "../../../shared/binary-kernels/blake3.h"

enum { N = 1 << 19, ENTRIES = 1 << 24, COLUMNS = 1 << 14 };

INLINE F8 gather(const u64 *table, V index) {
    V i = _mm512_add_epi64(index, _mm512_add_epi64(index, index));
    return (F8){{_mm512_i64gather_epi64(i, table, 8), _mm512_i64gather_epi64(i, table + 1, 8),
                 _mm512_i64gather_epi64(i, table + 2, 8)}};
}

int main(int argc, char **argv) {
    timing = argc > 1;
    F8 *a = random_room(N * sizeof(F8)), *b = random_room(N * sizeof(F8));
    Wide s = {0};
    for (int i = 0; i < N; i++) muladd8(&s, a[i], b[i]);
    F claim = sum_lanes(reduce8(&s));

    // Products on data in the cache.
    F8 x[64];
    memcpy(x, a, sizeof x);
    double begin = now();
    for (int r = 0; r < 1 << 16; r++)
        for (int i = 0; i < 64; i++) x[i] = mul8(x[i], b[i]);
    rate("product_F", now() - begin, 8.0 * (64 << 16), "product in F");
    failed |= equal(lane(x, 0), ONE);

    // Sum rounds on two tables, down to one vector. Each pass folds, and sums for the next round.
    double start = now();
    F y = {0};
    for (int n = N / 2; n; n /= 2) {
        Wide h0 = {0}, h2 = {0};
        F8 Y = spread(y);
        for (int i = 0; i < n; i++) {
            F8 a0 = a[i], a1 = a[i + n], b0 = b[i], b1 = b[i + n];
            if (n < N / 2) {
                a[i] = a0 = add8(a0, mul8(Y, add8(a0, a[i + 2 * n]))),
                a[i + n] = a1 = add8(a1, mul8(Y, add8(a1, a[i + 3 * n])));
                b[i] = b0 = add8(b0, mul8(Y, add8(b0, b[i + 2 * n]))),
                b[i + n] = b1 = add8(b1, mul8(Y, add8(b1, b[i + 3 * n])));
            }
            muladd8(&h0, a0, b0), muladd8(&h2, add8(a0, a1), add8(b0, b1));
        }
        F c0 = sum_lanes(reduce8(&h0)), c2 = sum_lanes(reduce8(&h2));
        y = (F){{random_word(), random_word(), random_word()}};
        claim = add(add(c0, mul(y, add(claim, c2))), mul(mul(y, y), c2));
    }
    a[0] = add8(a[0], mul8(spread(y), add8(a[0], a[1]))), b[0] = add8(b[0], mul8(spread(y), add8(b[0], b[1])));
    rate("sum_F", now() - start, 8.0 * N, "entry: all sum rounds on two tables over F");
    check("sum rounds over F end in the product of the folded tables", equal(claim, sum_lanes(mul8(a[0], b[0]))));

    // A sparse table against weights on rows and columns: two look-ups and two products per entry.
    F8 *value = random_room(ENTRIES / 8 * sizeof(F8));
    u32 *row = random_room(4 * ENTRIES), *column = random_room(4 * ENTRIES);
    F *wr = random_room(COLUMNS * sizeof(F)), *wc = random_room(COLUMNS * sizeof(F)), expected = {0};
    for (int i = 0; i < ENTRIES; i++) row[i] %= COLUMNS, column[i] %= COLUMNS;
    start = now();
    s = (Wide){0};
    for (int i = 0; i < ENTRIES / 8; i++) {
        F8 r = gather(wr->w, _mm512_cvtepu32_epi64(_mm256_load_si256((__m256i *)row + i)));
        F8 c = gather(wc->w, _mm512_cvtepu32_epi64(_mm256_load_si256((__m256i *)column + i)));
        muladd8(&s, mul8(r, c), value[i]);
    }
    rate("sparse_F", now() - start, ENTRIES, "entry: pass over a sparse table over F");
    for (int i = 0; i < ENTRIES; i++)
        expected = add(expected, mul(mul(wr[row[i]], wc[column[i]]), lane(&value[i / 8], i % 8)));
    check("the sparse pass agrees with a sum entry by entry", equal(expected, sum_lanes(reduce8(&s))));

    // BLAKE3 compressions, sixteen at a time as in grinding, and one after another as in a transcript.
    V cv[8], m[16], out[8];
    u32 one[16] = {0}, block[16] = {0};
    for (int i = 0; i < 16; i++) m[i] = _mm512_setzero_si512();
    for (int i = 0; i < 8; i++) cv[i] = _mm512_set1_epi32(B3IV[i]);
    b3c16(cv, m, IOTA16, 0, B3S | B3E | B3R, out, 0);
    b3c(B3IV, block, 0, 0, B3S | B3E | B3R, one);
    check("BLAKE3 of the empty string starts with af1349b9", one[0] == 0xb94913af && ((u32 *)out)[0] == one[0]);
    start = now();
    for (int i = 0; i < 1 << 20; i++) m[0] = out[0], b3c16(cv, m, IOTA16, 64, 0, out, 0);
    rate("hash16", now() - start, 1 << 24, "call: sixteen BLAKE3 compressions at a time");
    start = now();
    for (int i = 0; i < 1 << 22; i++) b3c(one, block, 0, 64, 0, one);
    rate("hash1", now() - start, 1 << 22, "call: a chain of compressions");
    return failed || (one[0] ^ ((u32 *)out)[0]) == 1;
}
