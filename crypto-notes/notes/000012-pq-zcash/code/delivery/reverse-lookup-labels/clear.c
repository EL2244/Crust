// Time to clear one note for one epoch with hashes, outside any circuit, on one core.
//
// An epoch tree holds n = 61,440,000 nullifiers (100 transactions per second, two inputs each, 4,096 blocks
// of 75 s) as a sorted Merkle tree under BLAKE3. To clear a note, compute its nullifier for the epoch,
// tau = BLAKE3(k || "tag" || net || y), and show that the tree does not hold it. Two ways are timed.
//
//   batch  a service that holds many notes computes 16 nullifiers at once and tests membership through a
//          bitmap of the leading 30 bits, and then a table indexed by the leading 26, fetching ahead.
//   gap    one note at a time: one hash, a binary search, and a copy of the two adjacent leaves with
//          their Merkle paths, which is the witness of a read step.
//
// Build: cc -O3 -march=native -I$BLAKE3 clear.c $BLAKE3/blake3{,_dispatch,_portable}.c $BLAKE3/blake3_*_unix.S
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include "blake3.h"
#include "blake3_impl.h"

typedef struct {
    uint8_t b[32];
} word;
enum { INDEX_BITS = 26, LANES = 16, AHEAD = 256 };
static size_t n = 61440000, width; // width: n rounded up to a power of two
static word *value, *node;         // sorted values; node[1] is the root and node[width + i] is leaf i
static uint32_t *start;            // start[p]: the first value whose leading bits are at least p

static uint8_t *seen; // a bit for each value of the leading 30 bits

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static uint32_t top(const word *w) { return (uint32_t)w->b[0] << 24 | w->b[1] << 16 | w->b[2] << 8 | w->b[3]; }
static uint32_t lead(const word *w) { return top(w) >> (32 - INDEX_BITS); }
static int cmp(const void *a, const void *b) { return memcmp(a, b, 32); }

// Plain BLAKE3 of count inputs of 64 bytes each.
static void hash64(const uint8_t *in, size_t count, word *out) {
    const uint8_t *p[LANES];
    for (size_t i = 0; i < count; i += LANES) {
        size_t c = count - i < LANES ? count - i : LANES;
        for (size_t j = 0; j < c; j++) p[j] = in + 64 * (i + j);
        blake3_hash_many(p, c, 1, IV, 0, false, 0, CHUNK_START, CHUNK_END | ROOT, out[i].b);
    }
}
// The input for note number i in epoch y. The note key is a test key: the number, repeated.
static void input(uint8_t *in, uint64_t i, uint32_t y) {
    memset(in, 0, 64);
    for (int j = 0; j < 4; j++) memcpy(in + 8 * j, &i, 8);
    memcpy(in + 32, "tag", 3);
    in[40] = 1;
    memcpy(in + 48, &y, 4);
}

static void build(uint32_t y) {
    for (width = 1; width < n; width *= 2) {}
    word *raw = malloc(n * 32);
    value = malloc(width * 32);
    node = malloc(2 * width * 32);
    start = calloc(((size_t)1 << INDEX_BITS) + 2, 4);
    uint8_t in[64 * LANES];
    for (size_t i = 0; i < n; i += LANES) {
        for (int j = 0; j < LANES; j++) input(in + 64 * j, i + j, y);
        hash64(in, LANES, raw + i);
    }
    for (size_t i = 0; i < n; i++) start[lead(raw + i) + 2]++; // counting sort on the leading bits
    for (size_t p = 2; p < ((size_t)1 << INDEX_BITS) + 2; p++) start[p] += start[p - 1];
    for (size_t i = 0; i < n; i++) value[start[lead(raw + i) + 1]++] = raw[i];
    for (size_t p = 0; p < (size_t)1 << INDEX_BITS; p++) qsort(value + start[p], start[p + 1] - start[p], 32, cmp);
    memset(value + n, 0xff, (width - n) * 32); // padding with the largest value
    free(raw);
    seen = aligned_alloc(1 << 21, 1 << 27);
    madvise(seen, 1 << 27, MADV_HUGEPAGE);
    memset(seen, 0, 1 << 27);
    for (size_t i = 0; i < n; i++) seen[top(value + i) >> 5] |= 1 << (top(value + i) >> 2 & 7);
    memset(in, 0, sizeof in);
    for (size_t i = 0; i < width; i += LANES) { // a leaf hashes the value with the epoch
        for (int j = 0; j < LANES; j++) {
            memcpy(in + 64 * j, value + i + j, 32);
            memcpy(in + 64 * j + 32, &y, 4);
        }
        hash64(in, LANES, node + width + i);
    }
    for (size_t w = width / 2; w >= 1; w /= 2) hash64(node[2 * w].b, w, node + w);
}

static size_t batch(uint64_t first, size_t count, uint32_t y) {
    uint8_t in[64 * AHEAD];
    word t[AHEAD];
    uint32_t lo[AHEAD], hi[AHEAD], left[AHEAD];
    size_t found = 0;
    for (size_t i = 0; i < count; i += AHEAD) {
        for (int j = 0; j < AHEAD; j++) input(in + 64 * j, first + i + j, y);
        hash64(in, AHEAD, t);
        int c = 0;
        for (int j = 0; j < AHEAD; j++) __builtin_prefetch(seen + (top(t + j) >> 5));
        for (int j = 0; j < AHEAD; j++) {
            left[c] = j;
            c += seen[top(t + j) >> 5] >> (top(t + j) >> 2 & 7) & 1;
        }
        for (int j = 0; j < c; j++) __builtin_prefetch(start + lead(t + left[j]));
        for (int j = 0; j < c; j++) {
            uint32_t p = lead(t + left[j]);
            lo[j] = start[p];
            hi[j] = start[p + 1];
            __builtin_prefetch(value + lo[j]);
        }
        for (int j = 0; j < c; j++)
            for (uint32_t k = lo[j]; k < hi[j]; k++) found += !cmp(value + k, t + left[j]);
    }
    return found;
}

// Writes the two values around t and both paths. Returns the position of the upper one, or 0 if t is present.
static size_t gap(const word *t, word *out) {
    size_t lo = 0, hi = width;
    while (lo < hi) {
        size_t mid = (lo + hi) / 2;
        if (cmp(value + mid, t) < 0)
            lo = mid + 1;
        else
            hi = mid;
    }
    if (lo == 0 || !cmp(value + lo, t)) return 0;
    *out++ = value[lo - 1];
    *out++ = value[lo];
    for (size_t a = width + lo - 1; a > 1; a /= 2) *out++ = node[a ^ 1];
    for (size_t a = width + lo; a > 1; a /= 2) *out++ = node[a ^ 1];
    return lo;
}
static int check(const word *t, size_t pos, const word *w, uint32_t y) {
    if (cmp(w, t) >= 0 || cmp(t, w + 1) >= 0) return 0;
    const word *path = w + 2;
    for (int side = 0; side < 2; side++) {
        uint8_t in[64] = {0};
        word h;
        memcpy(in, w + side, 32);
        memcpy(in + 32, &y, 4);
        hash64(in, 1, &h);
        for (size_t a = width + pos - 1 + side; a > 1; a /= 2, path++) {
            memcpy(in + (a & 1 ? 32 : 0), &h, 32);
            memcpy(in + (a & 1 ? 0 : 32), path, 32);
            hash64(in, 1, &h);
        }
        if (cmp(&h, node + 1)) return 0;
    }
    return 1;
}

int main(void) {
    uint32_t y = 7;
    uint8_t in[64];
    word t, ref, w[64];
    input(in, 5, y);
    hash64(in, 1, &t);
    blake3_hasher h;
    blake3_hasher_init(&h);
    blake3_hasher_update(&h, in, 64);
    blake3_hasher_finalize(&h, ref.b, 32);
    printf("agrees with the library's hasher: %d\n", !cmp(&t, &ref));
    build(y);
    printf("nullifiers %zu, depth %d\n", n, __builtin_ctzll(width));
    printf("spent notes found: %zu of %d\n", batch(0, 1 << 20, y), 1 << 20);
    size_t good = 0;
    for (uint64_t i = 0; i < 10000; i++) {
        input(in, n + i, y);
        hash64(in, 1, &t);
        size_t p = gap(&t, w);
        good += p && check(&t, p, w, y);
    }
    printf("gaps that verify: %zu of 10000, of %d bytes\n", good, 32 * (2 + 2 * __builtin_ctzll(width)));
    size_t bad = 0; // the same witness for a spent neighbour, at another position, or with a sibling changed
    for (uint64_t i = 0; i < 1000; i++) {
        input(in, n + i, y);
        hash64(in, 1, &t);
        size_t p = gap(&t, w);
        bad += check(w, p, w, y) + check(w + 1, p, w, y) + check(&t, p + 1, w, y);
        w[2 + i % (2 * __builtin_ctzll(width))].b[0] ^= 1;
        bad += check(&t, p, w, y);
    }
    printf("false gaps that verify: %zu of 4000\n", bad);
    size_t many = (size_t)1 << 27, few = (size_t)1 << 22, sum = 0;
    double t0 = now();
    size_t f = batch(n, many, y);
    double t1 = now();
    for (uint64_t i = 0; i < few; i++) {
        input(in, 2 * n + many + i, y);
        hash64(in, 1, &t);
        sum += gap(&t, w) != 0;
        __asm__ volatile("" ::"r"(w) : "memory");
    }
    double t2 = now();
    printf("unspent notes: batch finds %zu of %zu, gap clears %zu of %zu\n", f, many, sum, few);
    printf("batch %.1f ns per note\ngap %.0f ns per note\n", 1e9 * (t1 - t0) / many, 1e9 * (t2 - t1) / few);
}
