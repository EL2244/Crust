/* Calls of free on the block before a key table, as in note 000004.  In the operation padded the block leaves its first 64 bytes
 * unused, as the tables of the ML-KEM wrappers and of the scanner do.  In bare and one-key it begins with the input.
 * This relies on the layout of glibc's heap, without the cache of small blocks (time.sh). */
#include "adapter.h"
enum { LEN = 2048, TABLE = 16384, WORDS = 32, OTHERS = 8, ROOM = 1 << 22 };
static void *held[OTHERS + 1];
static uint64_t mapped, state = 1;

static uint8_t *get(size_t n) {
    uint8_t *p = malloc(n);
    __asm__("" : "+r"(p));
    return p;
}
/* A word that ends with add5 becomes an address in this process. */
PREPARE(words) {
    memcpy(work, in, WORDS), memset(secret, 1, WORDS), (void)op;
    for (uint64_t *x = (uint64_t *)work; x < (uint64_t *)(work + WORDS); x++)
        if (*x >> 48 == 0xadd5) *x = (mapped + *x % (ROOM - 64)) & ~15ull;
}
/* A table with one key has two coefficients in these bytes. */
PREPARE(pair) { memset(work, 0, WORDS), memcpy(work, in, 4), memset(secret, 1, 4), (void)op; }
/* Eight more blocks are freed in the same call, each before a free neighbour, so that the allocator often expects a merge. */
RUN(before) {
    uint8_t *blocks[OTHERS + 1], *next[OTHERS], *table;
    for (int tries = 0;; tries++) {
        for (int i = 0; i <= OTHERS; i++) free(held[i]);
        for (int i = 0; i < OTHERS; i++) blocks[i] = get(LEN), next[i] = get(LEN), held[i] = get(LEN);
        blocks[OTHERS] = get(LEN), held[OTHERS] = table = get(TABLE + op->len);
        if (table == blocks[OTHERS] + LEN + 16) break;
        if (tries == 20) return 1;
        memset(held, 0, sizeof held); /* fills the gaps in the heap, so that new blocks follow one another */
        uint8_t *end = get(1 << 20);
        for (size_t n = 32768; n >= 16; n /= 2)
            while (get(n) < end) {}
    }
    memset(table, 0, op->len), memcpy(table + op->len, work, WORDS), memcpy(out, work, WORDS);
    for (int i = 0; i < OTHERS; i++) free(next[i]);
    state = state * 6364136223846793005u + 1442695040888963407u;
    uint8_t **at = blocks + (state >> 33) % (OTHERS + 1), *target = blocks[OTHERS];
    blocks[OTHERS] = *at, *at = target;
    ct_mark();
    for (int i = 0; i <= OTHERS; i++) free(blocks[i]);
    return 0;
}

static const struct ct_op ops[] = {
    {SET, "bare", "Ends:32", WORDS, 0, WORDS, words, before, 0, 0},
    {SET, "one-key", "Pair:4", WORDS, 0, WORDS, pair, before, 0, 0},
    {SET, "padded", "Ends:32", WORDS, 0, WORDS, words, before, 0, 64},
};
LIBRARY("heap", mapped = (uint64_t)memset(malloc(ROOM), 1, ROOM))
