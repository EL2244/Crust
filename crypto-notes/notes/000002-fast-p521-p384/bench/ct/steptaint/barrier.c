/* barrier.c: a table scan under masks, with a value barrier on each mask, on the index alone and without one (barrier.sh). */
#include <string.h>
#include "ops.h"

static uint64_t table[32][12];
static inline uint64_t opaque(uint64_t x) { __asm__("" : "+r"(x)); return x; }
static inline uint64_t equal(uint64_t a, uint64_t b) { return (uint64_t)((int64_t)((a ^ b) - 1) >> 63); }
#define SCAN(name, index, mask)                                                    \
    static int name(const struct ct_op *op, uint8_t *out, const uint8_t *in) {     \
        uint64_t z[12] = {0}, d = index(in[47] & 31);                              \
        for (uint64_t i = 0; i < 32; i++) {                                        \
            uint64_t m = mask(equal(i, d));                                        \
            for (int j = 0; j < 12; j++) z[j] |= table[i][j] & m;                  \
        }                                                                          \
        for (int j = 0; j < 6; j++) z[j] ^= z[j + 6];                              \
        memcpy(out, z, op->len);                                                   \
        for (size_t j = 0; j < op->len; j++) out[j] ^= in[j]; /* a branch carries no taint to the output */ \
        return 0;                                                                  \
    }
SCAN(on_mask, , opaque)
SCAN(on_index, opaque, )
SCAN(no_barrier, , )
static const struct ct_op ops[] = {{"P-384", "on_mask", "D", 0, 0, on_mask, 0, 48}, {"P-384", "on_index", "D", 0, 0, on_index, 0, 48}, {"P-384", "no_barrier", "D", 0, 0, no_barrier, 0, 48}};
static const struct ct_lib lib = {CT_ABI, "scan", 3, ops};

const struct ct_lib *ct_open(const char *arg) {
    (void)arg;
    for (int i = 0; i < 32 * 12; i++) table[i / 12][i % 12] = 0x9e3779b97f4a7c15u * (unsigned)(i + 1);
    return &lib;
}
