/* What ours.c and fields.S give to waterfall.c. */
#include "fastp.h"

struct ours {
    _Alignas(64) fastp_curve curve;
    fastp_work work, own;
    uint64_t program[2][2048], *memory, *x, *z;
    int comb, columns, tables, bytes; /* comb: [k]G runs as a program on tables of this shape */
};
int open_curve(struct ours *o, int bits, unsigned cpu);
int core_base(struct ours *o, const uint8_t *k);
int core_mul(struct ours *o, const uint8_t *k, const uint64_t point[3][10]); /* x, y, z; needs a routine for [k]P */

void mul384(uint64_t *d, const uint64_t *a, const uint64_t *b), sqr384(uint64_t *d, const uint64_t *a);
/* n elements of twelve words; limb i + 3j, of 58 bits, is word 4i + j */
void mul521(uint64_t *d, const uint64_t *a, const uint64_t *b, long n), sqr521(uint64_t *d, const uint64_t *a, long n);
