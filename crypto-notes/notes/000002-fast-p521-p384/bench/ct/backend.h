/* backend.h: the CPU feature word (fastp.h) for the name of a backend, or for a number.  selected is what detection gives, and plain the same
 * without routines; the backends that are named run without them too. */
#include <stdlib.h>
#include <string.h>

static int backend(const char *name, unsigned *want) {
    unsigned cpu = fastp_cpu(), mode = cpu & (FASTP_DIT | FASTP_SB);
    const struct { const char *name; unsigned need, word; } known[] = {
        {"selected", 0, cpu}, {"plain", 0, cpu & ~FASTP_TUNED}, {"portable", 0, mode},
        {"mulx", FASTP_MULX, FASTP_MULX}, {"avx2", FASTP_MULX, FASTP_MULX | FASTP_AVX2}, {"ifma128", FASTP_IFMA, cpu | FASTP_NARROW},
        {"neon", FASTP_A64, FASTP_A64 | mode}, {"words", FASTP_A64, FASTP_A64 | FASTP_PAIRS | mode}};
    for (size_t i = 0; i < sizeof known / sizeof *known; i++)
        if (!strcmp(name, known[i].name)) return *want = known[i].word, (known[i].need & ~cpu) != 0;
    char *end;
    *want = (unsigned)strtoul(name, &end, 10);
    return end == name || *end;
}
