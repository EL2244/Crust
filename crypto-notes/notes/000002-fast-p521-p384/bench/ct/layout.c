/* layout BACKEND: for each curve the comb that ../../code/small keeps under secrets (columns, tables, join, shift), the
 * routines for [k]G and [k]P and the backend, as classes.py reads them. */
#include <stdio.h>
#include "curve.c"
#include "backend.h"

#define TEXT(name, bits, code, form, stack) #name,
static const char *const names[] = {"-", ROUTINES_ARM(TEXT) ROUTINES_X86(TEXT) ROUTINES_OPEN(TEXT)};
static const char *const fields[] = {"portable", "mulx", "ifma", "avx2", "neon", "sve", "words", "ifma128"};
void ct_mark(void) {} /* for make keyed */

int main(int argc, char **argv) {
    static fastp_curve storage;
    static fastp_work w;
    unsigned cpu;
    if (argc != 2 || backend(argv[1], &cpu)) return 1;
    for (int bits = 384; bits <= 521; bits += 137) {
        if (fastp_init(&storage, &w, bits, cpu)) return 1;
        const curve *c = (const curve *)&storage;
        const shape *s = &c->shapes[SECRET];
        printf("P-%d %d %d %d %d %s %s %s\n", bits, s->columns, s->count, s->join, s->shift, names[routine(c, BASE)], names[routine(c, TIMES)], fields[c->field / 2]);
    }
}
