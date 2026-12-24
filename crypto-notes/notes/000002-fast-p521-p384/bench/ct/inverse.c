/* inverse.c: the inversions of ../../code/small alone, modulo p and modulo n, each as a program of four instructions, for the shared tools (ct.h).
 * Argument: a backend of backend.h. */
#include <stdio.h>
#include "ct.h"
#include "curve.c"
#include "backend.h"

static fastp_curve curves[2] __attribute__((aligned(64)));
static fastp_work work __attribute__((aligned(64)));
static uint64_t programs[4][8];

static int invert(const struct ct_op *op, uint8_t *out, const uint8_t *in) {
    const curve *c = (const curve *)(curves + op->len / 2);
    drain();
    return execute(c, programs[op->len], memory_of(c, &work), 0, in, 0, out);
}
static const struct ct_op ops[] = {
    {"P-384", "fe_inv", "Element:48", 48, 0, 0, 0, invert, 0, 0}, {"P-384", "sc_inv", "Scalar:48", 48, 0, 0, 0, invert, 0, 1},
    {"P-521", "fe_inv", "Element:66", 66, 0, 0, 0, invert, 0, 2}, {"P-521", "sc_inv", "Scalar:66", 66, 0, 0, 0, invert, 0, 3}};
static char name[64];
static const struct ct_lib lib = {CT_ABI, name, 4, ops};

const struct ct_lib *ct_open(const char *arg) {
    unsigned cpu;
    if (backend(arg, &cpu)) return NULL;
    snprintf(name, sizeof name, "inverse-%s", arg);
    for (int i = 0; i < 4; i++) {
        if (fastp_init(curves + i / 2, &work, i / 2 ? 521 : 384, cpu)) return NULL;
        curve *c = (curve *)(curves + i / 2);
        program p = {c, programs[i], 0, 0, 0};
        fastp_emit(&p, LOAD, c->size, SLOT * T0, 0, 0);
        fastp_invert(&p, T0, T0, i % 2 ? N : P, 0);
        fastp_emit(&p, STORE, c->size, 0, SLOT * T0, 0);
        fastp_emit(&p, END, 1, 0, 0, 0);
    }
    return &lib;
}
