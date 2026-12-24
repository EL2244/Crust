/* taint.c: the deterministic companion, after Langley's ctgrind.
 *
 *   valgrind -q --error-exitcode=1 taint ADAPTER[:ARG] CURVE OP TABLE
 *
 * Marks the secret inputs of every record as undefined, so that memcheck reports
 * each branch and each address that depends on them.  It sees the paths that
 * are executed, in code that valgrind can run (no AVX-512), and knows nothing of
 * instructions whose time depends on their operands. */
#include <ctype.h>
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/memcheck.h>
#include "ops.h"

int main(int argc, char **argv) {
    if (argc != 5 || !RUNNING_ON_VALGRIND) return fprintf(stderr, "usage: see the head of taint.c\n"), 2;
    char *arg = strchr(argv[1], ':');
    if (arg) *arg++ = 0;
    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    const struct ct_lib *lib = h ? ((const struct ct_lib *(*)(const char *))dlsym(h, "ct_open"))(arg ? arg : "") : NULL;
    const struct ct_op *op = NULL;
    for (size_t i = 0; lib && i < lib->n_ops; i++)
        if (!strcmp(lib->ops[i].curve, argv[2]) && !strcmp(lib->ops[i].name, argv[3])) op = &lib->ops[i];
    uint32_t head[2];
    FILE *f = fopen(argv[4], "rb");
    if (!op || !f || fread(head, 4, 2, f) != 2) return fprintf(stderr, "taint: no such operation or table\n"), 2;
    size_t len = strcmp(op->curve, "P-384") ? 66 : 48, tainted = 0, reached = 0, secrets = 0;
    for (const char *c = op->inputs; *c; c++) secrets += isupper(*c) != 0;
    uint8_t *raw = malloc(1 + head[1]), *work = aligned_alloc(64, (op->work_len + 127) & ~(size_t)63), out[CT_OUT_MAX], bits[CT_OUT_MAX];
    for (uint32_t i = 0; i < head[0]; i++) {
        if (fread(raw, 1 + head[1], 1, f) != 1) return 2;
        uint8_t *p = raw + 1;
        size_t seen = 0; /* the first 32 records (random, valid) have one secret input marked, in turn; the others all */
        for (const char *c = op->inputs; *c; c++) {
            size_t n = isdigit(*c) ? (size_t)(*c++ - '0') * len : len;
            if (strchr("PQW", toupper(*c))) n *= 2;
            if (isupper(*c) && (seen++ == i % secrets || i >= 32)) VALGRIND_MAKE_MEM_UNDEFINED(p, n), tainted += n;
            p += n;
        }
        memset(out, 0, sizeof out);
        if (op->prepare) op->prepare(op, work, raw + 1);
        int status = op->run(op, out, op->prepare ? work : raw + 1), any = 0;
        /* The taint has to arrive in the output (point_check: the status), or nothing was tested. */
        if (!strcmp(op->name, "point_check")) memset(out, 0, sizeof out), memcpy(out, &status, sizeof status);
        (void)VALGRIND_GET_VBITS(out, bits, sizeof out);
        for (size_t j = 0; j < sizeof out; j++) any |= bits[j];
        reached += any != 0;
    }
    unsigned errors = VALGRIND_COUNT_ERRORS;
    printf("%s %s %s: %u calls, %zu secret bytes, output tainted in %zu calls, %u errors\n", lib->name, op->curve, op->name, head[0],
           tainted, reached, errors);
    return reached != head[0] ? 3 : errors != 0;
}
