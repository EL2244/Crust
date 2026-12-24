/* What the adapters share.  SET names the build. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ct.h"

#define LIBRARY(name, init)                                                                    \
    static const struct ct_lib lib = {CT_ABI, name, sizeof ops / sizeof *ops, ops};            \
    const struct ct_lib *ct_open(const char *arg) { (void)arg; init; return &lib; }
/* The fields of a struct that prepare fills and run reads. */
#define WORK(T) T *w = (T *)work; (void)op
#define SECRET(field) memset(secret + ((uint8_t *)&w->field - work), 1, sizeof w->field)
/* Seeds have 30 secret bytes here, since Enc branches on their high bits to refuse a seed that is too long. */
#define SEED(field, from) (memcpy(w->field, from, 30), memset(secret + (w->field - work), 1, 30))
#define PREPARE(f) static void f(const struct ct_op *op, uint8_t *work, uint8_t *secret, const uint8_t *in)
#define RUN(f) static int f(const struct ct_op *op, uint8_t *out, const uint8_t *work)
/* prepare checks that a case is what its name says. */
#define EXPECT(x) do if (!(x)) fprintf(stderr, "%s %s, case %d, line %d\n", op->set, op->name, in[0], __LINE__), abort(); while (0)
