/* list ADAPTER[:ARG]: the operations of an adapter (ops.h), one a line: adapter, curve, name, inputs. */
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>
#include "ops.h"

int main(int argc, char **argv) {
    char *arg = argc == 2 ? strchr(argv[1], ':') : NULL;
    if (arg) *arg++ = 0;
    void *h = argc == 2 ? dlopen(argv[1], RTLD_NOW) : NULL;
    const struct ct_lib *lib = h ? ((const struct ct_lib *(*)(const char *))dlsym(h, "ct_open"))(arg ? arg : "") : NULL;
    if (!lib) return fprintf(stderr, "list: adapter refused\n"), 2;
    for (const struct ct_op *o = lib->ops; o < lib->ops + lib->n_ops; o++) printf("%s %s %s %s\n", lib->name, o->curve, o->name, o->inputs);
}
