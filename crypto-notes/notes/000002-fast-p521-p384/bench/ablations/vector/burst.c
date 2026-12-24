/* An adapter (../../adapter.h) whose one operation is a call of a kernel, for the experiment hold of ../../clock/counted.  Load it as burst.so:NAME:TURNS:KERNEL.so:STATE.
 * Without the last two it is a control, TURNS dependent scalar additions. */
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "adapter.h"
struct burst { struct bench_lib lib; struct bench_op op; void (*f)(void *, long); long turns; char name[99], memory[1 << 16] __attribute__((aligned(4096))); };
static void chain(void *memory, long n) { long x = 1; while (n--) __asm__ volatile("add %0, %0" : "+r"(x)); }
static void *prepare(const struct bench_op *op, const struct bench_input *in, size_t n) { return (void *)op->priv; }
static int run(void *state, size_t i) { struct burst *b = state; b->f(b->memory, b->turns); return 0; }
static size_t result(void *state, size_t j, uint8_t *out) { return 0; }
const struct bench_lib *bench_open(const char *arg)
{
    struct burst *b = aligned_alloc(4096, sizeof *b);
    char kernel[999], state[999];
    b->f = chain;
    if (sscanf(arg, "%98[^:]:%ld:%998[^:]:%998s", b->name, &b->turns, kernel, state) == 4) {
        void *h = dlopen(kernel, RTLD_NOW | RTLD_LOCAL);
        FILE *f = fopen(state, "r");
        if (!h || !f || !fread(b->memory, 1, sizeof b->memory, f)) return NULL;
        fclose(f);
        b->f = (void (*)(void *, long))dlsym(h, "call_kernel");
    }
    b->op = (struct bench_op){"P-384", "mul_base", "", "", 1, 1, prepare, run, result, NULL, b};
    b->lib = (struct bench_lib){BENCH_ABI, b->name, "", 1, &b->op};
    return &b->lib;
}
