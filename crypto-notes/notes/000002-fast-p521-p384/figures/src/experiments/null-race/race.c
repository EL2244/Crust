/* race A.so B.so symbol pairs : times one function, f(out, scalar), in two copies of the same shared object, by turns.
 * One line a pair: ticks of A, ticks of B, the sharing probe before and after, the clock probe (8000 cycles). */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include "../../../../bench/arch.h"
typedef int fn(unsigned char *, const unsigned char *);
static uint64_t probe(void) { window(2); uint64_t t = now(); window(WINDOW); return now() - t; }
int main(int argc, char **argv)
{
    if (argc < 5) return 1;
    fn *f[2]; long n = atol(argv[4]);
    for (int i = 0; i < 2; i++) if (!(f[i] = (fn *)dlsym(dlopen(argv[1 + i], RTLD_NOW | RTLD_LOCAL), argv[3]))) return 2;
    static unsigned char k[256][66], out[132]; uint32_t (*r)[5] = malloc(n * sizeof *r);
    srand48(getpid()); for (int i = 0; i < 256; i++) for (int j = 1; j < 66; j++) k[i][j] = lrand48();
    uint64_t before = probe();
    for (long i = 0; i < n; i++) {
        const unsigned char *s = k[lrand48() & 255];
        for (int j = 0; j < 2; j++) {                 /* each copy is first in every other pair; an untimed call warms it */
            int c = j ^ (i & 1); f[c](out, s);
            uint64_t t = now(); f[c](out, s); r[i][c] = now() - t;
        }
        r[i][2] = before; r[i][3] = before = probe();
        uint64_t t = now(); chain(100); r[i][4] = now() - t;
    }
    for (long i = 0; i < n; i++) printf("%u %u %u %u %u\n", r[i][0], r[i][1], r[i][2], r[i][3], r[i][4]);
}
