/* wait.c: single [k]G calls right behind a 256-bit instruction, after a pause.
 *
 *   wait WINDOW KEY.so...      (key.c; the name of a file says its curve)
 *
 * Each call follows 1 ms of dependent additions and a wipe of 256 bytes by 256-bit stores (WIDE=0: by 128-bit stores, as a control).
 * The functions take turns of ten calls, 1,000 each; a call counts if the window probe before the pause and after the call is within 8% of WINDOW.
 * Prints the width of the stores, the calls kept, the median in ns and the share of slow calls: 10 us over the fastest twentieth of the fastest function on the curve. */
#include <dlfcn.h>
#include <libgen.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "../arch.h"

enum { CALLS = 1000, MOST = 16 };
static double t[MOST][CALLS];
static int kept[MOST];
static double ns(void)
{
    struct timespec s;
    clock_gettime(CLOCK_MONOTONIC, &s);
    return s.tv_sec * 1e9 + s.tv_nsec;
}
static int quiet(double alone)
{
    uint64_t a = now();
    chain(100);
    uint64_t b = now();
    window(16);
    return (now() - b) * 8000.0 / (b - a) < 1.08 * alone;
}
static int less(const void *a, const void *b) { return *(const double *)a < *(const double *)b ? -1 : 1; }

int main(int argc, char **argv)
{
    int (*f[MOST])(uint8_t *, const uint8_t *), n = argc - 2, wide[MOST];
    double alone = atof(*++argv);
    int narrow = getenv("WIDE") && !atoi(getenv("WIDE"));
    static uint8_t k[66], P[132], buffer[256] __attribute__((aligned(64)));
    for (int i = 0; i < n && i < MOST; i++) {
        void *h = dlopen(argv[i + 1], RTLD_NOW | RTLD_LOCAL);
        if (!h || !(*(void **)&f[i] = dlsym(h, "public_key")))
            return fprintf(stderr, "wait: %s\n", dlerror()), 1;
        wide[i] = !!strstr(argv[i + 1] = basename(argv[i + 1]), "521");
    }
    for (int c = 0; c < CALLS / 10; c++)
        for (int j = 0; j < 10 * n; j++) {
            int i = j / 10;
            for (int b = 0; b < 66; b++)
                k[b] = random();
            k[0] &= wide[i] ? 0 : 0x7f;
            int before = quiet(alone);
            for (double end = ns() + 1e6; ns() < end;) {
                uint64_t x = 1;
                __asm__ volatile(".rept 1000\n add %0, %0\n .endr" : "+r"(x));
            }
            double a = ns(); /* nothing may stand between the wipe and the call */
            if (narrow)
                __asm__ volatile("vpxor %%xmm0, %%xmm0, %%xmm0\n .irp d, 0, 32, 64, 96, 128, 160, 192, 224\n vmovdqa %%xmm0, \\d(%0)\n vmovdqa %%xmm0, 16+\\d(%0)\n .endr"
                                 : : "r"(buffer) : "xmm0", "memory");
            else
                __asm__ volatile("vpxor %%xmm0, %%xmm0, %%xmm0\n .irp d, 0, 32, 64, 96, 128, 160, 192, 224\n vmovdqa %%ymm0, \\d(%0)\n .endr\n vzeroupper"
                                 : : "r"(buffer) : "xmm0", "memory");
            if (f[i](P, k))
                abort();
            a = ns() - a;
            if (before && quiet(alone))
                t[i][kept[i]++] = a;
        }
    double fast[2] = {1e99, 1e99};
    for (int i = 0; i < n; i++) {
        qsort(t[i], kept[i], sizeof **t, less);
        if (t[i][kept[i] / 20] < fast[wide[i]])
            fast[wide[i]] = t[i][kept[i] / 20];
    }
    for (int i = 0; i < n; i++) {
        int slow = 0;
        for (int c = 0; c < kept[i]; c++)
            slow += t[i][c] > fast[wide[i]] + 1e4;
        printf("%s,%d,%d,%.0f,%.3f\n", argv[i + 1], narrow ? 128 : 256, kept[i], t[i][kept[i] / 2], (double)slow / kept[i]);
    }
}
