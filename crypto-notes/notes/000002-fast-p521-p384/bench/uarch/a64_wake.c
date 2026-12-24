/* a64_wake.c: does vector work start slowly after a pause, and does it slow the scalar work that follows?
 *   cc -O2 -mgeneral-regs-only -o a64_wake a64_wake.c && taskset -c 3 ./a64_wake > results/wake-CORE.csv
 * After a gap of scalar work or of sleep, blocks of 4,000 vector instructions on constant registers are timed one by one; after a burst of vector
 * work, blocks of 2,000 dependent additions.  Medians of many rounds, in cycles of the undisturbed chain of additions.
 *   ./a64_wake MILLISECONDS   watches steady FMA code: the share of blocks of 40,000 instructions by their rate, beside the machine's load. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <sys/auxv.h>
static inline uint64_t now(void) { uint64_t t; __asm__ volatile("isb; mrs %0, cntvct_el0; isb" : "=r"(t)::"memory"); return t; }
static double one[4] __attribute__((aligned(64))) = {1, 1, 1, 1};
static void chain(long n) { uint64_t a = 1, b = 3; __asm__ volatile(".p2align 6; 1: .rept 20; add %0, %0, %2; .endr; subs %1, %1, 1; b.ne 1b" : "+r"(a), "+r"(n) : "r"(b) : "cc"); }
#define EACH(F) F(0) F(1) F(2) F(3) F(4) F(5) F(6) F(7) F(16) F(17) F(18) F(19) F(20) F(21) F(22) F(23) F(24) F(25) F(26) F(27)
#define LOOP(name, start, F) static void name(long n) { __asm__ volatile(".arch_extension sve; " start ".p2align 6; 1:" EACH(F) "subs %0, %0, 1; b.ne 1b" : "+r"(n) : "r"(one) : "cc"); }
#define FMA(i) "fmla v" #i ".2d, v30.2d, v31.2d;"
#define MLA(i) "umlal v" #i ".2d, v30.2s, v31.2s;"
#define ZFMA(i) "fmla z" #i ".d, p0/m, z30.d, z31.d;"
#define ZMLA(i) "mla z" #i ".d, p0/m, z30.d, z31.d;"
LOOP(fma_neon, "ldr q30, [%1]; ldr q31, [%1];", FMA)
LOOP(umlal_neon, "ldr q30, [%1]; ldr q31, [%1];", MLA)
LOOP(fma_sve, "ptrue p0.d; ld1d {z30.d}, p0/z, [%1]; ld1d {z31.d}, p0/z, [%1];", ZFMA)
LOOP(mla_sve, "ptrue p0.d; ld1d {z30.d}, p0/z, [%1]; ld1d {z31.d}, p0/z, [%1];", ZMLA)
static int less(const void *a, const void *b) { return *(uint64_t *)a < *(uint64_t *)b ? -1 : 1; }
enum { BLOCKS = 40, ROUNDS = 101 };
static int watch(long ms) {
    uint64_t freq, end; long share[4] = {0}, n = 0, sum = 0; char load[32] = "?";
    FILE *f = fopen("/proc/loadavg", "r");
    if (f) { if (fscanf(f, "%31s", load) != 1) load[0] = 0; fclose(f); }
    __asm__("mrs %0, cntfrq_el0" : "=r"(freq));
    for (end = now() + ms * (freq / 1000); now() < end; n++) {
        uint64_t a = now(); chain(100);
        uint64_t b = now(); fma_neon(2000);
        long r = 2000 * (b - a) / (now() - b);                  /* hundredths of an instruction a cycle */
        share[r >= 360 ? 0 : r >= 300 ? 1 : r >= 230 ? 2 : 3]++; sum += 100000 / r;
    }
    /* time, load average of the machine, thousandths of the blocks at 3.6 or more, 3.0 to 3.6, 2.3 to 3.0, less; mean rate in hundredths */
    printf("%ld,%s,%ld,%ld,%ld,%ld,%ld\n", (long)time(0), load, 1000 * share[0] / n, 1000 * share[1] / n, 1000 * share[2] / n, 1000 * share[3] / n, 100000 * n / sum);
    return 0;
}
int main(int argc, char **argv) {
    if (argc > 1) return watch(atol(argv[1]));
    struct { const char *name; void (*f)(long); int sve; } kinds[] = {{"fma_neon", fma_neon, 0}, {"umlal_neon", umlal_neon, 0}, {"fma_sve", fma_sve, 1}, {"mla_sve", mla_sve, 1}};
    uint64_t freq, best = -1; __asm__("mrs %0, cntfrq_el0" : "=r"(freq));
    for (int i = 0; i < 200; i++) { uint64_t t = now(); chain(5000); t = now() - t; if (t < best) best = t; }
    long per_cycle = 100000 * 1000 / best;                      /* thousandths of a cycle a tick */
    printf("# %ld kHz by a chain of additions\nkind,before,microseconds,timed,block 1,2,3,5,10,20,40,lost in all\n", (long)(freq / 1000 * per_cycle / 1000));
    static uint64_t t[BLOCKS][ROUNDS];
    for (int k = 0; k < 4; k++) {
        if (kinds[k].sve && !(getauxval(AT_HWCAP) >> 22 & 1)) continue;
        for (int how = 0; how < 3; how++) for (long us = 10; us <= 10000; us *= 10) {
            for (int r = 0; r < ROUNDS; r++) {
                uint64_t end = now() + us * (freq / 1000) / 1000;
                if (how == 1) { struct timespec d = {0, us * 1000}; nanosleep(&d, 0); }
                else while (now() < end) how ? kinds[k].f(50) : chain(50);
                for (int b = 0; b < BLOCKS; b++) { uint64_t a = now(); if (how == 2) chain(100); else kinds[k].f(200); t[b][r] = now() - a; }
                if (how == 2) chain(100000);
            }
            printf("%s,%s,%ld,%s", kinds[k].name, how == 0 ? "scalar work" : how == 1 ? "sleep" : "vector work", us, how == 2 ? "2000 additions" : "4000 vector instructions");
            static const int show[] = {0, 1, 2, 4, 9, 19, 39};
            long lost = 0;
            for (int b = 0; b < BLOCKS; b++) qsort(t[b], ROUNDS, 8, less);
            for (int b = 0; b < BLOCKS; b++) lost += t[b][ROUNDS / 2] - t[BLOCKS - 1][ROUNDS / 2];
            for (int i = 0; i < 7; i++) printf(",%ld", (long)(t[show[i]][ROUNDS / 2] * per_cycle / 1000));
            printf(",%ld\n", lost * per_cycle / 1000);
        }
    }
}
