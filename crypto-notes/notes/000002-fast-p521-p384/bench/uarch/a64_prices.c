/* a64_prices.c: times the loops of a64_prices.py on one AArch64 core.
 *
 *   python3 a64_prices.py build && cc -O2 -o build/a64_prices a64_prices.c build/a64_prices.S -I build
 *   taskset -c 3 build/a64_prices [REGEX] > results/prices-CORE.csv
 *
 * Cycles come from the cycle counter through perf_event_open where the kernel allows it, else from the generic timer
 * converted by a loop of dependent additions (one cycle each); the header says which.  Each loop is timed nine times,
 * in runs of at least two million cycles, and the fastest run counts.  Only constant registers are used: nothing looks for a
 * dependence of time on data. */
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <regex.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/syscall.h>
#include <unistd.h>

struct test { const char *name, *mode, *needs; long per_iter; void (*fn)(long, void *); };
#include "a64_tests.h"

static int pmu = -1;
static double ticks_per_cycle = 1;
static uint64_t timer(void) { uint64_t t; __asm__ volatile("isb; mrs %0, cntvct_el0; isb" : "=r"(t)::"memory"); return t; }
static uint64_t now(void) {
    if (pmu >= 0) { uint64_t c; if (read(pmu, &c, 8) == 8) return c; }
    return timer();
}
/* 80 n dependent additions. */
static __attribute__((noinline)) void chain(long n) {
    uint64_t a = 1, b = 3;
    __asm__ volatile(".p2align 6; 1: .rept 80; add %0, %0, %2; .endr; subs %1, %1, 1; b.ne 1b" : "+r"(a), "+r"(n) : "r"(b) : "cc");
}
static double cycles_of(void (*fn)(long, void *), long n, void *buf) {
    double best = 1e300;
    for (int r = 0; r < 9; r++) {
        uint64_t t = now(); fn(n, buf); t = now() - t;
        if (t < best) best = t;
    }
    return best / ticks_per_cycle;
}
static void chain_fn(long n, void *buf) { (void)buf; chain(n); }
static int has(const char *needs) {
    unsigned long h = getauxval(AT_HWCAP), h2 = getauxval(AT_HWCAP2);
    if (!*needs) return 1;
    if (!strcmp(needs, "sha3")) return !!(h & (1ul << 17));
    if (!strcmp(needs, "sve")) return !!(h & (1ul << 22));
    if (!strcmp(needs, "sve2")) return (h & (1ul << 22)) && (h2 & (1ul << 1));
    return 0;
}
static void header(const char *clock) {
    char line[256], midr[64] = "?";
    FILE *f = fopen("/sys/devices/system/cpu/cpu0/regs/identification/midr_el1", "r");
    if (f) { if (fgets(midr, sizeof midr, f)) midr[strcspn(midr, "\n")] = 0; fclose(f); }
    unsigned long h = getauxval(AT_HWCAP), h2 = getauxval(AT_HWCAP2);
    printf("# midr %s, hwcap %#lx, hwcap2 %#lx, dit %d, sve %d, sve2 %d, clock %s, cpu %d\n", midr, h, h2, !!(h & (1ul << 24)),
           !!(h & (1ul << 22)), !!(h2 & (1ul << 1)), clock, sched_getcpu());
    if (h & (1ul << 22)) { long vl; __asm__(".arch_extension sve\n rdvl %0, #1" : "=r"(vl)); printf("# sve vector length %ld bits\n", 8 * vl); }
    f = fopen("/proc/cpuinfo", "r");
    int seen = 0;
    while (f && fgets(line, sizeof line, f) && seen < 2)
        if (!strncmp(line, "CPU part", 8) || !strncmp(line, "CPU implementer", 15)) { printf("# %s", line); seen++; }
    if (f) fclose(f);
}
int main(int argc, char **argv) {
    regex_t re; int filter = argc > 1 && !regcomp(&re, argv[1], REG_EXTENDED | REG_NOSUB);
    static uint64_t buf[2048] __attribute__((aligned(4096)));
    for (int i = 0; i < 2048; i++) buf[i] = (uint64_t)buf;       /* ldr_chain follows a pointer to itself */
    struct perf_event_attr a; memset(&a, 0, sizeof a);
    a.size = sizeof a; a.type = PERF_TYPE_HARDWARE; a.config = PERF_COUNT_HW_CPU_CYCLES; a.exclude_kernel = 1; a.exclude_hv = 1;
    pmu = syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
    const char *clock = pmu >= 0 ? "cycle counter" : "generic timer and a chain of additions";
    if (pmu < 0) {      /* ticks per cycle from 80 n additions of one cycle */
        double best = 1e300;
        for (int r = 0; r < 20; r++) { uint64_t t = timer(); chain(20000); t = timer() - t; if (t < best) best = t; }
        ticks_per_cycle = best / (80.0 * 20000);
    }
    header(clock);
    printf("# chain of additions: %.3f cycles each\n", cycles_of(chain_fn, 20000, buf) / (80.0 * 20000));
    printf("test,mode,instructions,cycles_per_instruction,instructions_per_cycle\n");
    for (size_t i = 0; i < sizeof TESTS / sizeof *TESTS; i++) {
        const struct test *t = &TESTS[i];
        char full[128]; snprintf(full, sizeof full, "%s %s", t->name, t->mode);
        if (filter && regexec(&re, full, 0, 0, 0)) continue;
        if (!has(t->needs)) { printf("%s,%s,%ld,absent,\n", t->name, t->mode, t->per_iter); continue; }
        for (int k = 0; k < 2048; k++) buf[k] = (uint64_t)buf;  /* stores of earlier loops wrote over the pointers */
        long n = 1; t->fn(1, buf);
        while (cycles_of(t->fn, n, buf) < 2e6 && n < (1l << 30)) n *= 2;
        double c = cycles_of(t->fn, n, buf) / ((double)n * t->per_iter);
        printf("%s,%s,%ld,%.3f,%.3f\n", t->name, t->mode, t->per_iter, c, 1 / c);
        fflush(stdout);
    }
    return 0;
}
