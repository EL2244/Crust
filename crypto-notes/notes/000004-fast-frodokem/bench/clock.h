/* Timers shared by the timing programs. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <linux/perf_event.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#ifdef __x86_64__
#include <x86intrin.h>
static inline uint64_t ticks(void) {
    unsigned aux;
    _mm_lfence();
    uint64_t t = __rdtscp(&aux);
    _mm_lfence();
    return t;
}
#define DEPENDENT_PAIR "add %0, %0\n xor $5, %0"
enum { CHAIN = 4 };
#else
static inline uint64_t ticks(void) {
    uint64_t t;
    __asm__ volatile("isb; mrs %0, cntvct_el0; isb" : "=r"(t) : : "memory");
    return t;
}
#define DEPENDENT_PAIR "add %0, %0, %0\n eor %0, %0, #4"
enum { CHAIN = 40 }; /* the timer of Neoverse N1 ticks once in 20 cycles */
#endif

static double ticks_per_us, timer_cost = 1e9;
static int counter = -1;

/* The microseconds that k thousand dependent one-cycle instructions take. */
static double chain(int k) {
    uint64_t a = 1, t = ticks();
    for (int i = 0; i < 10 * k; i++) __asm__ volatile(".rept 50\n" DEPENDENT_PAIR "\n.endr" : "+r"(a));
    return (ticks() - t) / ticks_per_us;
}

/* The clock of the core at this moment. */
static double core_ghz(void) {
    double a = chain(CHAIN), b = chain(CHAIN);
    return CHAIN / ((a < b ? a : b) - timer_cost);
}

/* User-mode cycles of this thread, or 0 without a counter. */
static uint64_t cycles(void) {
    uint64_t v = 0;
    if (counter >= 0 && read(counter, &v, 8) != 8) abort();
    return v;
}

/* With GATE set (cores with two threads): whether a loop that fills the integer ports runs within
 * 10% of the fewest cycles seen in this folder (idle.best), as it does beside an idle sibling. */
static int gate;
static double idle_best = 1e18;
static int idle(void) {
#ifdef __x86_64__
    for (int try = 0; gate && try < 2; try++) {
        uint64_t t = ticks();
        for (int i = 0; i < 40; i++)
            __asm__ volatile(".rept 50\n add %%r8, %%r8\n add %%r9, %%r9\n add %%r10, %%r10\n add %%r11, %%r11\n"
                             "xor %%rax, %%rcx\n xor %%rax, %%rdx\n .endr"
                             : : : "r8", "r9", "r10", "r11", "rcx", "rdx", "cc");
        double spent = (ticks() - t) / ticks_per_us * core_ghz();
        if (spent <= 1.1 * idle_best) return 1;
    }
#endif
    return !gate;
}

static int by_value(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}
static double quantile(double *v, int n, double q) {
    qsort(v, n, sizeof *v, by_value);
    return v[(int)(n * q)];
}

static void clock_init(void) {
    struct timespec a, b;
    double ns;
    clock_gettime(CLOCK_MONOTONIC, &a);
    uint64_t t = ticks();
    do {
        clock_gettime(CLOCK_MONOTONIC, &b);
        ns = (b.tv_sec - a.tv_sec) * 1e9 + (b.tv_nsec - a.tv_nsec);
    } while (ns < 5e7);
    ticks_per_us = (ticks() - t) / ns * 1e3;
    for (int i = 0; i < 100; i++) {
        double empty = chain(0);
        if (empty < timer_cost) timer_cost = empty;
    }
    struct perf_event_attr attr = {.size = sizeof attr, .config = PERF_COUNT_HW_CPU_CYCLES, .exclude_kernel = 1, .exclude_hv = 1};
    counter = syscall(SYS_perf_event_open, &attr, 0, -1, -1, 0);
    gate = getenv("GATE") != NULL;
    FILE *f = gate ? fopen("idle.best", "r") : NULL;
    if (gate && (!f || fscanf(f, "%lf", &idle_best) != 1)) {
        fputs("GATE needs the file idle.best, which ./solo calibrate writes\n", stderr);
        exit(2);
    }
    if (f) fclose(f);
}

/* A library of operations: a shared object with kb_setup, kb_n, kb_name and kb_op. */
typedef struct {
    char label[64];
    int n;
    const char *(*name)(int);
    void (*op)(int);
} library;

/* Its lines are labelled with the variable LABEL, or else with the name of the file. */
static library load(const char *path) {
    library l;
    void *h = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!h) {
        fprintf(stderr, "%s\n", dlerror());
        exit(1);
    }
    if (!dlsym(h, "kb_setup") || !dlsym(h, "kb_n") || !dlsym(h, "kb_name") || !dlsym(h, "kb_op")) {
        fprintf(stderr, "%s\n", dlerror());
        exit(1);
    }
    ((void (*)(void))dlsym(h, "kb_setup"))();
    l.n = ((int (*)(void))dlsym(h, "kb_n"))();
    l.name = (const char *(*)(int))dlsym(h, "kb_name");
    l.op = (void (*)(int))dlsym(h, "kb_op");
    const char *file = strrchr(path, '/');
    snprintf(l.label, sizeof l.label, "%s", getenv("LABEL") ? getenv("LABEL") : file ? file + 1 : path);
    if (strstr(l.label, ".so")) *strstr(l.label, ".so") = 0;
    return l;
}

/* The index of the operation of that name. Exits if there is none. */
static int find(const library *l, const char *name) {
    for (int i = 0; i < l->n; i++)
        if (!strcmp(l->name(i), name)) return i;
    fprintf(stderr, "%s has no operation %s\n", l->label, name);
    exit(2);
}
