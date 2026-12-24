/* sibling LIBRARY 'OPERATION' LOAD   repeated calls, as in solo.c, while the other thread of the core runs LOAD:
 *   idle    nothing
 *   chain   one chain of dependent additions
 *   wide    eight such chains
 *   sort    qsort of 1024 pseudo-random numbers
 *   same    the same operation
 * speed is the speed of the load beside the calls, in % of its speed alone on the core.
 * The clock is read only beside an idle thread, where nothing delays the chain that measures it.
 * A block counts only if both threads ran our code for 98% of it, or for idle only between two idle readings
 * (clock.h). Exit 3 if under a third of the blocks count. */
#include "clock.h"
#include <math.h>
#include <pthread.h>
#include <sched.h>

#ifdef __x86_64__
#define TWICE(n) "add %" #n ", %" #n "\n"
#else
#define TWICE(n) "add %" #n ", %" #n ", %" #n "\n"
#endif

/* The other hardware thread of this core. */
static int other_thread(void) {
    char path[99];
    int cpu = sched_getcpu(), a, b;
    snprintf(path, sizeof path, "/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list", cpu);
    FILE *f = fopen(path, "r");
    if (!f || fscanf(f, "%d%*c%d", &a, &b) != 2) {
        fputs("this core has one thread\n", stderr);
        exit(2);
    }
    fclose(f);
    return a == cpu ? b : a;
}

static library l;
static int op;
static volatile _Alignas(64) uint64_t done; /* passes of the load */

static void *run_load(void *name) {
    uint64_t a = 1, b = 1, c = 1, d = 1, e = 1, f = 1, g = 1, h = 1;
    if (!strcmp(name, "same"))
        for (;; done++) l.op(op);
    if (!strcmp(name, "sort"))
        for (;; done++) {
            static double v[1024];
            for (int i = 0; i < 1024; i++) v[i] = (a = a * 6364136223846793005u + 1) >> 32;
            qsort(v, 1024, sizeof *v, by_value);
        }
    if (!strcmp(name, "chain"))
        for (;; done++) __asm__ volatile(".rept 200\n" TWICE(0) ".endr" : "+r"(a));
    for (;; done++)
        __asm__ volatile(".rept 50\n" TWICE(0) TWICE(1) TWICE(2) TWICE(3) TWICE(4) TWICE(5) TWICE(6) TWICE(7) ".endr"
                         : "+r"(a), "+r"(b), "+r"(c), "+r"(d), "+r"(e), "+r"(f), "+r"(g), "+r"(h));
    return NULL;
}

static double cpu_us(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock, &t)) abort();
    return t.tv_sec * 1e6 + t.tv_nsec / 1e3;
}

int main(int argc, char **argv) {
    char *load_name = argc == 4 ? argv[3] : "";
    int busy = strcmp(load_name, "idle");
    if (busy && strcmp(load_name, "chain") && strcmp(load_name, "wide") && strcmp(load_name, "sort") &&
        strcmp(load_name, "same")) {
        fputs("usage: sibling LIBRARY OPERATION idle|chain|wide|sort|same\n", stderr);
        return 2;
    }
    l = load(argv[1]);
    op = find(&l, argv[2]);
    setenv("GATE", "1", 1);
    clock_init();
    int calls = 0, n = 0, kept = 0;
    clockid_t mine = CLOCK_THREAD_CPUTIME_ID, its = mine;
    double alone = 0, steps = 0, spent = 0;
    if (busy) {
        gate = 0;
        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(other_thread(), &set);
        pthread_attr_t attr;
        pthread_t thread;
        if (pthread_attr_init(&attr) || pthread_attr_setaffinity_np(&attr, sizeof set, &set) ||
            pthread_create(&thread, &attr, run_load, load_name) || pthread_getcpuclockid(thread, &its))
            abort();
        for (int i = 0; i < 10; i++) {
            uint64_t t = ticks(), before = done;
            usleep(20000);
            alone = fmax(alone, (done - before) / (double)(ticks() - t));
        }
    }
    uint64_t start = ticks();
    for (; ticks() - start < 150e3 * ticks_per_us; calls++) l.op(op);
    int part = calls / 3000 + 1, parts = calls / 75 / part + 1;
    static double each[64], us[999], ghz[999];
    for (start = ticks(); (ticks() - start < 200e3 * ticks_per_us || n < 9) && n < 999; n++) {
        int ok = idle();
        uint64_t first = ticks(), before = done;
        double a = cpu_us(mine), b = cpu_us(its);
        for (int p = 0; p < parts; p++) {
            uint64_t t = ticks();
            for (int j = 0; j < part; j++) l.op(op);
            each[p] = (ticks() - t) / ticks_per_us / part;
        }
        a = cpu_us(mine) - a, b = cpu_us(its) - b;
        uint64_t all = ticks() - first, more = done - before;
        us[kept] = quantile(each, parts, 0.5);
        ghz[kept] = core_ghz();
        if (idle() && ok && fmin(a, b) >= 0.98 * all / ticks_per_us) kept++, steps += more, spent += all;
    }
    if (3 * kept < n) _exit(3);
    printf("%s %s %s us %.3f speed %.1f GHz %.2f kept %d/%d\n", load_name, l.label, argv[2], quantile(us, kept, 0.5),
           busy ? 100 * steps / spent / alone : NAN, busy ? NAN : quantile(ghz, kept, 0.5), kept, n);
    fflush(stdout);
    _exit(0);
}
