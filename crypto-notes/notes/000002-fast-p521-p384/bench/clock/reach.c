/* reach CPU SECONDS [SIBLING]: how far behind a mispredicted return a 512-bit FMA still slows the core.  It is fetched and thrown away, never run.
 * A trial: 3 ms of scalar work, then for 5 ms one such return every 100 us, with n one-byte no-ops before the FMA; the clock is probed in between.
 * With SIBLING, a second thread of this process adds on that processor; without, trials count only if the core was alone.
 * With FENCE=1 in the environment an lfence stands among the no-ops: 0 to 5 before it, 0 to 11 between it and the FMA.
 * Prints no-ops, share of the probes after the first millisecond that took over 3% longer than before, their mean excess, and trials. */
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include "arch.h"

enum { MOST = 600, STEP = 8, N = MOST / STEP + 1, ROOM = 1024, AFTER = 12 };
static double tick; /* ticks a microsecond */
static void pin(int cpu) { cpu_set_t s; CPU_ZERO(&s); CPU_SET(cpu, &s); if (pthread_setaffinity_np(pthread_self(), sizeof s, &s)) exit(1); }
static void *busy(void *cpu) { pin((intptr_t)cpu); for (;;) chain(1000); return 0; }
static uint64_t took(void (*f)(uint64_t), uint64_t n) { uint64_t t = now(); f(n); return now() - t; }
static int less(const void *a, const void *b) { return *(uint64_t *)a < *(uint64_t *)b ? -1 : *(uint64_t *)a > *(uint64_t *)b; }

int main(int argc, char **argv)
{
    if (argc < 3) return 2;
    pthread_t other;
    int fence = getenv("FENCE") != 0, cases = fence ? 6 * AFTER : N;
    pin(atoi(argv[1]));
    uint8_t *code = mmap(0, N * ROOM, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    for (int i = 0; i < cases; i++) { /* call 1f; no-ops; vfmadd231pd zmm; ud2; 1: lea 2f, rax; mov rax, (rsp); clflush (rsp); mfence; ret; 2: ret */
        static const uint8_t fma[] = {0x62, 0xf2, 0xf5, 0x48, 0xb8, 0xc2, 0x0f, 0x0b},
            turn[] = {0x48, 0x8d, 0x05, 12, 0, 0, 0, 0x48, 0x89, 0x04, 0x24, 0x0f, 0xae, 0x3c, 0x24, 0x0f, 0xae, 0xf0, 0xc3, 0xc3};
        uint8_t *p = code + i * ROOM;
        int32_t fill = fence ? i / AFTER + 3 + i % AFTER : i * STEP, skip = fill + sizeof fma;
        memset(p, 0xcc, ROOM);
        *p = 0xe8, memcpy(p + 1, &skip, 4), memset(p + 5, 0x90, fill);
        if (fence) memcpy(p + 5 + i / AFTER, "\x0f\xae\xe8", 3);
        memcpy(p + 5 + fill, fma, sizeof fma), memcpy(p + 5 + skip, turn, sizeof turn);
    }
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    uint64_t t0 = now();
    static uint64_t w[4000];
    for (int i = 0; i < 4000; i++) window(1), w[i] = took(window, 8) * 1000 / took(chain, 25);
    clock_gettime(CLOCK_MONOTONIC, &b);
    tick = (now() - t0) / ((b.tv_sec - a.tv_sec) * 1e6 + (b.tv_nsec - a.tv_nsec) / 1e3);
    qsort(w, 4000, 8, less);
    double alone = getenv("WINDOW") ? atof(getenv("WINDOW")) : w[40];
    if (argc > 3) pthread_create(&other, 0, busy, (void *)(intptr_t)atoi(argv[3]));
    for (int i = 0; i < 4000; i++) w[i] = took(chain, 250);
    qsort(w, 4000, 8, less);
    printf("# scalar clock %.2f GHz\n", 20 * tick / w[1000]);
    static long low[N], probes[N], trials[N];
    static double more[N];
    srand48(t0);
    for (uint64_t end = now() + atof(argv[2]) * 1e6 * tick; now() < end;) {
        int i = lrand48() % cases, k = 0, shared = 0, l = 0, n = 0;
        uint64_t before[32], start = now(), next, t, sum = 0;
        while (now() - start < 3000 * tick) chain(4);
        while (k < 32) before[k++] = took(chain, 25);
        qsort(before, 32, 8, less);
        for (next = start = now(); (t = now()) - start < 5000 * tick;) {
            if (t >= next) ((void (*)(void))(code + i * ROOM))(), next += 100 * tick;
            uint64_t c = took(chain, 25);
            shared += took(window, 8) * 1000 / c > 1.15 * alone;
            if (t - start > 1000 * tick) n++, l += c > 1.03 * before[8], sum += c < 2 * before[8] ? c : 2 * before[8];
            chain(200);
        }
        if (argc > 3 || shared < n / 20) low[i] += l, probes[i] += n, more[i] += (double)sum / before[8] - n, trials[i]++;
    }
    printf("# window %.0f\n%s,share_slow,excess,trials\n", alone, fence ? "before,after" : "nops");
    for (int i = 0; i < cases; i++) printf(fence ? "%d,%d" : "%d", fence ? i / AFTER : i * STEP, i % AFTER), printf(",%.3f,%.4f,%ld\n", (double)low[i] / (probes[i] + !probes[i]), more[i] / (probes[i] + !probes[i]), trials[i]);
}
