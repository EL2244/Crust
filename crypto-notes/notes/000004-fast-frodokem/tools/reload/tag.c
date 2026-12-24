/* tag: which address bits the way predictor of the L1 cache sees. Two lines in the same set point at each other,
 * and a chain of loads goes back and forth. It is slow if they have the same tag. A line of output names one
 * bit or two in which the addresses differ, for all cases that take 1.5 times as long as the median case. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <x86intrin.h>

enum { LOW = 12, HIGH = 40, LOADS = 100000, TRIES = 20 };

static void **map(uint64_t address) {
    void **p = mmap((void *)address, 4096, PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_POPULATE, -1, 0);
    if (p != (void *)address) perror("mmap"), exit(1);
    return p;
}

static int order(const void *a, const void *b) { return (*(double *)a > *(double *)b) - (*(double *)a < *(double *)b); }

int main(void) {
    const uint64_t base = 1ul << 45;
    static double ticks[HIGH][HIGH], sorted[HIGH * HIGH];
    int count = 0;
    void **a = map(base);
    /* A pair has both bits below 28; single bits go up to HIGH. */
    for (int i = LOW; i < HIGH; i++)
        for (int j = i; j < (i < 28 ? 28 : i + 1); j++) {
            void **b = map(base ^ 1ul << i ^ (uint64_t)(j != i) << j);
            a[64] = &b[64], b[64] = &a[64];
            ticks[i][j] = 1e9;
            for (int t = 0; t < TRIES; t++) {
                void **p = a[64];
                uint64_t start = __rdtsc();
                for (int n = 0; n < LOADS; n++) __asm__ volatile("mov (%0), %0" : "+r"(p)::"memory");
                double took = (double)(__rdtsc() - start) / LOADS;
                ticks[i][j] = took < ticks[i][j] ? took : ticks[i][j];
            }
            sorted[count++] = ticks[i][j];
            munmap(b, 4096);
        }
    qsort(sorted, count, sizeof(double), order);
    printf("median of %d cases: %.2f ticks a load\n", count, sorted[count / 2]);
    for (int i = LOW; i < HIGH; i++)
        for (int j = i; j < HIGH; j++)
            if (ticks[i][j] > 1.5 * sorted[count / 2])
                i == j ? printf("bit %d: %.2f\n", i, ticks[i][j]) : printf("bits %d and %d: %.2f\n", i, j, ticks[i][j]);
}
