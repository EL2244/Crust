/* decode.c SECONDS: core cycles for three vector instructions, by the size of the loop that holds them.
 * Prints one line a sample: bits, bytes of the loop, cycles a triple, window probe before and after. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "decode.h"
static uint64_t buf[256] __attribute__((aligned(4096)));
static inline uint64_t now(void) { uint32_t lo, hi; __asm__ volatile("lfence; rdtsc; lfence" : "=a"(lo), "=d"(hi)::"memory"); return (uint64_t)hi << 32 | lo; }
static __attribute__((noinline)) void chain(uint64_t n) { uint64_t a = 1, b = 3; __asm__ volatile(".p2align 6; 1: .rept 80; add %2, %0; .endr; dec %1; jnz 1b" : "+r"(a), "+r"(n) : "r"(b)); }
static __attribute__((noinline)) void window(uint64_t n)
{ double x = 1.2345e200, t; __asm__ volatile(".p2align 6; 1: movsd %2, %1; .rept 8; sqrtsd %1, %1; .endr; .rept 150; nop; .endr; dec %0; jnz 1b" : "+r"(n), "=&x"(t) : "m"(x)); }
static double tick, win; /* ticks a core cycle (difference of two chains, so that the cost of timing cancels); cycles of the window probe */
static void probe(void)
{ chain(2); uint64_t a = now(); chain(25); uint64_t b = now(); chain(75); uint64_t c = now(); window(2); uint64_t d = now(); window(8); uint64_t e = now();
  tick = ((double)(c - b) - (double)(b - a)) / 4000; win = (e - d) / tick; }
int main(int argc, char **argv)
{
    int n = sizeof loops / sizeof *loops; uint64_t end = now() + (uint64_t)(atof(argv[1]) * 2.5e9); srand(now());
    while (now() < end) {
        int k = rand() % n; long reps = 30000 / loops[k].triples + 1;
        for (uint64_t t = now(); now() - t < 4000000;) loops[k].f(reps, buf);   /* 1.5 ms: the clock settles at its level */
        for (int j = 0; j < 12; j++) {
            probe(); double w0 = win, t0 = tick;
            loops[k].f(4, buf);
            uint64_t a = now(); loops[k].f(reps, buf); uint64_t b = now();
            probe();
            if (t0 / tick < 1.01 && tick / t0 < 1.01) printf("%d %d %.4f %.0f %.0f\n", loops[k].bits, 20 * loops[k].triples, (b - a) * 2 / (tick + t0) / reps / loops[k].triples, w0, win);
        }
    }
}
