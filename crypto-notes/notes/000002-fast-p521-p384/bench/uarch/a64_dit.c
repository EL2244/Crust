/* a64_dit.c: what PSTATE.DIT costs, around two loops and in whole calls of the C implementation.
 *   make -C ../../code/small OUT=$PWD/build $PWD/build/libfastp.a
 *   cc -O2 -I../../code/small/c -o build/a64_dit a64_dit.c build/libfastp.a && taskset -c 3 build/a64_dit */
#include <stdio.h>
#include <stdlib.h>
#include "fastp.h"
#define SET "mrs %0, s3_3_c4_c2_5\n .inst 0xd503415f\n" /* the bit as it was; msr dit, #1 */
#define SB ".inst 0xd50330ff"
static inline uint64_t now(void) { uint64_t t; __asm__ volatile("isb; mrs %0, cntvct_el0; isb" : "=r"(t)::"memory"); return t; }
/* a chain that hides other work, and independent additions that fill the core */
__attribute__((noinline)) static void chain(void) { __asm__ volatile(".rept 200\n add x9, x9, x9, lsr #3\n .endr" ::: "x9", "memory"); }
__attribute__((noinline)) static void full(void) { __asm__ volatile(".rept 400\n add x9, x13, #1\n add x10, x13, #2\n add x11, x13, #3\n add x12, x13, #4\n .endr" ::: "x9", "x10", "x11", "x12", "memory"); }
#define AROUND(name, enter, leave) \
    static void name(void (*work)(void)) { for (int i = 0; i < 1000; i++) { uint64_t was; \
        __asm__ volatile(enter : "=r"(was)::"memory"); work(); __asm__ volatile(leave ::"r"(was) : "memory"); } }
AROUND(bare, "mov %0, #0", "")
AROUND(set, SET, "msr s3_3_c4_c2_5, %0")
AROUND(set_dsb, SET "dsb nsh\n isb", "msr s3_3_c4_c2_5, %0")
AROUND(set_sb, SET SB, "msr s3_3_c4_c2_5, %0")

static fastp_curve curve[3]; /* as detected, without the bit, as detected again */
static fastp_work w;
static uint8_t d[66], k[66], e[64], q[132], out[132];
static int call(int op, const fastp_curve *c) {
    return op == 0 ? fastp_public_key(c, &w, out, k) : op == 1 ? fastp_ecdh(c, &w, out, k, q, e) : fastp_sign(c, &w, out, d, k, e, 48);
}
static int less(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : 1; }

int main(void) {
    unsigned cpu = fastp_cpu();
    uint64_t hz;
    if (!(cpu & FASTP_DIT)) return puts("no DIT here"), 1;
    __asm__ volatile("mrs %0, s3_3_c4_c2_5" : "=r"(hz));
    if (hz) return puts("the bit is set already"), 1;
    __asm__("mrs %0, cntfrq_el0" : "=r"(hz));
    void (*const around[])(void (*)(void)) = {bare, set, set_dsb, set_sb};
    for (int l = 0; l < 2; l++) { /* the fastest of 300 runs of 1,000 */
        uint64_t best[4] = {-1, -1, -1, -1};
        for (int r = 0; r < 300; r++)
            for (int a = 0; a < 3 + !!(cpu & FASTP_SB); a++) {
                uint64_t t = now();
                around[a](l ? full : chain);
                if ((t = now() - t) < best[a]) best[a] = t;
            }
        for (int a = 0; a < 3 + !!(cpu & FASTP_SB); a++)
            printf("%s,%s,%.1f,%.1f\n", l ? "independent additions" : "chain", (char *[]){"bare", "set and restored", "with dsb and isb", "with sb"}[a],
                   best[a] * 1e6 / hz, ((double)best[a] - best[0]) * 1e6 / hz);
    }
    for (int i = 0; i < 66; i++) d[i] = rand(), k[i] = rand(), e[i % 64] = rand();
    d[0] = k[0] = 1;
    for (int portable = 0; portable < 2; portable++)
        for (int bits = 384; bits <= 521; bits += 137) { /* the barrier runs with and without the bit; medians of 401 rounds by turns */
            unsigned with = portable ? cpu & (FASTP_DIT | FASTP_SB) : cpu;
            for (int c = 0; c < 3; c++)
                if (fastp_init(curve + c, &w, bits, c == 1 ? with & ~FASTP_DIT : with)) return 1;
            if (fastp_public_key(curve, &w, q, d)) return 1;
            for (int op = 0; op < 3; op++) {
                enum { N = 401 };
                static double t[3][N];
                for (int r = 0; r < N; r++)
                    for (int i = 0; i < 3; i++) {
                        int c = (i + r) % 3, bad = call(op, curve + c);
                        uint64_t s = now();
                        for (int n = 0; n < 4; n++) bad |= call(op, curve + c);
                        t[c][r] = (now() - s) * 1e9 / hz / 4;
                        if (bad) return 1;
                    }
                for (int c = 0; c < 3; c++) qsort(t[c], N, sizeof **t, less);
                for (int c = 0; c < 3; c++)
                    printf("P-%d %s %s,%s,%.1f,%.1f\n", bits, (char *[]){"[k]G", "ECDH", "signing"}[op], portable ? "portable" : "as detected",
                           (char *[]){"set", "left clear", "set (second curve structure)"}[c], t[c][N / 2], t[c][N / 2] - t[1][N / 2]);
            }
        }
}
