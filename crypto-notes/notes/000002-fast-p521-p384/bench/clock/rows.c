/* rows.c: cycles of a 6 x 6 word product by how its carry chains are opened. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <x86intrin.h>
void rows_adx(uint64_t, void *), rows_add(uint64_t, void *), rows_clc(uint64_t, void *), rows_xor(uint64_t, void *);
static uint64_t now(void) { _mm_lfence(); uint64_t t = __rdtsc(); _mm_lfence(); return t; }
static void chain(uint64_t n) { uint64_t a = 1, b = 3; __asm__ volatile(".p2align 6; 1: .rept 80; add %2, %0; .endr; dec %1; jnz 1b" : "+r"(a), "+r"(n) : "r"(b)); }
/* slower when the other hardware thread is awake (see clock.c) */
static void window(uint64_t n) { double x = 1.2345e200, t; __asm__ volatile(".p2align 6; 1: movsd %2, %1; .rept 8; sqrtsd %1, %1; .endr; .rept 150; nop; .endr; dec %0; jnz 1b" : "+r"(n), "=&x"(t) : "m"(x)); }
static int cmp(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
int main(int argc, char **argv)
{
    static uint64_t area[4096] __attribute__((aligned(64))); /* room below for a signal frame */
    uint64_t *m = area + 2048, want[12] = {0};
    if (argc < 2) return fputs("usage: rows CORE (needs BMI2 and ADX)\n", stderr), 1;
    unsigned ea, eb = 0, ec, ed;
    if (!__get_cpuid_count(7, 0, &ea, &eb, &ec, &ed) || !(eb & bit_BMI2) || !(eb & bit_ADX)) return fputs("rows: this processor lacks BMI2 or ADX\n", stderr), 1;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(atoi(argv[1]), &set);
    if (sched_setaffinity(0, sizeof set, &set)) return fprintf(stderr, "rows: cannot run on core %s\n", argv[1]), 1;
    srand48(now());
    for (int i = 0; i < 16; i++) m[i] = (uint64_t)mrand48() << 32 ^ (uint32_t)mrand48();
    for (int i = 0; i < 6; i++) {
        unsigned __int128 c = 0;
        for (int j = 0; j < 6; j++) c += (unsigned __int128)m[j] * m[8 + i] + want[i + j], want[i + j] = c, c >>= 64;
        want[i + 6] = c;
    }
    struct { const char *name; void (*f)(uint64_t, void *); } forms[] = {{"adcx and adox", rows_adx}, {"add then adc", rows_add}, {"clc then adc", rows_clc}, {"xor then adc", rows_xor}};
    enum { N = 100000 };
    static double t[4][N], w[4][N], u[4][N], v[N], x[N];
    for (int i = 0; i < N; i++)
        for (int f = 0; f < 4; f++) {
            uint64_t z = now(); window(8); uint64_t a = now(); forms[f].f(400, m); uint64_t b = now(); chain(100); uint64_t c = now(); window(8);
            uint64_t w1 = a - z, w2 = now() - c;
            t[f][i] = (double)(b - a - 45) / (c - b - 45) * 8000 / 400, w[f][i] = w1 > w2 ? w1 : w2, u[f][i] = c - b;
            if (memcmp(m + 16, want, 96)) return fprintf(stderr, "rows: wrong product: %s\n", forms[f].name), 1;
        }
    puts("form,n,p10,q1,median");
    memcpy(v, w[0], sizeof v), qsort(v, N, 8, cmp), memcpy(x, u[0], sizeof x), qsort(x, N, 8, cmp); /* alone, at the full clock */
    for (int f = 0, n; f < 4; f++) {
        for (int i = n = 0; i < N; i++) if (w[f][i] < v[N / 100] * 1.12 && u[f][i] < x[N / 100] * 1.02) t[f][n++] = t[f][i];
        qsort(t[f], n, 8, cmp), printf("%s,%d,%.2f,%.2f,%.2f\n", forms[f].name, n, t[f][n / 10], t[f][n / 4], t[f][n / 2]);
    }
}
