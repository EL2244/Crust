/* mxcsr.c: does the time of vector multiplications depend on their operands?
 *
 * Operands are in registers; a call is 8 bursts of 16 multiplications into 8 registers, each burst
 * after an lfence.  The MXCSR word is loaded before the timed part.
 *
 *   cc -O2 mxcsr.c -o mxcsr
 *   taskset -c 3 ./mxcsr SEED CALLS KERNELS|all     CSV as reload.c: kernel, MXCSR word, ...
 *   taskset -c 3 ./mxcsr SEED CALLS frame           price of stmxcsr; ldmxcsr; body; ldmxcsr */
#include "uarch.h"
#include <setjmp.h>
#include <signal.h>

#define P(op, r, d, a, b) op " %%" r #a ",%%" r #b ",%%" r #d "\n"
#define EIGHT(op, r) P(op,r,8,0,1) P(op,r,9,1,2) P(op,r,10,2,3) P(op,r,11,3,4) P(op,r,12,4,5) P(op,r,13,5,6) P(op,r,14,6,7) P(op,r,15,7,0)
#define L(mov, r, i) mov " " #i "*64(%1),%%" r #i "\n"
#define Z(i) "vpxor %%xmm" #i ",%%xmm" #i ",%%xmm" #i "\n"
#define KERNEL(name, op, mov, r, extra)                                                     \
  static uint64_t name(const uint64_t *in, uint32_t word) {                                 \
    uint64_t t0, t1;                                                                        \
    __asm__ volatile(L(mov,r,0) L(mov,r,1) L(mov,r,2) L(mov,r,3) L(mov,r,4) L(mov,r,5) L(mov,r,6) L(mov,r,7) \
                     Z(8) Z(9) Z(10) Z(11) Z(12) Z(13) Z(14) Z(15) "ldmxcsr %0\n" : : "m"(word), "r"(in)); \
    t0 = ticks();                                                                           \
    __asm__ volatile(".rept 8\n lfence\n" EIGHT(op, r) EIGHT(op, r) ".endr\n" extra : : : "rax", "cc"); \
    t1 = ticks();                                                                           \
    __asm__ volatile("vzeroupper");                                                         \
    return t1 - t0;                                                                         \
  }
KERNEL(vpmuludq128, "vpmuludq", "vmovdqu", "xmm", "")
KERNEL(vpmuludq256, "vpmuludq", "vmovdqu", "ymm", "")
KERNEL(vpmuludq512, "vpmuludq", "vmovdqu64", "zmm", "")
KERNEL(vpmadd52_128, "vpmadd52luq", "vmovdqu", "xmm", "")
KERNEL(vpmadd52_256, "vpmadd52luq", "vmovdqu", "ymm", "")
KERNEL(vpmadd52_512, "vpmadd52luq", "vmovdqu64", "zmm", "")
KERNEL(fma128, "vfmadd231pd", "vmovdqu", "xmm", "")
KERNEL(fma256, "vfmadd231pd", "vmovdqu", "ymm", "")
KERNEL(fma512, "vfmadd231pd", "vmovdqu64", "zmm", "")
KERNEL(vpaddq256, "vpaddq", "vmovdqu", "ymm", "")
/* Positive control: one more lfence when the first operand is zero. */
KERNEL(control, "vpaddq", "vmovdqu", "ymm", "vmovq %%xmm0,%%rax\n test %%rax,%%rax\n jnz 1f\n lfence\n 1:")
typedef uint64_t kernel(const uint64_t *, uint32_t);
#define K(n, fp) {#n, n, fp}
static const struct { const char *name; kernel *f; int fp; } kernels[] = {
  K(vpmuludq128, 0), K(vpmuludq256, 0), K(vpmuludq512, 0), K(vpmadd52_128, 0), K(vpmadd52_256, 0), K(vpmadd52_512, 0),
  K(fma128, 1), K(fma256, 1), K(fma512, 1), K(vpaddq256, 0), K(control, 0)};

/* Integer kernels get these words as they are; FMA kernels get them, cut to 50 bits, as double-precision floating point. */
static const char *classes[] = {"random", "random2", "zero", "one", "small", "ones", "mask", "limb52", "limb28"};
enum { NCLASS = sizeof classes / sizeof *classes, SETS = 8 };
static uint64_t table[2][NCLASS][SETS][64] __attribute__((aligned(64))), input[64] __attribute__((aligned(64)));
static void make_tables(void) {
  for (int s = 0; s < SETS; s++)
    for (int i = 0; i < 64; i++) {
      uint64_t w[NCLASS] = {rnd(), rnd(), 0, 1, rnd() >> 56, -1ull, -(rnd() >> 63), rnd() >> 12, rnd() >> 36};
      for (int c = 0; c < NCLASS; c++) {
        double x = (double)(w[c] & ((1ull << 50) - 1));
        table[0][c][s][i] = w[c];
        memcpy(&table[1][c][s][i], &x, 8);
      }
    }
}

static sigjmp_buf missing;
static void on_sigill(int s) { (void)s; siglongjmp(missing, 1); }

/* 200 bodies in a row, each with or without the frame; the caller's word is given. */
#define BODY_NONE ""
#define BODY_SCALAR ".rept 100\n imul %%rax,%%rax\n .endr\n"
#define BODY_VECTOR ".rept 100\n vpmuludq %%ymm0,%%ymm0,%%ymm0\n .endr\n"
#define ROW(body, in, out) ({ uint64_t t = ticks();                                          \
  for (int i = 0; i < 200; i++) __asm__ volatile(in body out : "=m"(saved) : "m"(safe) : "rax", "xmm0"); \
  (ticks() - t) / 200.0; })
#define PRICE(name, body) do { double best[2] = {1e9, 1e9};                                  \
  for (int i = 0; i < calls; i++) { double a = ROW(body, "", ""), b = ROW(body, "stmxcsr %0\n ldmxcsr %1\n", "ldmxcsr %0\n"); \
    if (a < best[0]) best[0] = a;                                                            \
    if (b < best[1]) best[1] = b; }                                                          \
  printf("frame,%s,0x%x,%.1f,%.1f\n", name, word, best[0] * k, (best[1] - best[0]) * k); } while (0)
static void frame_price(int calls) {
  static const uint32_t words[] = {0x1f80, 0x1fa0, 0x1fbf};
  for (int w = 0; w < 3; w++) {
    uint32_t word = words[w], safe = 0x1fbf, saved; double k = calibrate();
    _mm_setcsr(word);
    PRICE("empty", BODY_NONE); PRICE("scalar", BODY_SCALAR); PRICE("vector", BODY_VECTOR);
  }
}

int main(int argc, char **argv) {
  if (argc < 4) return fprintf(stderr, "usage: mxcsr SEED CALLS KERNELS|all|frame\n"), 2;
  static const uint32_t words[] = {0x1f80, 0x1fa0, 0x1fbf};
  int calls = atoi(argv[2]);
  seed(atoi(argv[1]));
  if (!strcmp(argv[3], "frame")) return frame_price(calls), 0;
  make_tables();
  signal(SIGILL, on_sigill);
  struct sample *v = malloc(4 * calls * sizeof *v);
  for (volatile unsigned j = 0; j < sizeof kernels / sizeof *kernels; j++) {
    if (!listed(argv[3], kernels[j].name) || sigsetjmp(missing, 1)) continue; /* skips what the processor lacks */
    for (int w = 0; w < 3; w++) {
      for (int i = 0; i < 20000; i++) kernels[j].f(table[kernels[j].fp][0][0], words[w]); /* let the clock settle */
      double cycles_per_tick = calibrate();
      int n = 0;
      for (int wanted = 0; wanted < calls && n < 4 * calls; n++) {
        int c = rnd() % NCLASS, state = core_state(cycles_per_tick);
        memcpy(input, table[kernels[j].fp][c][rnd() % SETS], sizeof input);
        kernels[j].f(input, words[w]);
        uint64_t t = kernels[j].f(input, words[w]);
        v[n] = (struct sample){t * cycles_per_tick, c, state == core_state(cycles_per_tick) ? state : MIXED};
        wanted += seek_core(v[n].state);
      }
      char label[80];
      snprintf(label, sizeof label, "%s,0x%x", kernels[j].name, words[w]);
      _mm_setcsr(0x1f80);
      report(label, v, n, classes, NCLASS, 10);
    }
  }
}
