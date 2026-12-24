/* Core cycles: the time-stamp counter is scaled by a chain of dependent multiplications of three cycles each, timed
 * between the samples. Where WINDOW gives the reading of the benchmark program's sharing probe on an unshared core,
 * only samples between two such readings count, and the thread moves on from a core that stays shared. */
#include "../../arch.h"
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t random_word(void) {
  static uint64_t s = 88172645463325252;
  s ^= s << 13, s ^= s >> 7, s ^= s << 17;
  return s;
}
static int less(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : *(double *)a > *(double *)b; }
static double products(void) { /* ticks for 6,000 cycles */
  uint64_t a = now(), y = 3;
  for (int j = 0; j < 250; j++) __asm__ volatile(".rept 8\n\timulq %0, %0\n\t.endr" : "+r"(y));
  return now() - a;
}
static double sharing(double scale) {
  uint64_t a = (after_call(), window(1), now());
  window(16);
  return (now() - a) / scale * 6000;
}
static void move_on(void) {
  static cpu_set_t all, one;
  int core;
  if (!CPU_COUNT(&all)) sched_getaffinity(0, sizeof all, &all);
  do core = random() % CPU_SETSIZE; while (!CPU_ISSET(core, &all));
  CPU_ZERO(&one);
  CPU_SET(core, &one);
  sched_setaffinity(0, sizeof one, &one);
}
/* unshared surveys the allowed cores for the value of WINDOW. */
static inline double unshared(void) {
  static double w[4000];
  for (int i = 0; i < 40000; i++) {
    double x = sharing(products());
    if (i % 500 == 0) move_on();
    if (i % 10 == 0 || x > w[i / 10]) w[i / 10] = x;
  }
  qsort(w, 4000, sizeof *w, less);
  return w[80];
}

/* cycles gives the first decile over samples of f(x), which leaves out those disturbed by a neighbour. */
static double cycles(void (*f)(void *), void *x, int samples) {
  static double t[2][4001];
  double best = getenv("WINDOW") ? atof(getenv("WINDOW")) : 0;
  for (int i = -samples / 4, missed = 0; i < samples; i++) {
    double scale = products(), before = best ? sharing(scale) : 0;
    uint64_t b = now();
    f(x);
    uint64_t c = now();
    double after = best ? sharing(scale) : 0;
    if (before > 1.08 * best || after > 1.08 * best || before < .92 * best || after < .92 * best) {
      if (++missed % 100 == 0) move_on();
      i--;
    } else if (i >= 0) t[0][i] = scale, t[1][i] = c - b;
  }
  for (int k = 0; k < 2; k++) qsort(t[k], samples, sizeof(double), less);
  return t[1][samples / 10] / t[0][samples / 10] * 6000;
}
