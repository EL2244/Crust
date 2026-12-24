/* CYCLES(name, call): prints the cycles one call takes, warm; ticks are converted to cycles by timing dependent additions. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef __APPLE__
#include <pthread.h>
__attribute__((constructor)) static void fast_core(void) { pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0); }
#endif

static inline uint64_t ticks(void) {
#if defined(__x86_64__)
  uint32_t a, d;
  __asm__ volatile("lfence\n\trdtsc\n\tlfence" : "=a"(a), "=d"(d) : : "memory");
  return (uint64_t)d << 32 | a;
#else
  uint64_t t;
  __asm__ volatile("isb\n\tmrs %0, cntvct_el0\n\tisb" : "=r"(t) : : "memory");
  return t;
#endif
}
static int by_value(const void *a, const void *b) { return *(const double *)a < *(const double *)b ? -1 : 1; }
static double cycles_per_tick(void) {
  double best = 0;
  for (int i = 0; i < 20; i++) {
    uint64_t x = 1, t = ticks();
    for (int j = 0; j < 20000; j++) {
#if defined(__x86_64__)
      __asm__ volatile(".rept 100\n\tadd %0, %0\n\t.endr" : "+r"(x));
#else
      __asm__ volatile(".rept 100\n\tadd %0, %0, %0\n\t.endr" : "+r"(x));
#endif
    }
    double r = 2e6 / (double)(ticks() - t);
    if (r > best) best = r;
  }
  return best;
}
#define CYCLES(name, call)                                          \
  do {                                                              \
    enum { SAMPLES = 41, CALLS = 400 };                             \
    double sample[SAMPLES], scale = cycles_per_tick();              \
    for (int i_ = 0; i_ < SAMPLES; i_++) {                          \
      uint64_t t_ = ticks();                                        \
      for (int j_ = 0; j_ < CALLS; j_++) { call; }                  \
      sample[i_] = (double)(ticks() - t_) * scale / CALLS;          \
    }                                                               \
    qsort(sample, SAMPLES, sizeof *sample, by_value);               \
    printf("%-44s %9.1f\n", name, sample[SAMPLES / 4]);             \
  } while (0)
