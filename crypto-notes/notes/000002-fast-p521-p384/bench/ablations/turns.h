/* turns.h: times forms of a call by turns in one process, with the probes of the benchmark program (../README.md).
 * A program adds its forms with turn() and calls turns(). Each form gives one line for each scenario: comparison, curve,
 * backend, op, form, base, scenario, cycles, ns, ratio of times, how. All are lower quartiles over the blocks that ran
 * on an unshared core. WINDOW: the reading of the sharing probe on an unshared core (surveyed if unset; 0 where cores
 * have one thread). ROUNDS: blocks of each form. */
#define _GNU_SOURCE
#include "../arch.h"
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

enum { MOST_TURNS = 400, MOST_ROUNDS = 2000 };
typedef struct turn {
  char comparison[24], curve[8], backend[24], op[24], form[64], how[120];
  const struct turn *base;
  void (*call)(void *);  /* what is timed */
  void (*flush)(void *); /* flushes the data of the call with flush_bytes; if null, the form is timed warm only */
  uint64_t (*part)(void *); /* if set, the ticks of the last call that count, in place of all */
  void *arg;
  int calls;             /* in a warm block */
  int settle;            /* microseconds of calls before it, for forms that change the clock */
  double units;          /* of which one call does so many; the line gives the time of one */
  double ticks[MOST_ROUNDS], cycles[MOST_ROUNDS], ns;
} turn_t;
static turn_t all_turns[MOST_TURNS];
static int turn_count;

/* turn adds a form; a null base makes it its own. The caller may set how, flush, part, calls, settle and units. */
static turn_t *turn(const char *comparison, int bits, const char *backend, const char *op, const char *form,
    const turn_t *base, void (*call)(void *), void *arg) {
  if (turn_count == MOST_TURNS) abort();
  turn_t *t = &all_turns[turn_count++];
  snprintf(t->comparison, sizeof t->comparison, "%s", comparison);
  snprintf(t->curve, sizeof t->curve, "P-%d", bits);
  snprintf(t->backend, sizeof t->backend, "%s", backend);
  snprintf(t->op, sizeof t->op, "%s", op);
  snprintf(t->form, sizeof t->form, "%s", form);
  snprintf(t->how, sizeof t->how, "whole call");
  t->base = base ? base : t, t->call = call, t->arg = arg, t->calls = 8, t->units = 1, t->settle = 0, t->flush = 0, t->part = 0;
  return t;
}

static double window_best, tick; /* tick: in nanoseconds */
static cpu_set_t allowed;

/* probe sets cycles a tick, and returns the reading of the sharing probe. */
static double probe(double *clock) {
  window(1), chain(100);
  uint64_t a = now();
  chain(100);
  uint64_t b = now();
  window(16);
  *clock = 8000. / (double)(b - a);
  return (double)(now() - b) * *clock;
}

static int alone(double *clock) {
  double w = probe(clock);
  return !window_best || (w > .92 * window_best && w < 1.08 * window_best);
}

static void next_core(void) {
  cpu_set_t one;
  int core;
  do core = (int)(random() % CPU_SETSIZE); while (!CPU_ISSET(core, &allowed));
  CPU_ZERO(&one);
  CPU_SET(core, &one);
  sched_setaffinity(0, sizeof one, &one);
}

static int by_size(const void *a, const void *b) { return *(const double *)a < *(const double *)b ? -1 : 1; }
static double quantile(double *x, int n, double q) {
  qsort(x, (size_t)n, sizeof *x, by_size);
  return x[(int)(n * q)];
}

static void survey(void) {
  static double medians[2000];
  for (int g = 0; g < 2000; g++) {
    double w[15], clock;
    if (g % 50 == 0) next_core();
    for (int i = 0; i < 15; i++) w[i] = probe(&clock);
    medians[g] = quantile(w, 15, .5);
  }
  window_best = quantile(medians, 2000, .02);
}

/* On x86-64 a product in 256 bits for each line keeps the vector units from being powered down (chapter 11). */
static inline void keep_on(void) {
#ifdef __x86_64__
  __asm__ volatile("vpmuludq %%ymm0, %%ymm0, %%ymm0" ::: "xmm0");
#endif
}
static void flush_bytes(const void *from, size_t bytes) {
  for (size_t i = 0; i < bytes; i += 64) flush_line((char *)from + i), keep_on();
}

/* As cold-l2 and cold-mem of the benchmark program. L2: the size of that cache in KiB, if the system does not say. */
static __attribute__((noinline)) void displace(const turn_t *t, int to_memory) {
  extern char __executable_start, etext;
  static volatile char *sweep;
  static size_t bytes;
  if (!sweep) {
    bytes = 2 * (getenv("L2") ? 1024 * (size_t)atoi(getenv("L2")) : (size_t)sysconf(_SC_LEVEL2_CACHE_SIZE));
    sweep = memset(aligned_alloc(4096, bytes), 1, bytes);
  }
  if (to_memory) {
    flush_bytes(&__executable_start, (size_t)(&etext - &__executable_start));
    t->flush(t->arg);
    flush_done();
  }
  for (size_t i = 0; i < bytes; i += 64) (void)sweep[i], keep_on();
  after_call();
  jump_through_code();
}

/* block times one block, on another core if this one is shared. */
static void block(turn_t *t, int scenario, int r) {
  for (int tries = 0;; tries++) {
    double clock;
    int good = alone(&clock) + alone(&clock) + alone(&clock), n = scenario ? 1 : t->calls;
    if (tries == 100000) fprintf(stderr, "no unshared core\n"), exit(1);
    if (good < 3) {
      next_core();
      continue;
    }
    if (scenario) displace(t, scenario == 2);
    else for (int i = 0; i < 3; i++) t->call(t->arg); /* these bring code and tables back */
    for (uint64_t a = now(); !scenario && (double)(now() - a) * tick < 1e3 * t->settle;) t->call(t->arg);
    uint64_t a = now(), parts = 0;
    for (int i = 0; i < n; i++) t->call(t->arg), parts += t->part ? t->part(t->arg) : 0;
    t->ticks[r] = (double)(t->part ? parts : now() - a) / n / t->units;
    after_call();
    if (!alone(&clock)) continue;
    t->cycles[r] = t->ticks[r] * clock;
    return;
  }
}

/* turns times the forms added since the last call, and prints their lines. */
static void turns(void) {
  static const char *const scenarios[] = {"warm", "cold-l2", "cold-mem"};
  static int order[MOST_TURNS], begun;
  int rounds = getenv("ROUNDS") ? atoi(getenv("ROUNDS")) : 200;
  if (rounds > MOST_ROUNDS) abort();
  if (!begun++) {
    sched_getaffinity(0, sizeof allowed, &allowed);
    if (getenv("WINDOW")) window_best = atof(getenv("WINDOW")), next_core();
    else survey();
    printf("# window %.0f\n", window_best);
  }
  struct timespec a, b;
  clock_gettime(CLOCK_MONOTONIC, &a);
  uint64_t began = now();
  usleep(50000);
  clock_gettime(CLOCK_MONOTONIC, &b);
  tick = ((double)(b.tv_sec - a.tv_sec) * 1e9 + (double)(b.tv_nsec - a.tv_nsec)) / (double)(now() - began);
  for (int s = 0; s < 3; s++) {
    int n = 0, many = s ? (rounds + 2) / 3 : rounds;
    for (int i = 0; i < turn_count; i++)
      if (!s || all_turns[i].flush) order[n++] = i;
    for (int r = 0; r < many; r++) {
      if (r % 8 == 0) next_core(); /* the probe does not see another process on the same thread */
      for (int j = n - 1; j >= 0; j--) { /* in a random order */
        int i = (int)(random() % (j + 1)), k = order[i];
        order[i] = order[j], order[j] = k;
        block(&all_turns[k], s, r);
      }
    }
    for (int i = 0; i < turn_count; i++)
      if (!s || all_turns[i].flush) all_turns[i].ns = quantile(all_turns[i].ticks, many, .25) * tick;
    for (turn_t *t = all_turns; t < all_turns + turn_count; t++)
      if (!s || t->flush)
        printf("%s,%s,%s,%s,%s,%s,%s,%.2f,%.2f,%.4f,%s\n", t->comparison, t->curve, t->backend, t->op, t->form, t->base->form,
            scenarios[s], quantile(t->cycles, many, .25), t->ns, t->ns / t->base->ns, t->how);
  }
  turn_count = 0;
  fflush(stdout);
}
