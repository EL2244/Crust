/* uarch.h: what reload.c and mxcsr.c share. */
#if !defined(__x86_64__) || !defined(__linux__)
#error "x86-64 Linux only"
#endif
#define _GNU_SOURCE
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <x86intrin.h>

static uint64_t rnd_state;
static inline uint64_t rnd(void) { /* splitmix64 */
  uint64_t z = rnd_state += 0x9e3779b97f4a7c15u;
  z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u; z = (z ^ z >> 27) * 0x94d049bb133111ebu;
  return z ^ z >> 31;
}
static inline void seed(uint64_t s) { rnd_state = s * 0x1234567; }
static inline uint64_t ticks(void) { _mm_lfence(); uint64_t t = __rdtsc(); _mm_lfence(); return t; }

/* Core cycles per tick of the time-stamp counter, from chains of additions (1 cycle) and of
 * multiplications (3 cycles, less disturbed on a shared core); a chain can only be slowed, so the larger counts. */
static inline double calibrate(void) {
  double best = 0;
  for (int i = 0; i < 10; i++) {
    uint64_t x = 1, t = ticks();
    for (int j = 0; j < 300; j++) __asm__ volatile(".rept 100\n add %0,%0\n .endr" : "+r"(x));
    double r = 30000.0 / (ticks() - t);
    if (r > best) best = r;
    t = ticks();
    for (int j = 0; j < 100; j++) __asm__ volatile(".rept 100\n imul %0,%0\n .endr" : "+r"(x));
    r = 30000.0 / (ticks() - t);
    if (r > best) best = r;
  }
  return best;
}
/* Is the core's other hardware thread busy?  Judged by our own rate of independent additions,
 * against the best rate among the first 200,000 readings. */
enum { QUIET, SHARED, MIXED };
static inline double addition_rate(double cycles_per_tick) {
  uint64_t a = 1, b = 1, c = 1, d = 1, t = ticks();
  for (int j = 0; j < 10; j++)
    __asm__ volatile(".rept 25\n add %0,%0\n add %1,%1\n add %2,%2\n add %3,%3\n .endr" : "+r"(a), "+r"(b), "+r"(c), "+r"(d));
  return 1000.0 / ((ticks() - t) * cycles_per_tick - 30);
}
static inline int seek_core(int state);
static inline int core_state(double cycles_per_tick) {
  static double best;
  if (!best)
    for (int i = 0; i < 200000; i++) {
      double r = addition_rate(cycles_per_tick);
      if (r > best) best = r;
      seek_core(MIXED);
    }
  double r = addition_rate(cycles_per_tick);
  return r > 0.85 * best ? QUIET : r < 0.7 * best ? SHARED : MIXED;
}
/* After 200 calls without a quiet core (or a shared one, if the environment has WANT=shared),
 * move to the next processor that taskset allowed.  Returns whether the state is the wanted one. */
static inline int seek_core(int state) {
  static cpu_set_t allowed; static int cpu = -1, loud = 200, want;
  if (cpu < 0) sched_getaffinity(0, sizeof allowed, &allowed), want = getenv("WANT") ? SHARED : QUIET;
  loud = state == want && cpu >= 0 ? 0 : loud + 1;
  if (loud < 200) return state == want;
  do cpu = (cpu + 1) % CPU_SETSIZE; while (!CPU_ISSET(cpu, &allowed));
  cpu_set_t one; CPU_ZERO(&one); CPU_SET(cpu, &one);
  sched_setaffinity(0, sizeof one, &one);
  return loud = 0;
}
static inline void disable_store_bypass(void) {
  if (prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, PR_SPEC_DISABLE, 0, 0)) perror("prctl"), exit(1);
}
static inline int listed(const char *list, const char *name) {
  size_t n = strlen(name);
  if (!strcmp(list, "all")) return 1;
  for (const char *p = list; (p = strstr(p, name)); p++)
    if ((p == list || p[-1] == ',') && (p[n] == ',' || !p[n])) return 1;
  return 0;
}

/* Code written at run time: hexadecimal bytes; D stands for the byte d, E for d - 128. */
static uint8_t *code, *pc;
static inline uint8_t *code_begin(void) {
  if (!code) code = mmap(0, 1 << 20, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (code == MAP_FAILED) perror("mmap"), exit(1);
  return pc = code;
}
static inline uint8_t *code_here(void) { return pc; }
static inline void emit(const char *s, int d) {
  for (; *s; s++)
    if (*s == 'D') *pc++ = d;
    else if (*s == 'E') *pc++ = d - 128;
    else if (*s != ' ') { char h[3] = {s[0], s[1], 0}; *pc++ = strtol(h, 0, 16); s++; }
}
static inline void emit_rel32(uint8_t *target) { int32_t r = target - (pc + 4); memcpy(pc, &r, 4); pc += 4; }

/* Statistics of each class against class 0, apart by the state of the core. */
struct sample { float t; uint8_t class, state; };
static inline int by_time(const void *a, const void *b) {
  float x = ((const struct sample *)a)->t, y = ((const struct sample *)b)->t;
  return (x > y) - (x < y);
}
static inline void report(const char *label, struct sample *v, int n, const char **classes, int nclass, double late_by) {
  /* On a shared core the level drifts with the neighbour's work: refer each block of 32 calls to its own median. */
  double level = 0; int blocks = 0;
  for (int pass = 0; pass < 2; pass++)
    for (int i = 0, k = 0, at[32]; i < n; i++) {
      if (v[i].state == SHARED) at[k++] = i;
      if (k < 32 && (i < n - 1 || !k)) continue;
      struct sample b[32];
      for (int j = 0; j < k; j++) b[j] = v[at[j]];
      qsort(b, k, sizeof *b, by_time);
      if (!pass) level += b[k / 2].t, blocks++;
      else for (int j = 0; j < k; j++) v[at[j]].t += level / blocks - b[k / 2].t;
      k = 0;
    }
  qsort(v, n, sizeof *v, by_time);
  for (int state = QUIET; state <= SHARED; state++) {
    double median[16], mean[16], late[16]; int count[16] = {0};
    for (int i = 0; i < n; i++) count[v[i].class] += v[i].state == state;
    for (int c = 0; c < nclass; c++)
      for (int i = 0, k = 0; i < n && count[c]; i++)
        if (v[i].class == c && v[i].state == state && ++k > count[c] / 2) { median[c] = v[i].t; break; }
    if (count[0] < 200) continue;
    for (int c = 0; c < nclass; c++) {
      double sum = 0; int kept = 0, nlate = 0;
      for (int i = 0; i < n; i++) {
        if (v[i].class != c || v[i].state != state) continue;
        if (v[i].t < 1.06 * median[0] + 3 * late_by && v[i].t > 0.94 * median[0] - 3 * late_by) sum += v[i].t, kept++;
        nlate += v[i].t > median[0] + late_by;
      }
      if (count[c] < 200 || !kept) continue;
      mean[c] = sum / kept; late[c] = (double)nlate / count[c];
      printf("%s,%s,%s,%d,%.1f,%.2f,%.2f,%.4f\n", label, state == QUIET ? "quiet" : "shared", classes[c], count[c],
             median[0], median[c] - median[0], mean[c] - mean[0], late[c] - late[0]);
    }
  }
  fflush(stdout);
}
