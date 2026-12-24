// optime          lists the forms that this processor runs
// optime FORM     times every loop of FORM over 120 operand patterns in three settings
//
// The settings are the default mode, the mode of the guard (MXCSR 0x1FBF, or the thread's DIT bit), and the
// guard with the same operands in every pattern. The clock is the time-stamp counter or CNTVCT_EL0, scaled to
// cycles by a chain of dependent subtractions.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { PATTERNS = 120, OURS = 60, SETTINGS = 3, HALF = 100, TRIES = 8 };
typedef struct { uint16_t abc[3][32], zero[32]; uint64_t delay; } __attribute__((aligned(64))) Operands;
extern const struct Loop { const char *form, *shape, *needs; long pad, units; void (*run)(Operands *); } loops[];
void chain(long cycles), wide(void);

#ifdef __x86_64__
#include <x86intrin.h>
static uint64_t ticks(void) { _mm_lfence(); uint64_t t = __rdtsc(); _mm_lfence(); return t; }
static void guard(int on) { _mm_setcsr(on ? 0x1fbf : 0x1f80); }
static const char *guard_name(void) { return "MXCSR 0x1FBF"; }
static int runs(const char *needs) {
  int evex = __builtin_cpu_supports("avx512bw") && __builtin_cpu_supports("avx512vl");
  return needs[0] == 'v' ? evex && __builtin_cpu_supports("avx512vnni") : needs[3] == '5' ? evex : 1;
}
#else
#include <sys/auxv.h>
static uint64_t ticks(void) { uint64_t t; __asm__ volatile("isb; mrs %0, cntvct_el0; isb" : "=r"(t)::"memory"); return t; }
static int has_dit(void) { return getauxval(AT_HWCAP) >> 24 & 1; }
static void guard(int on) {
  static int dit = -1;
  if (dit < 0) dit = has_dit();
  __asm__ volatile("msr fpsr, xzr");
  if (dit) __asm__ volatile("msr s3_3_c4_c2_5, %0" ::"r"((uint64_t)on << 24) : "memory");
}
static const char *guard_name(void) { return has_dit() ? "DIT" : "none (no DIT)"; }
static int runs(const char *needs) { (void)needs; return 1; }
#endif

static uint64_t state;
static uint32_t below(uint32_t n) {
  state = state * 6364136223846793005u + 1442695040888963407u;
  return (state >> 32) * n >> 32;
}

enum { RANDOM, EDGE, SMALL, SMALL_BYTES, ZERO, KINDS };
static uint16_t word(int kind) {
  static const uint16_t edge[] = {0, 1, 2, 12, 0xfff4, 0xffff, 0x7fff, 0x8000, 0x7ff0, 0x7f80, 0xff80, 0x0010,
                                  0x0080, 0x3ff0, 0x3f80, 0x4000, 0x000f, 0x8080, 0x7f7f};
  switch (kind) {
    case RANDOM: return below(65536);
    case EDGE: return edge[below(sizeof edge / 2)];
    case SMALL: return below(25) - 12;
    case SMALL_BYTES: return (uint8_t)(below(25) - 12) | (uint8_t)(below(25) - 12) << 8;
    default: return 0;
  }
}

// Below OURS, each operand is of any kind and repeats with a period of 1 to 32 words; pattern 0 is all zero.
// From OURS on, the operands are those of a product: one random, one a noise sample in [-12, 12] (in words or
// bytes, at times zero), and a sum that is zero or random.
static void pattern(int p, Operands *o) {
  int kind[3] = {below(KINDS), below(KINDS), below(KINDS)}, period = 1 << below(6);
  if (p == 0) kind[0] = kind[1] = kind[2] = ZERO;
  if (p >= OURS) {
    int swap = p % 4 == 3;
    kind[swap] = RANDOM, kind[!swap] = p % 7 == 0 ? ZERO : p % 3 ? SMALL : SMALL_BYTES;
    kind[2] = p / 4 % 2 ? RANDOM : ZERO;
    period = p % 5 == 1 ? 1 << below(5) : 32;
  }
  memset(o, 0, sizeof *o);
  for (int j = 0; j < 3; j++)
    for (int i = 0; i < 32; i++) o->abc[j][i] = i < period ? word(kind[j]) : o->abc[j][i % period];
}

static int order(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
static double median(double *x, int n) { qsort(x, n, sizeof *x, order); return x[n / 2]; }
static double central_mean(double *x, int n) {
  qsort(x, n, sizeof *x, order);
  double sum = 0;
  for (int i = n / 5; i < n - n / 5; i++) sum += x[i];
  return sum / (n - n / 5 * 2);
}

// A busy sibling thread slows a wide loop more than a dependent chain. The ratio does not depend on the clock rate.
static double limit = INFINITY;
static double timed_chain(long cycles) { uint64_t t = ticks(); chain(cycles); return ticks() - t; }
static double contention(void) {
  double narrow = timed_chain(2000);
  uint64_t t = ticks();
  wide();
  return (ticks() - t) / narrow;
}

// Prints the spread over the patterns from first on, and the correlation between the two halves of the rounds.
static void compare(double x[2][PATTERNS], int first) {
  double mean[2] = {0, 0}, lo = INFINITY, hi = -INFINITY, xx = 1e-18, yy = 1e-18, xy = 0;
  for (int h = 0; h < 2; h++)
    for (int p = first; p < PATTERNS; p++) mean[h] += x[h][p] / (PATTERNS - first);
  for (int p = first; p < PATTERNS; p++) {
    double a = x[0][p] - mean[0], b = x[1][p] - mean[1];
    xx += a * a, yy += b * b, xy += a * b;
    lo = fmin(lo, (a + b) / 2), hi = fmax(hi, (a + b) / 2);
  }
  printf(" %.3f %.2f", hi - lo, xy / sqrt(xx * yy));
}

static void measure(const struct Loop *l, Operands *table) {
  static double t[SETTINGS][PATTERNS], d[SETTINGS][2][PATTERNS][HALF], level[SETTINGS][2 * HALF], tick[2 * HALF];
  static Operands queue[2][PATTERNS], now;
  long busy = 0, spare = 4 * HALF * PATTERNS;
  for (int r = -1; r < 2 * HALF; r++) {
    // Operands and times are addressed by position in the round, so no address follows the pattern.
    int at[PATTERNS];
    for (int i = 0; i < PATTERNS; i++) { int j = below(i + 1); at[i] = j < i ? at[j] : i; at[j] = i; }
    for (int i = 0; i < PATTERNS; i++) {
      queue[0][i] = table[at[i]], queue[0][i].delay = 64 + at[i] % 2 * l->units / 40;
      queue[1][i] = table[OURS + 2], queue[1][i].delay = 64;
    }
    for (int i = 0; i < PATTERNS; i++)
      for (int try = 1;; try++) {
        // An untimed run under the guard comes first, so that both guarded samples follow a guarded run. The default
        // mode goes last: on Ice Lake its time carries over into the next sample.
        guard(1);
        l->run(&queue[1][i]);
        for (int k = 1; k <= SETTINGS; k++) {
          int s = k % SETTINGS;
          now = queue[s / 2][i];
          guard(s > 0);
          uint64_t t0 = ticks();
          l->run(&now);
          t[s][i] = ticks() - t0;
        }
        guard(0);
        if (contention() <= limit) break;
        if (try == TRIES || spare-- <= 0) { busy++; break; }
      }
    if (r < 0) continue;
    tick[r] = 20000 / (timed_chain(22000) - timed_chain(2000));
    // A time is divided by the median of the four nearest times on identical operands, which follow the clock rate.
    for (int i = 0; i < PATTERNS; i++) {
      double near[4];
      int first = i < 2 ? 0 : i > PATTERNS - 3 ? PATTERNS - 5 : i - 2;
      for (int j = first, n = 0; n < 4; j++)
        if (j != i) near[n++] = t[2][j];
      qsort(near, 4, sizeof *near, order);
      for (int s = 0; s < SETTINGS; s++) d[s][r % 2][at[i]][r / 2] = t[s][i] / (near[1] + near[2]) * 2;
    }
    for (int s = 0; s < SETTINGS; s++) level[s][r] = median(t[s], PATTERNS) * tick[r] / l->units;
  }
  printf("%s %s %ld", l->form, l->shape, l->pad);
  double same = median(level[2], 2 * HALF);
  for (int s = 0; s < SETTINGS; s++) {
    double x[2][PATTERNS];
    for (int h = 0; h < 2; h++)
      for (int p = 0; p < PATTERNS; p++) x[h][p] = central_mean(d[s][h][p], HALF) * same;
    printf(" | %.2f", median(level[s], 2 * HALF));
    compare(x, 0);
    compare(x, OURS);
  }
  printf(" | %.3f %ld\n", median(tick, 2 * HALF), busy);
  fflush(stdout);
}

int main(int argc, char **argv) {
  if (argc < 2) {
    for (const struct Loop *l = loops; l->form; l++)
      if (runs(l->needs) && (l == loops || strcmp(l->form, l[-1].form))) puts(l->form);
    return 0;
  }
  static Operands table[PATTERNS];
  for (int p = 0; p < PATTERNS; p++) pattern(p, &table[p]);
  static double ratio[20000];
  for (int i = 0; i < 20000; i++) ratio[i] = contention();
  qsort(ratio, 20000, sizeof *ratio, order);
  limit = 1.1 * ratio[1000];
  printf("# %s, guard %s\n", argv[1], guard_name());
  for (const struct Loop *l = loops; l->form; l++)
    if (!strcmp(l->form, argv[1]) && runs(l->needs)) measure(l, table);
}
