/* placed SET OP TABLE SWEEPS FROM TO STRIDE: do 32 random inputs of an operation of adapter.c differ in their mean time, with the stack at
 * positions FROM <= n < TO, 64 STRIDE bytes apart? Prints the positions with t > 6 and the spread among the inputs, then the median spread
 * that t = 6 stands for and the time of a call, all in cycles. Sixteen positions of the 16384 / STRIDE are timed once more as controls, with
 * a delay on every second input that makes a spread of twice this limit. placed SET OP prints the list of inputs.
 * x86-64 Linux; placed.sh builds and runs it. */
#define CT_STATIC
#include <math.h>
#include <sys/mman.h>
#include <x86intrin.h>
#include "clock.h"
#include "load.h"
enum { M = 32, MOST = 1 << 15 };
static uint64_t state = 7, marked, steps;
static const struct ct_op *op;
static uint8_t *work, *out, inputs[M][MOST], pool[M][MOST];
static _Alignas(128) uint8_t lines[128];
static void *link;

void ct_mark(void) { marked = ticks(); }
void ct_public(void *p, size_t n) { (void)p, (void)n; }
static uint32_t draw(void) {
  state ^= state << 13, state ^= state >> 7, state ^= state << 17;
  return state * 0x2545f4914f6cdd1d >> 32; /* Marsaglia's xorshift with Vigna's multiplier */
}
/* steps dependent loads of a pointer to itself, which lies within a cache line or across two */
static void delay(void) {
  void *p = link;
  _mm_lfence();
  for (uint64_t n = steps; n; n--) { memcpy(&p, p, sizeof p); __asm__ volatile("" : "+r"(p)); }
}
static void call(void) { op->run(op, out, work), delay(); }
static uint64_t timed(void (*f)(void), char *stack) {
  register char *s __asm__("r12") = stack;
  uint64_t t = ticks();
  __asm__ volatile("xchg %%rsp, %0\n call *%1\n xchg %%rsp, %0" : "+r"(s) : "b"(f)
                   : "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "memory", "cc", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4",
                     "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
  uint64_t end = ticks();
  return end - (marked > t ? marked : t);
}
static void shuffle(int *v) {
  for (int i = M - 1, j, x; i; i--) j = draw() % (i + 1), x = v[i], v[i] = v[j], v[j] = x;
}
static int before(const void *a, const void *b) { return (*(float *)a > *(float *)b) - (*(float *)a < *(float *)b); }

/* Inputs are moved to new random places in each sweep. The median of sixteen neighbours is subtracted from each time, and late calls are clipped. */
static double differ(void (*f)(void), char *stack, int sweeps, double *spread, double *limit, double *time) {
  static float t[1 << 20], x[1 << 20];
  static uint8_t who[1 << 20];
  size_t size = work_len(op);
  int n = 0, order[M], held[M];
  double count[M] = {0}, sum[M] = {0}, squares[M] = {0}, mean = 0, among = 0, chance = 0;
  for (int i = 0; i < M; i++) order[i] = held[i] = i;
  while (sweeps--) {
    shuffle(order), shuffle(held);
    for (int i = 0; i < M; i++) memcpy(pool[i], inputs[held[i]], size + 1);
    for (int i = 0; i < M; i++) {
      memcpy(work, pool[order[i]], size), link = lines + pool[order[i]][size];
      timed(f, stack), t[n] = timed(f, stack), who[n++] = held[order[i]];
    }
  }
  for (int i = 8; i < n - 8; i++) {
    float w[16];
    memcpy(w, t + i - 8, 32), memcpy(w + 8, t + i + 1, 32), qsort(w, 16, 4, before);
    x[i] = t[i] - (w[7] + w[8]) / 2;
  }
  qsort(t, n, 4, before), *time = t[n / 2];
  memcpy(t, x + 8, 4 * (n - 16)), qsort(t, n - 16, 4, before);
  double clip = fmax(120, -4 * t[(n - 16) / 6]);
  for (int i = 8; i < n - 8; i++) {
    double y = fmax(-clip, fmin(clip, x[i]));
    count[who[i]]++, sum[who[i]] += y, squares[who[i]] += y * y;
  }
  for (int i = 0; i < M; i++) mean += sum[i] / count[i] / M;
  for (int i = 0; i < M; i++) {
    double m = sum[i] / count[i];
    among += (m - mean) * (m - mean) / (M - 1), chance += (squares[i] / count[i] - m * m) / count[i] / M;
  }
  double error = chance * sqrt(2.0 / (M - 1));
  *spread = sqrt(fmax(among - chance, 0)), *limit = sqrt(6 * error);
  return (among - chance) / error;
}

int main(int argc, char **argv) {
  if (argc == 3) return puts(find(load(""), argv[1], argv[2])->inputs) < 0;
  if (argc != 8) die("usage: see the head of placed.c");
  char *area = mmap((void *)0x200000000, 8 << 20, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_POPULATE, -1, 0);
  static double limit[16384], time[16384];
  static uint8_t secret[MOST];
  int sweeps = atoi(argv[4]), from = atoi(argv[5]), places = atoi(argv[6]) - from, stride = atoi(argv[7]);
  uint32_t records;
  if (area == MAP_FAILED || sweeps < 2 || sweeps > 32768 || stride < 1 || stride > 1024 || from < 0 || places < 1 || places > 16384 || (long)stride * (from + places) > 65536)
    die("no memory, or an argument out of range");
  madvise(area, 8 << 20, MADV_NOHUGEPAGE);
  op = find(load(""), argv[1], argv[2]), work = (uint8_t *)area + 0x980, out = work + MOST;
  uint8_t *table = read_table(argv[3], op, &records);
  if (records != M || work_len(op) >= MOST) die("bad table");
  for (int i = 0; i < M; i++) {
    prepare(op, work, secret, table + i * (1 + inputs_len(op, NULL)) + 1);
    if (op->run(op, out, work)) die("input refused");
    memcpy(inputs[i], work, work_len(op)), inputs[i][work_len(op)] = i % 2 * 60;
  }
  for (uint8_t *p = lines; p <= lines + 60; p += 60) memcpy(p, &p, sizeof p);
  double scale = cycles_per_tick(), step, spread, other;
  steps = 32, differ(delay, area + (4 << 20), 4000, &step, &other, &other), step /= 16; /* ticks by which a load across lines is slower */
  for (int n = 0; n < places; n++) {
    char *stack = area + (4 << 20) + 64 * stride * (from + n);
    steps = 0;
    double t = differ(call, stack, sweeps, &spread, limit + n, time + n);
    if (t > 6) printf("place\t%d\t%.0f\t%.1f\n", from + n, t, spread * scale);
    if (places == 1 || (from + n) % (1024 / stride) || (from + n) / (1024 / stride) > 15) continue;
    steps = (uint64_t)(4 * limit[n] / step + 1), t = differ(call, stack, sweeps, &spread, &other, &other);
    printf("control\t%d\t%.0f\t%.1f\t%.1f\n", from + n, t, spread * scale, steps * step / 2 * scale);
  }
  qsort(limit, places, 8, by_value), qsort(time, places, 8, by_value);
  printf("all\t%d\t%.1f\t%.0f\n", places, limit[places / 2] * scale, time[places / 2] * scale);
}
