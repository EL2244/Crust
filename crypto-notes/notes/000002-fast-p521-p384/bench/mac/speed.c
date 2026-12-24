/* speed.c: a simpler timer than ../bench.c, for macOS, which neither pins threads nor shows a cycle counter.
 * speed [-s warm|cold|both] [-r rounds] [-c cpu] REFERENCE LIB[:ARG]...   prints: speed lib curve op scenario microseconds GHz n
 * warm: median over batches of calls back to back, random inputs out of 256.  cold: single calls after a walk over 64 MiB of data and 512 KiB of code.
 * -k W or N: only on the wide or narrow cores of a chip whose system does not pin, told by nops a cycle before and after each batch
 * (followed by the nops a cycle of a wide core, which speed without arguments prints first).  -z keeps a core busy. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include "../adapter.h"
#include "../arch.h"
#ifdef __APPLE__
#include <pthread.h>
#include <sys/qos.h>
#endif
typedef uint64_t u64;
enum { N = 256, MOST = 4096, BIG = 64 << 20 };
static u64 st[2] = {1, 77};
static u64 rnd(void) { u64 a = st[0], b = st[1]; st[0] = b; a ^= a << 23; st[1] = a ^ b ^ a >> 17 ^ b >> 26; return st[1] + b; }
static double per_ns;
static __attribute__((noinline)) void wide(u64 n) {
  u64 a = 1, b = 1, c = 1, d = 1, e = 1, f = 1, g = 1, h = 1, k = 3;
#ifdef __x86_64__
  __asm__ volatile(".p2align 6\n1: .rept 20\n add %9,%0\n add %9,%1\n add %9,%2\n add %9,%3\n add %9,%4\n add %9,%5\n add %9,%6\n add %9,%7\n .endr\n dec %8\n jnz 1b"
#else
  __asm__ volatile(".p2align 6\n1: .rept 160\n nop\n .endr\n subs %8,%8,1\n b.ne 1b"
#endif
    : "+r"(a), "+r"(b), "+r"(c), "+r"(d), "+r"(e), "+r"(f), "+r"(g), "+r"(h), "+r"(n) : "r"(k) : "cc");
}
static int kind; static double top;
static double width(double *ghz) { /* nops a cycle */
  u64 a = now(); chain(200); u64 b = now(); wide(400); u64 c = now();
  *ghz = 16000 / ((b - a) / per_ns);
  return 64000.0 / (c - b) * (b - a) / 16000;
}
static int right(double *g) { double w = width(g); return !kind || (kind == 'W' ? w > 0.9 * top && w < 1.5 * top : w < 0.8 * top && w > 0.35 * top); }
static __attribute__((noinline)) void jumps(void) {
#ifdef __x86_64__
  __asm__ volatile(".rept 8192\n jmp 1f\n .p2align 6\n1:\n .endr");
#else
  __asm__ volatile(".rept 8192\n b 1f\n .p2align 6\n1:\n .endr");
#endif
}
static unsigned char *big;
static void evict(void) { u64 s = 0; for (size_t i = 0; i < BIG; i += 64) s += ((volatile unsigned char *)big)[i]; jumps(); __asm__ volatile("" ::"r"(s)); }
static const struct bench_lib *load(const char *spec) {
  char *p = strdup(spec), *arg = strchr(p, ':'), copy[600]; static int n;
  if (arg) *arg++ = 0;
  snprintf(copy, sizeof copy, "%s/b%d.%d", getenv("TMPDIR") ? getenv("TMPDIR") : "/tmp", (int)getpid(), n++); /* a copy: state of its own for each argument */
  FILE *f = fopen(p, "rb"), *g = fopen(copy, "wb"); static char buf[65536]; size_t r;
  if (!f || !g) return 0;
  while ((r = fread(buf, 1, sizeof buf, f))) fwrite(buf, 1, r, g);
  fclose(f), fclose(g);
  void *h = dlopen(copy, RTLD_NOW | RTLD_LOCAL); unlink(copy);
  if (!h) return fprintf(stderr, "%s\n", dlerror()), (void *)0;
  const struct bench_lib *(*open)(const char *) = dlsym(h, "bench_open");
  return open(arg ? arg : "");
}
static const struct bench_op *find(const struct bench_lib *l, const char *c, const char *n) {
  for (size_t i = 0; i < l->n_ops; i++) if (!strcmp(l->ops[i].curve, c) && !strcmp(l->ops[i].name, n) && !*l->ops[i].variant) return l->ops + i;
  return 0;
}
static size_t once(const struct bench_op *op, struct bench_input *x, unsigned char *out) {
  void *s = op->prepare(op, x, 1); size_t n = op->run(s, 0) ? 0 : op->result(s, 0, out); op->release(s); return n;
}
static struct bench_input pool[2][N];
static const char *curves[] = {"P-384", "P-521"}, *names[] = {"keygen", "ecdh", "sign", "verify", "verify_prepared"};
static struct cell { const struct bench_lib *lib; const struct bench_op *op; void *s; int calls, n[2]; float t[2][MOST], g[2][MOST]; } *cells;
static int cmp(const void *a, const void *b) { return (*(float *)a > *(float *)b) - (*(float *)a < *(float *)b); }
int main(int argc, char **argv) {
  int spin = 0, rounds = 10, warm = 1, cold = 1, c, bad = 0, nc = 0;
  st[0] = (u64)time(0) * 0x9e3779b97f4a7c15 + getpid();
  while ((c = getopt(argc, argv, "s:r:c:k:z")) != -1) {
    if (c == 's') warm = !!strcmp(optarg, "cold"), cold = !!strcmp(optarg, "warm");
    if (c == 'z') spin = 1;
    if (c == 'r') rounds = atoi(optarg);
    if (c == 'k') kind = *optarg, top = atof(optarg + 1);
#ifdef __linux__
    if (c == 'c' && atoi(optarg) >= 0) { cpu_set_t s; CPU_ZERO(&s); CPU_SET(atoi(optarg), &s); if (sched_setaffinity(0, sizeof s, &s)) return 2; }
#endif
  }
#ifdef __APPLE__
  pthread_set_qos_class_self_np(kind == 'N' ? QOS_CLASS_UTILITY : QOS_CLASS_USER_INTERACTIVE, 0);
#endif
  for (pid_t parent = getppid(); spin; chain(1000000)) if (getppid() != parent) return 0; /* -z: keeps a core busy */
  for (int i = 0; i < 32; i++) rnd();
  struct timespec a, b; clock_gettime(CLOCK_MONOTONIC, &a); u64 t0 = now();
  do clock_gettime(CLOCK_MONOTONIC, &b); while ((b.tv_sec - a.tv_sec) * 1e9 + b.tv_nsec - a.tv_nsec < 2e8);
  per_ns = (now() - t0) / ((b.tv_sec - a.tv_sec) * 1e9 + b.tv_nsec - a.tv_nsec);
  if (optind == argc) { static float y[100001]; double g; for (int i = 0; i < 100001; i++) y[i] = width(&g); qsort(y, 100001, 4, cmp); printf("%.2f %.2f %.2f\n", y[75000], y[50000], y[10000]); return 0; }
  big = malloc(BIG), memset(big, 1, BIG);
  const struct bench_lib *ref = load(argv[optind]);
  if (!ref) return 2;
  unsigned char out[256], again[256];
  for (int w = 0; w < 2; w++) for (int i = 0; i < N; i++) {
    struct bench_input *x = &pool[w][i], y; size_t L = x->len = w ? 66 : 48; x->digest_len = w ? 64 : 48;
    unsigned char *f[] = {x->d, x->k, x->a, x->b, x->x, x->y};
    for (int j = 0; j < 6; j++) { for (size_t k = 0; k < L; k++) f[j][k] = rnd() >> 32; if (w) f[j][0] &= 1; f[j][w] &= 0xfe - (j < 0); f[j][L - 1] |= 1; }
    for (int k = 0; k < 32; k++) x->msg[k] = rnd() >> 32;
    once(find(ref, curves[w], "hash"), x, x->digest);
    y = *x, memcpy(y.k, x->d, L), once(find(ref, curves[w], "mul_base"), &y, out), memcpy(x->Q, out, 1 + 2 * L);
    memcpy(y.k, x->a, L), once(find(ref, curves[w], "mul_base"), &y, out), memcpy(x->P, out, 1 + 2 * L);
    once(find(ref, curves[w], "sign"), x, x->sig);
  }
  cells = calloc(argc * 10, sizeof *cells);
  for (int i = optind; i < argc; i++) {
    const struct bench_lib *l = i == optind ? ref : load(argv[i]);
    if (!l) { printf("skip %s\n", argv[i]); continue; }
    printf("lib %s %s\n", l->name, l->version);
    for (int w = 0; w < 2; w++) for (int o = 0; o < 5; o++) {
      const struct bench_op *op = find(l, curves[w], names[o]);
      if (!op) continue;
      void *s = op->prepare(op, pool[w], N); int wrong = 0; size_t L = w ? 66 : 48;
      for (int j = 0; j < N; j += o == 1 ? 1 : 4) { /* results against the reference */
        struct bench_input y = pool[w][j]; size_t n = op->run(s, j) ? 0 : op->result(s, 0, out);
        if (o == 0) memcpy(y.k, out, L), wrong += n != 1 + 3 * L || !once(find(ref, curves[w], "mul_base"), &y, again) || memcmp(again, out + L, 1 + 2 * L);
        if (o == 1) wrong += n != L || !once(find(ref, curves[w], "ecdh"), &y, again) || memcmp(again, out, L);
        if (o == 2) memcpy(y.sig, out, 2 * L), wrong += n != 2 * L || !once(find(ref, curves[w], "verify"), &y, again) || again[0] != 1;
        if (o >= 3) wrong += n != 1 || out[0] != 1;
        if (o == 3 && j < 16) y.digest[5] ^= 1, y.msg[5] ^= 1, wrong += once(op, &y, again) != 1 || again[0];
      }
      if (wrong) { printf("FAIL %s %s %s: %d results differ\n", l->name, curves[w], names[o], wrong), bad = 1; continue; }
      u64 t = now(); for (int j = 0; j < 8; j++) op->run(s, j);
      cells[nc++] = (struct cell){.lib = l, .op = op, .s = s, .calls = 1 + 3e5 * per_ns * 8 / (now() - t)};
      if (cells[nc - 1].calls > MOST) cells[nc - 1].calls = MOST;
    }
  }
  fflush(stdout);
  int order[1024]; time_t end = time(0) + 20 + 12 * rounds;
  for (int i = 0; i < nc; i++) order[i] = i;
  for (int r = 0; r < rounds; r++) for (int scenario = !warm; scenario <= cold; scenario++) {
    for (int i = nc - 1; i > 0; i--) { int k = rnd() % (i + 1), t = order[i]; order[i] = order[k], order[k] = t; }
    for (int i = 0; i < nc; i++) {
      struct cell *x = cells + order[i]; char *shift = __builtin_alloca(rnd() % 4096 + 16); __asm__ volatile("" ::"r"(shift));
      if (!scenario) for (u64 t = now(); now() - t < 3e6 * per_ns;) x->op->run(x->s, rnd() % N);
      for (int v = 0; v < (scenario ? 6 : 16); v++) {
        static unsigned char pick[MOST]; int calls = scenario ? 1 : x->calls; double g, h;
        for (int j = 0; j < calls; j++) pick[j] = rnd() >> 40;
        while (!right(&g)) if (time(0) > end) goto done;
        if (scenario) evict();
        u64 t = now();
        for (int j = 0; j < calls; j++) x->op->run(x->s, pick[j]);
        t = now() - t;
        after_call();
        if (scenario) width(&h);
        int *n = &x->n[scenario];
        if (right(&h) && *n < MOST) x->t[scenario][*n] = t / per_ns / calls / 1000, x->g[scenario][(*n)++] = h;
      }
    }
  }
done:
  for (struct cell *x = cells; x < cells + nc; x++) for (int s = 0; s < 2; s++) if (x->n[s] >= 10) {
    int n = x->n[s]; qsort(x->t[s], n, 4, cmp), qsort(x->g[s], n, 4, cmp);
    printf("speed %s %s %s %s %.2f %.2f %d\n", x->lib->name, x->op->curve, x->op->name, s ? "cold" : "warm", x->t[s][n / 2], x->g[s][n / 2], n);
  }
  return bad;
}
