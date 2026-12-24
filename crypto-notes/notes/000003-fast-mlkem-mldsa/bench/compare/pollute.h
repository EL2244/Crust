/* pollute.h: the timer, and what runs between samples.
 * pb_evict_l2: walks 6 MB of other data, then runs 512 KB of other code.  pb_evict_l3: the same after a walk of 160 MB.
 * pb_work: a dependent random pointer chase over 32, 512 or 896 KB, and 24 KB of straight-line code. */
#ifndef POLLUTE_H
#define POLLUTE_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
#ifdef __x86_64__
#include <x86intrin.h>
#endif

#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#define madvise(p, n, how) 0
#else
#define MAP_JIT 0
#define pthread_jit_write_protect_np(on) (void)0
#endif

static double pb_ghz;
static uint8_t *pb_d2, *pb_d3;
static void (*pb_code_big)(void), (*pb_code_small)(void);
static void **pb_ws[3];
static const size_t pb_ws_bytes[3] = {32u << 10, 512u << 10, 896u << 10};
#define PB_D2 ((size_t)6 << 20)
#define PB_D3 ((size_t)(getenv("L3MB") ? atoi(getenv("L3MB")) : 160) << 20)
static volatile uint64_t pb_sink;

#ifdef __x86_64__
static inline uint64_t pb_t(void) {
  unsigned a;
  _mm_lfence();
  uint64_t t = __rdtscp(&a);
  _mm_lfence();
  return t;
}
#else
static inline uint64_t pb_t(void) {
  uint64_t t;
  __asm__ volatile("isb\n mrs %0, cntvct_el0\n isb" : "=r"(t)::"memory");
  return t;
}
#endif

static void *pb_map(size_t n, int exec) {
  if (exec)
    pthread_jit_write_protect_np(0);
  void *p = mmap(0, n + (4u << 20), PROT_READ | PROT_WRITE | (exec ? PROT_EXEC : 0),
                 MAP_PRIVATE | MAP_ANONYMOUS | (exec ? MAP_JIT : 0), -1, 0);
  if (p == MAP_FAILED) {
    perror("mmap");
    exit(1);
  }
  p = (void *)(((uintptr_t)p + (2u << 20) - 1) & ~(uintptr_t)((2u << 20) - 1));
  if (!exec)
    madvise(p, (n + (2u << 20) - 1) & ~(size_t)((2u << 20) - 1), MADV_HUGEPAGE); /* even cache-set spread */
  memset(p, 0, n);
  return p;
}
/* n bytes of code: each 64-byte line holds 7 "lea 1(%rax),%rax", a never-taken jo, a taken jmp to the next line */
static void (*pb_gen_code(size_t n))(void) {
  uint8_t *c = pb_map(n + 64, 1);
#ifdef __x86_64__
  for (size_t o = 0; o < n; o += 64) {
    uint8_t *p = c + o;
    memset(p, 0xcc, 64);
    for (int i = 0; i < 7; i++) {
      *p++ = 0x48;
      *p++ = 0x8d;
      *p++ = 0x40;
      *p++ = 0x01;
    }
    *p++ = 0x48;
    *p++ = 0x85;
    *p++ = 0xc0; /* test %rax,%rax (OF=0) */
    *p++ = 0x70;
    *p++ = 0x00; /* jo +0 */
    *p++ = 0xeb;
    *p = (uint8_t)(c + o + 64 - (p + 1)); /* jmp next line */
  }
  c[n] = 0xc3;
#else
  /* aarch64: 7 "add x9,x9,#1", a never-taken "cbz x30", a taken "b" to the next line */
  for (size_t o = 0; o < n; o += 64) {
    uint32_t *p = (uint32_t *)(c + o);
    for (int i = 0; i < 7; i++)
      p[i] = 0x91000529;
    p[7] = 0xb400003e;
    p[8] = 0x14000008;
  }
  *(uint32_t *)(c + n) = 0xd65f03c0;
#ifdef __APPLE__
  pthread_jit_write_protect_np(1);
  sys_icache_invalidate(c, n + 64);
#else
  __builtin___clear_cache((char *)c, (char *)c + n + 64);
#endif
#endif
  return (void (*)(void))c;
}
static uint64_t pb_rs = 0x9e3779b97f4a7c15ull;
static uint64_t pb_rnd(void) {
  pb_rs ^= pb_rs << 13; /* Marsaglia's xorshift */
  pb_rs ^= pb_rs >> 7;
  pb_rs ^= pb_rs << 17;
  return pb_rs;
}
static void **pb_gen_ws(size_t n) {
  size_t m = n / 64;
  uint8_t *b = pb_map(n, 0);
  size_t *p = malloc(m * sizeof *p);
  for (size_t i = 0; i < m; i++)
    p[i] = i;
  for (size_t i = m - 1; i > 0; i--) {
    size_t j = pb_rnd() % i, t = p[i];
    p[i] = p[j];
    p[j] = t;
  } /* Sattolo */
  for (size_t i = 0; i < m; i++)
    *(void **)(b + 64 * i) = b + 64 * p[i];
  free(p);
  return (void **)b;
}
static void pb_init(void) {
  pb_d2 = pb_map(PB_D2, 0);
  pb_d3 = pb_map(PB_D3, 0);
  pb_code_big = pb_gen_code(512u << 10);
  pb_code_small = pb_gen_code(24u << 10);
  for (int i = 0; i < 3; i++)
    pb_ws[i] = pb_gen_ws(pb_ws_bytes[i]);
  struct timespec a, b;
  clock_gettime(CLOCK_MONOTONIC, &a);
  uint64_t t0 = pb_t();
  do
    clock_gettime(CLOCK_MONOTONIC, &b);
  while ((b.tv_sec - a.tv_sec) * 1e9 + (b.tv_nsec - a.tv_nsec) < 2e8);
  pb_ghz = (pb_t() - t0) / ((b.tv_sec - a.tv_sec) * 1e9 + (b.tv_nsec - a.tv_nsec));
}
static void pb_walk(uint8_t *d, size_t n) {
  for (size_t i = 0; i < n; i += 64)
    ((volatile uint8_t *)d)[i]++;
}
static void pb_evict_l2(void) {
  pb_walk(pb_d2, PB_D2);
  pb_code_big();
}
static void pb_evict_l3(void) {
  pb_walk(pb_d3, PB_D3);
  pb_walk(pb_d2, PB_D2);
  pb_code_big();
}
static void pb_work(int w) {
  void **p = pb_ws[w];
  size_t m = pb_ws_bytes[w] / 64;
  for (size_t i = 0; i < m; i++)
    p = (void **)*p;
  pb_sink += (uintptr_t)p;
  pb_code_small();
}
static int pb_cmp(const void *a, const void *b) {
  uint64_t x = *(uint64_t *)a, y = *(uint64_t *)b;
  return x < y ? -1 : x > y;
}
static double pb_med(uint64_t *v, int n) {
  qsort(v, n, 8, pb_cmp);
  return v[n / 2] / pb_ghz / 1000.0;
}

#endif
