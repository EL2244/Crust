/* Shadow memory for shadow.py, behind the calls that the runner makes in mode taint. */
#define _GNU_SOURCE
#include <asm/prctl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <ucontext.h>
#include <unistd.h>
#define OFF (1ull << 44)
#define S(p) ((uint8_t *)(p) + OFF)
uint8_t ct_T[1088] __attribute__((aligned(64))), ct_flag[16 << 20] __attribute__((aligned(64)));
uint8_t ct_cover[1 << 20];
static uint8_t *next; static int told;
static void start(void) {                                  /* all memory of a run lies below 2^36 */
  if (mmap((void *)OFF, 1ull << 36, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED_NOREPLACE, -1, 0) != (void *)OFF) abort();
  next = mmap((void *)(1ull << 35), 1ull << 30, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED_NOREPLACE, -1, 0);
  if (next != (void *)(1ull << 35) || syscall(SYS_arch_prctl, ARCH_SET_GS, OFF)) abort();
}
void *ct_room(size_t n) { if (!next) start(); void *p = next; next += (n + 127) / 64 * 64; return p; }
void ct_mark(const volatile void *p, size_t n) { memset(S(p), 255, n); }
void ct_unmark(const volatile void *p, size_t n) { memset(S(p), 0, n); }
intptr_t ct_marked(const volatile void *p, size_t n) { for (size_t i = 0; i < n; i++) if (S(p)[i]) return i; return -1; }
static const int ARG[6] = {7, 6, 2, 1, 8, 9};
static uint64_t *T(int r) { return (uint64_t *)(ct_T + 32 * r); }
void ct_arguments(const char *what, unsigned which) {      /* the registers that carry pointers and lengths; then the call clobbers */
  for (int i = 0; i < 6; i++) if ((which >> i & 1) && *T(ARG[i])) { printf("taint: secret argument %d of %s\n", i, what); told++; }
  for (int i = 0; i < 12; i++) if (i < 3 || i > 5) *T(i) = 0;
  memset(ct_T + 512, 0, 576);
}
void *ct_t_memmove(void *d, const void *s, size_t n) { ct_arguments("memmove", 7); memmove(S(d), S(s), n); return memmove(d, s, n); }
void *ct_t_memset(void *d, int c, size_t n) { int t = *(uint8_t *)T(6); ct_arguments("memset", 5); memset(S(d), t, n); return memset(d, c, n); }
int ct_t_memcmp(const void *a, const void *b, size_t n) {
  ct_arguments("memcmp", 7);
  if (ct_marked(a, n) >= 0 || ct_marked(b, n) >= 0) { printf("taint: secret bytes in memcmp\n"); told++; }
  return memcmp(a, b, n);
}
__attribute__((used, target("general-regs-only"))) void ct_string_c(uint8_t *d, const uint8_t *s, uint64_t count, uint64_t how) {
  uint64_t n = (how & 15) * (how & 16 ? count : 1), t = 0;
  for (uint64_t i = 0; i < (how & 15); i++) t |= ct_T[i];
  for (uint64_t i = 0; i < n; i++) ((volatile uint8_t *)S(d))[i] = how & 32 ? S(s)[i] : t;
}
__asm__(".text\n.globl ct_string\nct_string:\n pushfq\n push %rax\n push %rcx\n push %rdx\n push %rsi\n push %rdi\n push %r8\n push %r9\n"
        " push %r10\n push %r11\n push %rbp\n mov %rcx, %rdx\n mov 96(%rsp), %rcx\n mov %rsp, %rbp\n and $-16, %rsp\n call ct_string_c\n"
        " mov %rbp, %rsp\n pop %rbp\n pop %r11\n pop %r10\n pop %r9\n pop %r8\n pop %rdi\n pop %rsi\n pop %rdx\n pop %rcx\n pop %rax\n popfq\n ret\n");
int ct_low_stack(void (*f)(void)) {                        /* runs f on a stack that has a shadow, and lists the places where a secret stood */
  static ucontext_t back, there; getcontext(&there);
  there.uc_stack.ss_sp = ct_room(64 << 20); there.uc_stack.ss_size = 64 << 20; there.uc_link = &back;
  makecontext(&there, f, 0); swapcontext(&back, &there);
  for (size_t i = 0; i < sizeof ct_flag / 16; i++) if (ct_flag[16 * i]) { printf("site %zu\n", i); told++; }
  FILE *c = fopen("cover", "a");                           /* the blocks that ran */
  for (size_t i = 0; c && i < sizeof ct_cover; i++) if (ct_cover[i]) fprintf(c, "%zu\n", i);
  if (c) fclose(c);
  return told;
}
