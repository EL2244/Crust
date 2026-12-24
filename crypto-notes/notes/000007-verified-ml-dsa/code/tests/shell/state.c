/* What the shell leaves behind, for one set (-DSET=..; shell.c is included). Calls run in pairs on two keys.
   mode: during each entry all signals but KILL and STOP are blocked and DIT (AArch64) or MXCSR = 0x1fbf (x86-64) is set; after the call, and in the allocator, both are as before.
   registers, stack: each word that differs between the two keys stands in a public output; a copy of the coins is planted below the frame of the shell.
   heap: each freed block is zero.
   short: with little stack left a call gives its result or an error. With -DCONTROL the shell clears no register and wipes nothing. */
#define _GNU_SOURCE
#include "mldsa.h"
#include <malloc.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
static uint64_t mode(void) {
#ifdef __aarch64__
  uint64_t m;
  __asm__ __volatile__("mrs %0, s3_3_c4_c2_5" : "=r"(m));
  enum { WANT = 1 << 24 };
#else
  uint32_t m;
  __asm__ __volatile__("stmxcsr %0" : "=m"(m));
  enum { WANT = 0x1fbf };
#endif
  uint64_t s = 0; syscall(SYS_rt_sigprocmask, SIG_BLOCK, 0, &s, 8);
  return (m == WANT) + 2 * (s == ~(1ull << (SIGKILL - 1) | 1ull << (SIGSTOP - 1))) + 4 * (s != 0); }
static long looked, wrong, blocks, dirty;
static int watch;
static void shown(void *c, uint8_t *p, uint64_t n) { (void)c; (void)p; (void)n; looked++; wrong += mode() != 7; }
#define WRAP(e, last, ...) static void w_##e(const mldsa_io *io, mldsa_work *w, const uint8_t *c, uint64_t cn, \
  const uint8_t *d, uint64_t dn, const uint8_t *f, uint64_t fn, const uint8_t *g last) { mldsa_io x = *io; volatile uint8_t deep[2048]; \
  for (int i = 0; #e[0] != 'v' && i < 32; i++) deep[i] = g[i]; \
  if (watch) x.reveal = shown; mldsa_##e(&x, w, c, cn, d, dn, f, fn, g __VA_ARGS__); }
#define LEN , uint64_t gn
WRAP(keygen, ) WRAP(sign, ) WRAP(sign_mu, ) WRAP(quick, ) WRAP(quick_mu, ) WRAP(verify, LEN, , gn)
static void freed(void *p) { int d = 0; for (size_t i = 0; p && i < malloc_usable_size(p); i++) d |= ((volatile uint8_t *)p)[i]; blocks += !!p; dirty += !!d; if (watch) wrong += mode() != 0; free(p); }
static void *taken(size_t n) { if (watch) wrong += mode() != 0; return calloc(1, n); }
#define mldsa_keygen w_keygen
#define mldsa_sign w_sign
#define mldsa_sign_mu w_sign_mu
#define mldsa_quick w_quick
#define mldsa_quick_mu w_quick_mu
#define mldsa_verify w_verify
#define free freed
#define malloc(n) taken(n)
#define calloc(k, n) taken(n)
#ifdef CONTROL
#define explicit_bzero(p, n) ((void)(p), (void)(n))
#define __asm__
#define __volatile__(...)
#endif
#include "shell.c"
#undef __asm__
#undef __volatile__

static uint8_t pk[PK], sk[SK], s[SIG], seed[32], m[64];
static int keygen(void) { return F(keygen_from_seed)(pk, sk, seed); }
static int fresh(void) { return F(keygen)(pk, sk, 0); }
static int hedged(void) { return F(sign)(s, m, 64, m, 1, sk, 0); }
static int quick(void) { return F(sign)(s, m, 64, m, 1, sk, MLDSA_QUICK); }
static int check(void) { return F(verify)(s, SIG, m, 64, m, 1, pk); }
static int on_mu(void) { return F(sign_mu)(s, m, sk, 1); }
static int quick_mu(void) { return F(sign_mu)(s, m, sk, 3); }
enum { CALLS = 7, REGS = 600, ROOM = 1 << 19 };
static int (*const call[CALLS])(void) = {keygen, fresh, hedged, quick, check, on_mu, quick_mu};
int look(int (*f)(void), uint64_t *to);      /* calls f, then stores the vector registers and the general ones that a call may change */
#ifdef __aarch64__
__asm__(".text\nlook: stp x29,x30,[sp,-32]!\n str x19,[sp,16]\n mov x19,x1\n blr x0\n"
        ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n str q\\n,[x19,16*\\n]\n .endr\n"
        ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18\n str x\\n,[x19,512+8*\\n]\n .endr\n ldr x19,[sp,16]\n ldp x29,x30,[sp],32\n ret");
#else
__asm__(".text\nlook: push %rbx\n mov %rsi,%rbx\n call *%rdi\n .set k,4096\n .irp r,rax,rcx,rdx,rsi,rdi,r8,r9,r10,r11\n mov %\\r,k(%rbx)\n .set k,k+8\n .endr\n"
        " mov $0xe6,%eax\n xor %edx,%edx\n xsave (%rbx)\n mov 4096(%rbx),%rax\n pop %rbx\n ret");
#endif
static uint64_t regs[REGS] __attribute__((aligned(64))), below[ROOM / 8], *stack;
static int last, failed;
static void *run(void *x) { (void)x; for (int i = 0; i <= last; i++) { memset(regs, 0, sizeof regs); failed += look(call[i], regs) != 0; }
  for (volatile uint64_t *q = stack; q < (uint64_t *)__builtin_frame_address(0); q++) below[q - stack] = *q;
  return 0; }
static size_t left, need;
static void *once(void *x) { (void)x; volatile uint8_t pad[(uint8_t *)__builtin_frame_address(0) - (uint8_t *)stack - left]; pad[0] = 0; _exit(call[last]() != pad[0]); }
static void on_stack(void *(*f)(void *)) { pthread_attr_t a; pthread_t t;
  if (pthread_attr_init(&a) || pthread_attr_setstack(&a, stack, ROOM) || pthread_create(&t, &a, f, 0) || pthread_join(t, 0)) abort(); }
static int secret(uint64_t a, uint64_t b) { return a != b && !memmem(pk, PK, &b, 8) && !memmem(s, SIG, &b, 8); }

int main(void) {
  static uint64_t regs0[REGS], stack0[ROOM / 8]; long words = 0, r = 0, t = 0, died = 0, tries = 0; uint64_t before = mode();
  uint8_t *p = mmap(0, 2 * ROOM, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); mprotect(p, ROOM, PROT_NONE); stack = (uint64_t *)(p + ROOM);
  watch = 1; for (int i = 0; i < CALLS; i++) { failed += call[i]() != 0; wrong += mode() != before; } watch = 0;
  for (int k = 0; k < 20; k++) for (last = 0; last < CALLS; last++) {
    for (int j = 0; j < 2; j++) { memcpy(regs0, regs, sizeof regs); memcpy(stack0, below, ROOM); seed[0] = (uint8_t)(2 * k + j); memset(stack, 0, ROOM); on_stack(run); }
    for (int i = 0; k && i < REGS; i++) r += secret(regs0[i], regs[i]);
    for (int i = 0; k && i < ROOM / 8; i++) t += secret(stack0[i], below[i]);
    words += !!k; }
  for (last = 0; last < CALLS; last++) { int e = 1; if (last == 4) failed += hedged() != 0;
    for (left = 8 << 10; left <= 160 << 10; left += 2048) { int st; pid_t c = fork();
      if (!c) on_stack(once);
      waitpid(c, &st, 0); tries++; died += !WIFEXITED(st); e = !WIFEXITED(st) || WEXITSTATUS(st); if (e && left > need) need = left; }
    failed += e; }
  int bad = failed || wrong || !looked || before || r || t || dirty || died;
  printf("%d state: mode wrong at %ld of %ld reveals; in %ld pairs %ld register and %ld stack words differ; %ld of %ld freed blocks not zero; %ld of %ld short stacks died, calls work from %ld KiB; %s\n",
         SET, wrong, looked, words, r, t, dirty, blocks, died, tries, (long)(need >> 10) + 2, bad ? "FAILED" : "passed");
  return bad;
}
