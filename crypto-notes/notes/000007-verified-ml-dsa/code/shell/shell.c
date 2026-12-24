/* The shell for one parameter set (-DSET=44, 65 or 87): private copies of the inputs, coins from the kernel, M' of Algorithms 2 and 3,
   the processor's mode for constant time, and wipes of memory and registers. mldsa.h is the header of the binary or of the generated C. */
#if !defined(__linux__) || !defined(__LP64__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__ || !(defined(__x86_64__) || defined(__aarch64__))
#error "The shell is for Linux on x86-64 and AArch64, LP64 and little-endian."
#endif
#define _GNU_SOURCE
#include "ml_dsa.h"
#include "mldsa.h"
#include <pthread.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include <sys/syscall.h>
#include <unistd.h>
#if defined(__aarch64__)
#include <sys/auxv.h>
#endif

#define JOIN(a, b, c) a##b##c
#define NAME(a, b, c) JOIN(a, b, c)
#define F(x) NAME(mldsa, SET, _##x)
enum { PK = NAME(MLDSA, SET, _PK), SK = NAME(MLDSA, SET, _SK), SIG = NAME(MLDSA, SET, _SIG) };

#if defined(__has_feature)
#if __has_feature(shadow_call_stack)
#define SHADOW_STACK
#endif
#endif
/* Clears the registers that a call may change, also those that the code cannot name: copies by the C library leave secrets there. */
#if __has_attribute(noipa)
__attribute__((noipa))
#endif
__attribute__((noinline)) static void clear(void) {
#if defined(__x86_64__)
  if (__builtin_cpu_supports("avx512f"))
    __asm__ __volatile__(".irp n,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n vpxord %%zmm\\n,%%zmm\\n,%%zmm\\n\n .endr\n"
                         ".irp n,0,1,2,3,4,5,6,7\n kxorw %%k\\n,%%k\\n,%%k\\n\n .endr" ::: "memory");
  if (__builtin_cpu_supports("avx")) __asm__ __volatile__("vzeroall" ::: "memory");
  else __asm__ __volatile__(".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n pxor %%xmm\\n,%%xmm\\n\n .endr" ::: "memory");
  __asm__ __volatile__(".irp r,eax,ecx,edx,esi,edi,r8d,r9d,r10d,r11d\n xor %%\\r,%%\\r\n .endr" ::: "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "cc");
#elif defined(__aarch64__)
  __asm__ __volatile__(".irp n,0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n movi v\\n\\().16b,#0\n .endr\n"
                       ".irp n,8,9,10,11,12,13,14,15\n mov v\\n\\().d[1],xzr\n .endr\n"
                       ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17\n mov x\\n,xzr\n .endr" ::: "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9",
                       "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "memory");
#if !defined(__ANDROID__) && !defined(SHADOW_STACK)
  __asm__ __volatile__("mov x18,xzr" ::: "x18");
#endif
#endif
}
/* Around a call: no cancellation, no signals, and DIT on AArch64 or the MXCSR value for constant time on x86-64, each with a barrier
   after the write. The system call also blocks the signals that the C library keeps open, so nothing in between may wait for another
   thread, as an allocator can. Returns 0 if the signals cannot be blocked. */
typedef struct { uint64_t mask, mode; int cancel; } guard;
static int enter(guard *g) {
  static const uint64_t all = ~0ull;
  pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &g->cancel);
  if (syscall(SYS_rt_sigprocmask, SIG_BLOCK, &all, &g->mask, 8)) { pthread_setcancelstate(g->cancel, 0); return 0; }
#if defined(__x86_64__)
  static const uint32_t sticky = 0x1fbf;
  __asm__ __volatile__("stmxcsr %0\n ldmxcsr %1\n lfence" : "=m"(g->mode) : "m"(sticky) : "memory");
#elif defined(__aarch64__)
  g->mode = 2;
  unsigned long hw = getauxval(AT_HWCAP);
  if (hw >> 24 & 1) {      /* HWCAP_DIT: msr DIT, #1, then sb where HWCAP_SB is reported */
    __asm__ __volatile__("mrs %0, s3_3_c4_c2_5\n .inst 0xd503415f" : "=r"(g->mode) :: "memory");
    if (hw >> 29 & 1) __asm__ __volatile__(".inst 0xd50330ff" ::: "memory");
    else __asm__ __volatile__("dsb nsh\n isb" ::: "memory");
  }
#endif
  return 1;
}
/* The C library and the dynamic linker leave registers in frames below ours. */
__attribute__((noinline)) static void sweep(void) { uint8_t x[12288]; explicit_bzero(x, sizeof x); }
static void end(guard *g) {
  clear();
  sweep();
#if defined(__x86_64__)
  __asm__ __volatile__("lfence\n ldmxcsr %0" :: "m"(g->mode) : "memory");
#elif defined(__aarch64__)
  if (g->mode != 2) __asm__ __volatile__("msr s3_3_c4_c2_5, %0" :: "r"(g->mode));
#endif
  syscall(SYS_rt_sigprocmask, SIG_SETMASK, &g->mask, 0, 8);
  pthread_setcancelstate(g->cancel, 0);
}

typedef struct { uint8_t *out, *sec; uint64_t n, m; int ok; } sink;
static void reply(void *c, const uint8_t *o, uint64_t n, const uint8_t *s, uint64_t m) {
  sink *k = c;
  if (n == k->n && m == k->m) { memcpy(k->out, o, n); memcpy(k->sec, s, m); k->ok = 1; }
  clear();
}
static void reveal(void *c, uint8_t *p, uint64_t n) { (void)c; (void)p; (void)n; }

/* All that a call reads or writes, but for the message. */
typedef struct { mldsa_work work; guard g; uint8_t key[SK], sig[SIG], coins[32], out[SK], none[3][8]; } room;
/* Zeroed memory for a call, under the guard. Null also if the stack pointer is too near the known end of the stack of this thread, or just beyond it. */
static room *take(void) {
  static __thread uintptr_t lo, hi;
  uintptr_t sp = (uintptr_t)__builtin_frame_address(0);
  if (!hi) {
    pthread_attr_t a; void *p; size_t k;
    hi = 1;
    if (!pthread_getattr_np(pthread_self(), &a)) { if (!pthread_attr_getstack(&a, &p, &k)) { lo = (uintptr_t)p; hi = lo + k; } pthread_attr_destroy(&a); }
  }
  room *r = sp + 65536 >= lo && sp < lo + MLDSA_STACK_BYTES + 4096 ? 0 : calloc(1, sizeof *r);
  if (r && !enter(&r->g)) { free(r); r = 0; }
  return r;
}
static void draw(uint8_t *p) { if (getrandom(p, 32, 0) != 32) abort(); }
static void discard(void *p, size_t n) { if (p) explicit_bzero(p, n); free(p); }
static int leave(room *r, uint8_t *M, size_t n, int ok) { clear(); guard g = r->g; explicit_bzero(r, sizeof *r); end(&g); free(r); discard(M, n); return ok ? 0 : -1; }
static uint8_t *format(const uint8_t *m, size_t mlen, const uint8_t *ctx, size_t ctxlen) {
  uint8_t *M = ctxlen > 255 || mlen >= 0x7ffffeff ? 0 : malloc(2 + ctxlen + mlen);
  if (M) { M[0] = 0; M[1] = (uint8_t)ctxlen; if (ctxlen) memcpy(M + 2, ctx, ctxlen); if (mlen) memcpy(M + 2 + ctxlen, m, mlen); }
  return M;
}

/* On the seed at from, or on a fresh one. The seed is also written to to unless that is null. */
static int make(uint8_t pk[PK], uint8_t sk[SK], int fresh, const uint8_t *from, uint8_t *to) {
  room *r = take();
  if (!r) { memset(pk, 0x55, PK); memset(sk, 0, SK); if (to) draw(to); return -1; }
  sink k = {r->out, r->key, PK, SK, 0};
  const mldsa_io io = {&k, reveal, reply};
  if (fresh) draw(r->coins); else memcpy(r->coins, from, 32);
  clear();
  mldsa_keygen(&io, &r->work, r->none[0], 0, r->none[1], 0, r->none[2], 0, r->coins);
  if (!k.ok) memset(r->out, 0x55, PK);
  memcpy(pk, r->out, PK); memcpy(sk, r->key, SK);
  if (to) memcpy(to, r->coins, 32);
  return leave(r, 0, 0, k.ok);
}
int F(keygen_from_seed)(uint8_t pk[PK], uint8_t sk[SK], const uint8_t seed[32]) { return make(pk, sk, 0, seed, 0); }
int F(keygen)(uint8_t pk[PK], uint8_t sk[SK], uint8_t *seed) { return make(pk, sk, 1, 0, seed); }
/* Wipes and frees M. */
static int sign(uint8_t sig[SIG], uint8_t *M, size_t n, const uint8_t sk[SK], unsigned flags, int ext) {
  room *r = M && flags < 4 ? take() : 0;
  if (!r) { discard(M, n); memset(sig, 0, SIG); return -1; }
  sink k = {r->sig, r->out, SIG, 0, 0};
  const mldsa_io io = {&k, reveal, reply};
  if (!(flags & MLDSA_DETERMINISTIC)) draw(r->coins);
  memcpy(r->key, sk, SK); clear();
  (flags & MLDSA_QUICK ? ext ? mldsa_quick_mu : mldsa_quick : ext ? mldsa_sign_mu : mldsa_sign)
    (&io, &r->work, r->none[0], 0, M, n, r->key, SK, r->coins);
  memcpy(sig, r->sig, SIG);
  return leave(r, M, n, k.ok);
}
int F(sign)(uint8_t sig[SIG], const uint8_t *m, size_t mlen, const uint8_t *ctx, size_t ctxlen, const uint8_t sk[SK], unsigned flags) {
  return sign(sig, format(m, mlen, ctx, ctxlen), 2 + ctxlen + mlen, sk, flags, 0);
}
int F(sign_mu)(uint8_t sig[SIG], const uint8_t mu[64], const uint8_t sk[SK], unsigned flags) {
  uint8_t *M = malloc(64);
  if (M) memcpy(M, mu, 64);
  return sign(sig, M, 64, sk, flags, 1);
}
int F(verify)(const uint8_t *sig, size_t siglen, const uint8_t *m, size_t mlen, const uint8_t *ctx, size_t ctxlen, const uint8_t pk[PK]) {
  uint8_t *M = siglen == SIG ? format(m, mlen, ctx, ctxlen) : 0;
  room *r = M ? take() : 0;
  if (!r) { discard(M, 2 + ctxlen + mlen); return -1; }
  sink k = {r->out, r->coins, 1, 0, 0};
  const mldsa_io io = {&k, reveal, reply};
  memcpy(r->key, pk, PK); memcpy(r->sig, sig, SIG);
  mldsa_verify(&io, &r->work, r->key, PK, M, 2 + ctxlen + mlen, r->sig, SIG, r->none[0], 0);
  int ok = k.ok && r->out[0] == 1;
  return leave(r, M, 2 + ctxlen + mlen, ok);
}
