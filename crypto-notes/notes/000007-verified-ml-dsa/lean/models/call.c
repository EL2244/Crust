/* Whole calls of a binary on this processor, made and served by compiled C and watched with ptrace. call IMAGE SEED ROUNDS [step]
   entries.h, which calls.py writes from mldsa.h and image.spec, holds the calls. The output has the format of Calls.lean.
   Caller and callbacks write junk to all registers and tell the compiler so, which then keeps those that the C convention preserves. */
#define _GNU_SOURCE
#include <elf.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>
#include "mldsa.h"
typedef uint64_t u64; typedef unsigned __int128 u128; typedef uint8_t u8;
enum { LO = 0x10000, HI = 0x48000, FRAME = 0x1000 }; /* all that the model sees lies in [LO, HI) */
struct buf { u8 *p; u64 n; };
static struct { u64 code, which, arg[5], done; mldsa_io *io; mldsa_work *work; struct buf a[4]; } *C;
#include "entries.h"
static u64 *const junk = (u64 *)0x48400; static u128 *const junkv = (u128 *)0x48800; /* in the page of C */
#if defined(__x86_64__)
#define N 16
#define REGS gregs
#define ALL() __asm__ __volatile__(".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n movdqa 0x48800+16*\\n,%%xmm\\n\n .endr\n k=0\n" \
  ".irp r,rax,rcx,rdx,rbx,,rbp,rsi,rdi,r8,r9,r10,r11,r12,r13,r14,r15\n .ifnb \\r\n mov 0x48400+k,%%\\r\n .endif\n k=k+8\n .endr" ::: "rax", "rcx", "rdx", "rbx", "rbp", "rsi", "rdi", \
  "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15", "cc", "memory")
static const u64 TRAP = 0xcc, MASK = 0xff, SP = 4;
#else
#define N 32
#define REGS regs
/* x29 cannot be named to the compiler, which saves it with the frame of each function. */
#define R(p) #p "0", #p "1", #p "2", #p "3", #p "4", #p "5", #p "6", #p "7", #p "8"
#define ALL() __asm__ __volatile__("mov x0,0x8800\n add x0,x0,0x40,lsl 12\n .irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n ldr q\\n,[x0,16*\\n]\n .endr\n" \
  "sub x0,x0,0x400\n .irp n,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0\n ldr x\\n,[x0,8*\\n]\n .endr" \
  ::: R(x), "x9", R(x1), "x19", R(x2), "x30", R(v), "v9", R(v1), "v19", R(v2), "v29", "v30", "v31", "cc", "memory")
static const u64 TRAP = 0xd4200000, MASK = 0xffffffff, SP = 31;
#endif
#define KEEP(k, v) (C->arg[k] = (u64)(v))
#define SPOIL() do { volatile u8 x[400]; for (int i = 0; i < 400; i++) x[i] = (u8)(i | 1); ALL(); } while (0)
/* The fourth argument, which mldsa.h leaves out, is the size of the words. */
static void reveal(void *c, u8 *p, u64 n, u64 size) { KEEP(0, c); KEEP(1, p); KEEP(2, n); KEEP(3, size); SPOIL(); }
static void reply(void *c, const u8 *p, u64 n, const u8 *q, u64 m) { KEEP(0, c); KEEP(1, p); KEEP(2, n); KEEP(3, q); KEEP(4, m); SPOIL(); }
static void caller(void) { raise(SIGSTOP); ALL(); enter(); C->done = 1; _exit(0); }

static u64 x; static u64 rnd(void) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x; }
static u64 sum(u64 h, u64 v) { h = (h ^ v) * 0x100000001b3; return h ^ h >> 32; }
static u64 over(u64 h, u64 a, u64 b) { for (; a < b; a++) h = sum(h, *(u8 *)a); return h; }
static void hex(const u8 *p, u64 n) { for (putchar(' '), putchar('.'); n--; p++) printf("%02x", *p); }
static pid_t pid; static struct { u64 r[32], ip, flags; u128 v[32]; } S; static struct user_regs_struct g;
static void get(int all) {
  struct iovec i = {&g, sizeof g}; ptrace(PTRACE_GETREGSET, pid, NT_PRSTATUS, &i);
#if N == 16
  u64 r[] = {g.rax, g.rcx, g.rdx, g.rbx, g.rsp, g.rbp, g.rsi, g.rdi, g.r8, g.r9, g.r10, g.r11, g.r12, g.r13, g.r14, g.r15};
  memcpy(S.r, r, sizeof r); S.ip = g.rip; S.flags = g.eflags & 0xcd5; struct user_fpregs_struct f; void *v = f.xmm_space;
#else
  memcpy(S.r, g.regs, 248); S.r[31] = g.sp; S.ip = g.pc; S.flags = g.pstate >> 28 & 15; struct user_fpsimd_struct f; void *v = f.vregs;
#endif
  if (all) { i = (struct iovec){&f, sizeof f}; ptrace(PTRACE_GETREGSET, pid, NT_PRFPREG, &i); memcpy(S.v, v, 16 * N); }
}
static int go(int how) { int s; ptrace(how, pid, 0, 0); waitpid(pid, &s, 0); if (!WIFSTOPPED(s) || WSTOPSIG(s) != SIGTRAP) return 0; get(0); return 1; }
static void regs(const u64 *r, const u128 *v) {
  for (int k = 0; k < N; k++) printf(" %lx", r[k]);
  for (int k = 0; k < N; k++) if (v[k] >> 64) printf(" %lx%016lx", (u64)(v[k] >> 64), (u64)v[k]); else printf(" %lx", (u64)v[k]);
}
static u64 stops[3], saved[3];
static void traps(int on) {
  for (int k = 0; k < 3; k++) {
    u64 w = (u64)ptrace(PTRACE_PEEKTEXT, pid, stops[k], 0); if (on) saved[k] = w & MASK;
    ptrace(PTRACE_POKETEXT, pid, stops[k], (w & ~MASK) | (on ? TRAP : saved[k]));
  }
}
/* Runs until the processor leaves the image; one instruction at a time if asked. */
static int stepping; static u64 size, steps, low, trace;
static int out(void) {
  if (stepping) {
    for (; S.ip - C->code < size; steps++) {
      trace = sum(trace, S.ip); for (int k = 0; k < N; k++) if (k != 18) trace = sum(trace, S.r[k]);
      if (!go(PTRACE_SINGLESTEP)) return 0;
      if (S.r[SP] < low) low = S.r[SP];
    }
    return 1;
  }
  traps(1); int ok = go(PTRACE_CONT); traps(0);
#if N == 16
  S.ip = --g.rip; struct iovec i = {&g, sizeof g}; ptrace(PTRACE_SETREGSET, pid, NT_PRSTATUS, &i);
#endif
  return ok;
}
static void mix(void) { for (int k = 0; k < N; k++) { junk[k] = rnd(); junkv[k] = (u128)rnd() << 64; junkv[k] |= rnd(); } }
static u8 image[1 << 16], one[1 << 17], two[1 << 17]; static u64 n1, n2;
/* One call, in a layout drawn at random. The reply goes to one and two. */
static void call(int e, struct buf inp, struct buf msg, struct buf priv, struct buf coins) {
  struct buf in[4] = {inp, msg, priv, coins};
  for (u64 a = LO; a < HI; a += 8) *(u64 *)a = rnd();
  mix();
  int n = 8, o[8]; u64 at = LO, base = 0;
  for (int k = 0; k < n; k++) { int j = (int)(rnd() % (u64)(k + 1)); o[k] = o[j]; o[j] = k; }
  for (int k = 0; k < n; k++) {
    int j = o[k]; u64 gap = rnd() % 4 ? rnd() % 200 : 0, al = j == 0 || j == 1 ? 16 : j < 4 ? 8 : 1; at = (at + gap + al - 1) & -al;
    if (j == 0) { C->code = at; memcpy((void *)at, image, size); at += size; }
    if (j == 1) { base = at; at += MLDSA_STACK_BYTES + FRAME; }
    if (j == 2) { C->io = (void *)at; at += sizeof *C->io; }
    if (j == 3) { C->work = (void *)at; at += entry[e].work; }
    if (j > 3) { C->a[j - 4] = (struct buf){(u8 *)at, in[j - 4].n}; memcpy((void *)at, in[j - 4].p, in[j - 4].n); at += in[j - 4].n; }
  }
  if (at > HI) abort();
  C->io->reveal = (void *)reveal; C->io->reply = reply; C->which = (u64)e; C->done = 0; n1 = n2 = 0;
  __builtin___clear_cache((char *)LO, (char *)HI); fflush(stdout);
  if (!(pid = fork())) {
    static ucontext_t u; ptrace(PTRACE_TRACEME, 0, 0, 0); getcontext(&u); memset(u.uc_mcontext.REGS, 0, sizeof u.uc_mcontext.REGS);
    u.uc_stack.ss_sp = (void *)base; u.uc_stack.ss_size = MLDSA_STACK_BYTES + FRAME; makecontext(&u, caller, 0); setcontext(&u);
  }
  waitpid(pid, 0, 0);
  do if (!go(PTRACE_SINGLESTEP)) abort(); while (S.ip != C->code + entry[e].at);
  get(1); u64 top = low = S.r[SP], back = N == 16 ? *(u64 *)top : S.r[30]; steps = trace = 0;
  for (u64 a = base; a < top; a++) *(u8 *)a = (u8)rnd();
  mix();
  printf("start %s %lx %lx %lx %lx %lx |", entry[e].name, C->code, (u64)C->io, (u64)C->work, back, S.flags);
  for (int k = 0; k < 4; k++) printf(" %lx %lx", (u64)C->a[k].p, C->a[k].n);
  printf(" |"); for (u64 k = 0; k < sizeof *C->io / 8; k++) printf(" %lx", ((u64 *)C->io)[k]);
  printf(" |"); regs(S.r, S.v); printf(" |"); regs(junk, junkv); printf(" |"); hex((u8 *)LO, HI - LO); puts("");
  stops[0] = (u64)reveal; stops[1] = (u64)reply; stops[2] = back;
  while (out() && S.ip != back) {
    u64 f = S.ip; if (f != (u64)reveal && f != (u64)reply) break;
    get(1); printf("out %lx %lx", S.ip, S.flags); regs(S.r, S.v);
    printf("\nmem %lx\n", over(over(0, LO, top - MLDSA_STACK_BYTES), top, HI));
    while (S.ip - C->code >= size && go(PTRACE_SINGLESTEP)) ;
    u64 *a = C->arg; if (a[0] != (u64)C->io->ctx) puts("another context word");
    if (f == (u64)reveal) { printf("reveal"); for (u64 k = 0; k < a[2]; k += a[3]) { u64 w = 0; memcpy(&w, (u8 *)a[1] + k, a[3]); printf(" %lx", w); } }
    else { printf("reply"); hex((u8 *)a[1], n1 = a[2]); hex((u8 *)a[3], n2 = a[4]); memcpy(one, (u8 *)a[1], n1); memcpy(two, (u8 *)a[3], n2); }
    get(1); printf("\nleave %lx", S.ip); regs(S.r, S.v); puts("");
  }
  if (S.ip == back) {
    get(1); u64 h = over(over(1, top - MLDSA_STACK_BYTES, top), (u64)C->work, (u64)C->work + entry[e].work);
    printf("last %lx", S.flags); regs(S.r, S.v); printf(" %lx\nmem %lx %lx\n", h, over(over(0, LO, top - MLDSA_STACK_BYTES), top, HI), over(0, top - MLDSA_STACK_BYTES, top));
    if (stepping) printf("steps %lu %lu %lx\n", steps, top - low, trace);
    go(PTRACE_CONT);
  }
  if (!C->done) { puts("fault"); kill(pid, SIGKILL); waitpid(pid, 0, 0); }
}
static struct buf copy(const u8 *p, u64 n) { struct buf b = {malloc(n + 1), n}; memcpy(b.p, p, n); return b; }
static struct buf noise(u64 n) { struct buf b = {malloc(n + 1), n}; for (u64 k = 0; k < n; k++) b.p[k] = (u8)rnd(); return b; }
static int find(const char *s) { int e = 0; while (strcmp(entry[e].name, s)) e++; return e; }
/* Each round: a key, signatures in all forms, verification of good and of damaged signatures, and inputs of wrong length. step ends after one quick signature.
   ROUNDS below 0: one call of verify, for an image with a short program in that place. */
int main(int c, char **v) {
  FILE *f = c > 3 ? fopen(v[1], "rb") : 0;
  if (!f || (size = fread(image, 1, sizeof image, f)) == sizeof image) return 2;
  x = 88172645463325252ul * (2 * (u64)atoi(v[2]) + 1); stepping = c > 4;
  mmap((void *)LO, HI - LO, 7, MAP_FIXED | MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  C = mmap((void *)HI, 4096, 3, MAP_FIXED | MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  cpu_set_t u; CPU_ZERO(&u); CPU_SET(sched_getcpu(), &u); if (stepping) sched_setaffinity(0, sizeof u, &u);
  struct buf no = noise(0); int r = atoi(v[3]);
  if (r < 0) return call(find("verify"), noise(100), noise(30), noise(200), noise(7)), 0;
  do {
    call(find("keygen"), no, no, no, noise(32)); struct buf pk = copy(one, n1), sk = copy(two, n2), m = noise(2 + rnd() % 400);
    for (int q = stepping; q < 2 && r; q++) {
      call(find(q ? "quick" : "sign"), no, m, sk, noise(32)); struct buf s = copy(one, n1);
      call(find("verify"), pk, m, s, no); if (stepping) break;
      s.p[rnd() % s.n] ^= 1; call(find("verify"), pk, m, s, no); s.n--; call(find("verify"), pk, m, s, no);
      call(find(q ? "quick_mu" : "sign_mu"), no, noise(64), sk, noise(32)); call(find(q ? "quick_mu" : "sign_mu"), no, noise(63), sk, noise(32));
      call(find(q ? "quick" : "sign"), no, m, pk, noise(32));
    }
  } while (--r > 0);
}
