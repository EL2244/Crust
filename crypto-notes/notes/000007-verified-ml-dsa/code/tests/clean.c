/* What a call touches, shows and leaves. Inputs are read-only and end or begin at a page that cannot be read. Workspace, stack and registers hold junk at
   the start, and callbacks leave junk in all that they may change. Each call runs twice, the second time on other secrets with the reveals of the first,
   and once more with reveals that make it give up.
   With an argument, the junk differs from call to call, and arguments that an entry does not read are not empty.
   All code: replies lie in the workspace, preserved registers come back, the workspace is wiped, and the two runs leave the same stack.
   The binary (-DWORK=.. from image.spec): its part of the stack is zero and nothing below it is written; at callbacks and at the return the registers that
   carry no argument, pointer or preserved value are zero, and the flags are those of the last public comparison. */
#define _GNU_SOURCE
#include "mldsa.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
typedef uint8_t u8; typedef uint64_t u64; typedef unsigned __int128 u128;
struct { u64 r[32], flags, pc, host, pad; u128 v[32]; } R;
/* run loads R and jumps to pc. It returns 1, 2 or 3 when the code reaches reveal, reply or back, with the registers in R. */
int run(void); void reveal(void *, u8 *, u64), reply(void *, const u8 *, u64, const u8 *, u64), back(void);
#ifdef __x86_64__
enum { N = 16, SP = 4, FN = 0, FP = 15, OVER = 8, ARGS = 6, FLAGS = 0x8c1, EQUAL = 0x40 };
static const int arg[] = {7, 6, 2, 1, 8, 9};
static const u64 kept = 1 << 3 | 1 << 5 | 15 << 12, keptv = 0;
#define EACH(x) "k=0\n .irp r,rax,rcx,rdx,rbx,rsp,rbp,rsi,rdi,r8,r9,r10,r11,r12,r13,r14,r15\n" x "\n k=k+8\n .endr\n"
#define EACHV(x) ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n" x "\n .endr\n"
__asm__(".text\n run: .irp r,rbx,rbp,r12,r13,r14,r15\n push %\\r\n .endr\n mov %rsp,R+272(%rip)\n pushq R+256(%rip)\n popfq\n"
  EACHV("movdqa R+288+16*\\n(%rip),%xmm\\n") EACH("mov R+k(%rip),%\\r") "jmp *R+264(%rip)\n"
  ".macro stop name,why\n .globl \\name\n \\name: " EACH("mov %\\r,R+k(%rip)") "mov $\\why,%eax\n jmp host\n .endm\n stop reveal,1\n stop reply,2\n stop back,3\n"
  "host: mov R+272(%rip),%rsp\n pushfq\n popq R+256(%rip)\n" EACHV("movdqa %xmm\\n,R+288+16*\\n(%rip)") ".irp r,r15,r14,r13,r12,rbp,rbx\n pop %\\r\n .endr\n ret");
static void go(u64 to, u64 ret) { R.pc = to; *(u64 *)R.r[SP] = ret; }
static void leave(void) { R.pc = *(u64 *)R.r[SP]; R.r[SP] += 8; }
/* rbx holds the stack pointer before it was aligned, r10 its bit 3 */
static int frame(int i) { return i == 3 ? R.r[3] - R.r[SP] == 8 + R.r[10] : i == 10 ? (R.flags & FLAGS) == (R.r[10] ? 0 : EQUAL) : i != 5 && !R.r[i]; }
#else
enum { N = 32, SP = 31, FN = 9, FP = 28, OVER = 0, ARGS = 8 };
static const u64 FLAGS = 15ul << 28, EQUAL = 6ul << 28, kept = 0xffful << 18, keptv = 0xff00;
static const int arg[] = {0, 1, 2, 3, 4, 5, 6, 7};
/* x18, which the code leaves alone, points to R */
#define EACH(x) ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30\n" x " x\\n,[x18,8*\\n]\n .endr\n"
#define EACHV(x) ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n" x " q\\n,[x18,288+16*\\n]\n .endr\n"
#define HOST(x) ".irp n,19,20,21,22,23,24,25,26,27,28,29,30\n" x " x\\n,[sp,8*\\n-152]\n .endr\n .irp n,8,9,10,11,12,13,14,15\n" x " d\\n,[sp,8*\\n+32]\n .endr\n"
__asm__(".text\n run: sub sp,sp,160\n" HOST("str") "adrp x18,R\n add x18,x18,:lo12:R\n mov x0,sp\n str x0,[x18,272]\n ldr x0,[x18,248]\n mov sp,x0\n"
  "ldr x0,[x18,256]\n msr nzcv,x0\n" EACHV("ldr") EACH("ldr") "ldr x17,[x18,264]\n br x17\n"
  ".macro stop name,why\n .globl \\name\n \\name: str x18,[sp,-16]\n adrp x18,R\n add x18,x18,:lo12:R\n" EACH("str") "mov x0,\\why\n b host\n .endm\n stop reveal,1\n stop reply,2\n stop back,3\n"
  "host: ldr x1,[sp,-16]\n str xzr,[sp,-16]\n str x1,[x18,144]\n mov x1,sp\n str x1,[x18,248]\n mrs x1,nzcv\n str x1,[x18,256]\n" EACHV("str")
  "ldr x1,[x18,272]\n mov sp,x1\n" HOST("ldr") "add sp,sp,160\n ret");
static void go(u64 to, u64 ret) { R.pc = to; R.r[30] = ret; }
static void leave(void) { R.pc = R.r[30]; }
static int frame(int i) { return i == 30 ? (R.flags & FLAGS) == 2ul << 28 : i != 18 && i != 29 && !R.r[i]; }
#endif
#ifdef WORK
enum { BINARY = 1 };
#else
enum { BINARY = 0 };
#define WORK 131072, 131072, 131072, 131072, 131072, 131072
#endif
enum { ROOM = 1 << 18 }; static int JUNK = 0xa5, odd;
static void *const entry[] = {mldsa_keygen, mldsa_sign, mldsa_sign_mu, mldsa_quick, mldsa_quick_mu, mldsa_verify};
static const u64 works[] = {WORK};
typedef struct { u8 p[5000]; u64 n; } bytes;
static bytes out, sec, none; static u8 tape[1 << 20], left[3][ROOM]; static long calls, bad;
#define WANT(x) ((x) || (bad++, printf("call %ld, line %d: %s\n", calls, __LINE__, #x)))
static u64 seed = 1;
static u64 next(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed | 1; }
static bytes noise(u64 n) { bytes b = {.n = n}; for (u64 i = 0; i < n; i++) b.p[i] = (u8)(next() >> 8); return b; }
static int all(const u8 *p, u64 n, int a, int b) { while (n--) if (p[n] != a && p[n] != b) return 0; return 1; }
/* n bytes between pages that cannot be read, at the end or the start of one of six slots */
static u8 *place(int slot, const void *from, u64 n, int end, int rights) {
  static u8 *room; if (!room) room = mmap(0, 7 * ROOM, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  u8 *p = room + slot * ROOM + 4096; u64 pages = (n + 4095) & -4096ul;
  mprotect(p, ROOM - 4096, PROT_NONE); mprotect(p, pages, PROT_READ | PROT_WRITE); memset(p, JUNK, pages);
  if (from) memcpy(p + end * (pages - n), from, n);
  mprotect(p, pages, rights); return p + end * (pages - n); }
static void spoil(u64 keep, u64 keepv) { for (int i = 0; i < N; i++) { if (!(keep >> i & 1)) R.r[i] = next(); if (!(keepv >> i & 1)) R.v[i] = (u128)next() << 64 | next(); } R.flags = next() & FLAGS; }

static void once(int e, int again, int end, const bytes *in[4]) {
  static u8 stack[ROOM] __attribute__((aligned(16))); static const mldsa_io io = {&seed, reveal, reply};
  u64 n = works[e], a[10] = {(u64)place(4, &io, sizeof io, end, PROT_READ), (u64)place(5, 0, n, end, PROT_READ | PROT_WRITE)}, at = 0, replies = 0;
  for (int i = 0; i < 4; i++) { a[2 + 2 * i] = (u64)place(i, in[i]->p, in[i]->n, end, PROT_READ); a[3 + 2 * i] = in[i]->n; }
  u8 *top = stack + ROOM - 64 - OVER, *low = BINARY ? top - MLDSA_STACK_BYTES : stack, *work = (u8 *)a[1]; memset(stack, JUNK, ROOM);
  seed = 2 * calls + 1; spoil(0, 0); R.r[SP] = (u64)top; if (N == 32) R.r[18] = (u64)&R;
  for (int i = 0; i < 10; i++) if (i < ARGS) R.r[arg[i]] = a[i]; else ((u64 *)(top + OVER))[i - ARGS] = a[i];
  go((u64)entry[e], (u64)back); __typeof__(R) S = R; u8 above[64 + OVER]; memcpy(above, top, sizeof above);
  for (int k; (k = run()) != 3; leave(), spoil(kept | 1ul << SP | (u64)(N == 32) << 30, keptv)) {
    u8 *p = (u8 *)R.r[arg[1]]; u64 m = R.r[arg[2]], used = 1ul << SP | 1ul << FN | 1ul << FP;
    WANT(R.r[arg[0]] == (u64)io.ctx && (R.r[SP] + OVER) % 16 == 0 && (k == 1 || (u64)p - a[1] <= n - m && R.r[arg[3]] - a[1] <= n - R.r[arg[4]]));
    if (k == 2) { replies++; if (!again) { memcpy(out.p, p, out.n = m); memcpy(sec.p, (u8 *)R.r[arg[3]], sec.n = R.r[arg[4]]); } }
    else if (again == 2) { memset(p, 0, m); *p = 2 * (m == 8); }
    else { if (again) memcpy(p, tape + at, m); else memcpy(tape + at, p, m); at += m; }
    for (int i = 0; i < 3 + k; i++) used |= 1ul << arg[i];
    for (int i = 0; BINARY && i < N; i++) { WANT(used >> i & 1 || frame(i) || R.r[i] == S.r[i] && kept >> i & 1 && (i == 5 || i == 18 || i == 29)); WANT(R.v[i] == (keptv >> i & 1 ? S.v[i] : 0)); }
    if (BINARY) WANT(R.r[FP] - a[1] < n && (k == 2 || R.r[arg[3]] == (m == 8 ? 8 : 1)) && (u8 *)R.r[SP] >= low + 16000);
    u8 *sp = (u8 *)R.r[SP], *from = BINARY ? low : sp - 256; memset(from, JUNK, (u64)(sp - from)); }
  WANT(replies == 1 && R.r[SP] == (u64)top + OVER && !memcmp(above, top, sizeof above));
  for (int i = 0; i < N; i++) { int ret = N == 32 && i == 30;
    if (i != SP && (BINARY || kept >> i & 1) && (BINARY || i != 18)) WANT(R.r[i] == (kept >> i & 1 || ret ? S.r[i] : 0));
    if (BINARY) WANT(R.v[i] == (keptv >> i & 1 ? S.v[i] : 0)); else if (keptv >> i & 1) WANT((u64)R.v[i] == (u64)S.v[i]); }
  WANT(all(work, n, 0, BINARY ? 0 : JUNK) && all((u8 *)(a[1] & -4096ul), a[1] % 4096, JUNK, JUNK) && all(work + n, -(a[1] + n) % 4096, JUNK, JUNK));
  if (BINARY) WANT((R.flags & FLAGS) == EQUAL && all(low, MLDSA_STACK_BYTES, 0, 0) && all(stack, (u64)(low - stack), JUNK, JUNK));
  memcpy(left[again], stack, ROOM); }
static void call(int e, bytes inp, bytes msg, bytes priv, bytes coins) {
  if (odd) { JUNK = (int[]){1, 0x5a, 0x80, 0xff}[calls / 2 % 4]; if (e == 5) coins = noise(9); else inp = noise(5); if (!e) msg = noise(6), priv = noise(7); }
  for (int end = 0; end < 2; end++) { bytes p = e == 5 ? priv : noise(priv.n), c = noise(coins.n); calls++;
    once(e, 0, end, (const bytes *[]){&inp, &msg, &priv, &coins}); once(e, 1, end, (const bytes *[]){&inp, &msg, &p, &c});
    WANT(!memcmp(left[0], left[1], ROOM)); once(e, 2, end, (const bytes *[]){&inp, &msg, &p, &c}); } }

int main(int argc, char **argv) {
  odd = argc > 1; (void)argv;
  static const u64 lengths[] = {1, 7, 64, 71, 72, 73, 207, 208, 209, 1000};
  for (int i = 0; i < 10 && !bad; i++) { call(0, none, none, none, noise(32)); bytes pk = out, sk = sec, m = noise(lengths[i]);
    for (int e = 1; e < 5; e++) { call(e, none, e % 2 ? m : noise(64), sk, noise(32)); bytes s = out;
      call(5, pk, m, s, none); WANT(out.n == 1 && out.p[0] == e % 2);
      s.p[s.n - 1] = 255; call(5, pk, m, s, none); s.n--; call(5, pk, m, s, none);
      call(e, none, e % 2 ? none : noise(63), sk, noise(32)); call(e, none, m, pk, noise(32)); } }
  printf("clean: %ld calls, %s\n", calls, bad ? "FAILED" : "passed"); return bad != 0;
}
