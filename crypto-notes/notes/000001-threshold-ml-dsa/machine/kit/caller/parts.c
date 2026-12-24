/* Single functions of the two programs in caller/, with system calls that fail, clocks that jump and links that misbehave. PARTY: moulin.c; GLUE: glue.c; else coord_tool.c. Built by parts.sh. */
#ifdef GLUE
#include <stdio.h>
#include "glue.c"
int main(void) { int bad = 0; for (int task = 0; task < 6; task++) for (int k = 1; k < 9; k++) { uint8_t h[608] = {0, task, 3, 1, 5 + k, 32, 2 + k % 3, 5 + k}; uint64_t a, b;
#ifdef QUORUM
    h[5] = k; bad |= prog_depth != PROG_STACK_BYTES + 524288;
#endif
    sizes(h, &a, &b); bad |= !p_j_room(a, b, h) || p_j_room(a - 1, b, h) || p_j_room(a, b - 1, h); }
  printf("%s the stores have the room that the entries ask for, and no more\n", bad ? "FAIL" : "ok  "); return bad; }
#else
#define _GNU_SOURCE
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/random.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/wait.h>
static int bad, advice, first, asleep, told_all[2];
static int advise(void *p, size_t n, int how) { return how == MADV_UNMERGEABLE && advice ? errno = advice, -1 : madvise(p, n, how); }
static int clock_at(clockid_t c, struct timespec *t) { int r = clock_gettime(c, t); if (c == CLOCK_BOOTTIME) t->tv_sec += asleep; return r; }
static ssize_t one_byte(void *p, size_t n, unsigned x) { (void)x; memset(p, 0xc7, n ? 1 : 0); return !!n; }
static unsigned long caps;
#ifdef __x86_64__
#include <cpuid.h>
static unsigned maker, model; static int unbypassed;
#undef __cpuid
#define __cpuid(l, a, b, c, d) ((void)c, (void)d, a = l == 1 ? model : 7, b = l == 0 ? maker : 7)
#define prctl(o, ...) (o == PR_SET_SPECULATION_CTRL ? memcmp((long[]){__VA_ARGS__}, (long[]){PR_SPEC_STORE_BYPASS, PR_SPEC_DISABLE, 0, 0}, 32) ? 9 : unbypassed++ : prctl(o, __VA_ARGS__))
#endif
#define getauxval(x) (caps ? caps : getauxval(x))
#define madvise advise
#define clock_gettime clock_at
#define getrandom one_byte
#define getpid() (first ? 1 : getpid())
#define raise(s) (first ? 0 : raise(s))
#define kill(p, s) (first ? write(told_all[1], "k", 1) : kill(p, s))
#define main tool_main
#include "system.c"
#ifdef PARTY
#include "moulin.c"
#else
#include "coord_tool.c"
#endif
#undef main
#define SAY(what, ok) (printf("%s %s\n", (ok) ? "ok  " : (bad++, "FAIL"), what), fflush(stdout))
#define ENDS(...) ({ int s_ = 0; fflush(stdout); pid_t p_ = fork(); if (!p_) { alarm(9); close(2); __VA_ARGS__; _exit(0); } waitpid(p_, &s_, 0); WIFEXITED(s_) ? WEXITSTATUS(s_) : -1; })      /* the exit code of a child */
static void __attribute__((noinline)) paint(void) { volatile u8 x[1 << 14]; for (int i = 0; i < 1 << 14; i++) x[i] = 0; }
static int __attribute__((noinline, no_sanitize_address)) below(const u8 *x, int n) { const u8 *p = __builtin_frame_address(0); for (int i = 1 << 13; i > n; i--) { int k = 0; while (k < n && p[k - i] == x[k]) k++; if (k == n) return 1; } return 0; }
static int option_on(int fd, int level, int name) { int x = 0; socklen_t n = sizeof x; return !getsockopt(fd, level, name, &x, &n) && x; }
static int cleared(void) { static u8 w[64] __attribute__((aligned(64))); u64 r = 0; int any = 0;      /* registers that hold ones before clear_wide */
#ifdef __x86_64__
  if (__builtin_cpu_supports("avx512f")) { __asm__ __volatile__("vpternlogd $255,%%zmm31,%%zmm31,%%zmm31\n kxnorw %%k7,%%k7,%%k7" ::: "memory"); clear_wide(); __asm__ __volatile__("vmovdqa64 %%zmm31,%0\n kmovw %%k7,%k1" : "=m"(w), "=r"(r)); for (int i = 0; i < 64; i++) any |= w[i]; }
  if (__builtin_cpu_supports("avx2")) { __asm__ __volatile__("vpcmpeqd %%ymm15,%%ymm15,%%ymm15" ::: "xmm15", "memory"); clear_wide(); __asm__ __volatile__("vmovdqa %%ymm15,%0" : "=m"(w)); }
#else
  __asm__ __volatile__("mov x18,#1\n movi v31.16b,#255" ::: "x18", "v31", "memory"); clear_wide(); __asm__ __volatile__("str q31,%0\n mov %1,x18" : "=m"(*(u8 (*)[16])w), "=r"(r));
#endif
  for (int i = 0; i < 64; i++) any |= w[i];
  return !any && !r; }
static int steadied(void) { u64 r = 0;
#ifdef __x86_64__
  static const unsigned on[][3] = {{1, 0xc06f2, 1}, {1, 0xa06d1, 1}, {1, 0x606a6, 1}, {1, 0x1806f8, 1}, {1, 0x80658, 1}, {1, 0x50657, 0}, {1, 0x806f8, 0}, {0, 0xc06f2, 0}, {0, 0xa10f11, 0}};      /* Intel's, signature, asks for SSBD */
  for (int i = 0; i < 9; i++) if (ENDS(maker = on[i][0] ? signature_INTEL_ebx : signature_AMD_ebx, model = on[i][1], steady(), steady(), _exit(unbypassed)) != (int)on[i][2]) return 0;
#endif
  steady();
#ifdef __x86_64__
  __asm__ __volatile__("stmxcsr %0" : "=m"(*(uint32_t *)&r)); return r == 0x1fbf;
#else
  if (!(getauxval(AT_HWCAP) & 1 << 24)) return 1;
  int ok = 1; for (int on = 0; on < 2; on++) { __asm__ __volatile__(".inst 0xd503405f"); caps = on ? 1 << 24 : ~(1ul << 24); steady(); __asm__ __volatile__("mrs %0,s3_3_c4_c2_5" : "=r"(r)); ok &= (r >> 24 & 1) == on; }      /* DIT, if and only if the kernel reports it */
  caps = 0; return ok;
#endif
}
int main(void) { static u8 x[4096], k[64]; char at[40]; signal(SIGPIPE, SIG_IGN);
#ifdef PARTY
  SAY("a kernel without merging of pages serves", (advice = EINVAL, ENDS(room(9))) == 0); SAY("another refusal of the kernel ends the program", (advice = EPERM, ENDS(room(9))) == 2); advice = 0;
  gap = clk(CLOCK_BOOTTIME) - clk(CLOCK_MONOTONIC); asleep = 5; SAY("a suspend is seen once", slept() && !slept()); asleep = 9; SAY("and the next one again", slept());
  SAY("wide registers are cleared", cleared()); SAY("the processor is set for constant time", steadied());
  SAY("eight processes", SLOTS == 8);
  hid_ = (void *)room(sizeof hid); desk = room(checks_room); memset(desk, 1, checks_room); wipe_all(); SAY("a cut clears the workspace of the tests", !memchr(desk, 1, checks_room));
  SAY("the stack of the handler is taken at once", ENDS(setenv("MOULIN_UNLOCKED", "1", 1); harden(); u8 v = 0; mincore((void *)(((uintptr_t)alt + sizeof alt / 2) & ~(uintptr_t)(getpagesize() - 1)), 1, &v); _exit(v & 1 ? 0 : 3)) == 0);
  { struct stat s; mode_t was = umask(0); unlink("lock"); SAY("the lock is private without the mask", !fstat(lock("."), &s) && (s.st_mode & 0777) == 0600); umask(was); }
#ifdef QUORUM
  { u8 *g = mmap(0, 8192, PROT_READ, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); mprotect(g + 4096, 4096, PROT_NONE); SAY("a short frame is not read as a name", ENDS(filed("true", POLL, g + 4090, 6, 0)) == 0); }
  { int e[2], keep = dup(2); pipe2(e, O_NONBLOCK); dup2(e[1], 2); warn((u8[]){3, 193, 5, 3}); int none = read(e[0], x, 99); warn((u8[]){3, 193, 5, 2}); dup2(keep, 2); SAY("a low margin is told", none < 0 && read(e[0], x, 99) > 0); }
#endif
  coins(x, 64); SAY("coins that come byte by byte", x[0] == 0xc7 && x[63] == 0xc7);
  setenv("MOULIN_INDEX", "9", 1); setenv("MOULIN_KEY", "x", 1); SAY("APPROVE gets index and key anew", approved("cat > /dev/null; [ $MOULIN_INDEX$MOULIN_KEY = 3k ]", "k", 3, x, 9));
  SAY("a message that cannot be written whole asks nobody", ENDS(signal(SIGXFSZ, SIG_IGN); setrlimit(RLIMIT_FSIZE, &(struct rlimit){99, 99}); approved("true", "k", 3, x, 999)) == 2);
  pipe(told_all); SAY("process 1 tells the links and ends", ENDS(first = 1; ended(SIGTERM)) == 0 && (close(told_all[1]), read(told_all[0], x, 1) == 1));
  int l = -1, port; for (port = 20000 + getpid() % 20000; l < 0 && port < 60000; port += 997) { snprintf(at, sizeof at, "tcp:127.0.0.1:%d", port); if (!ENDS(_exit(sock(at, 1) < 0))) l = sock(at, 1); }
  int c = sock(at, 0); SAY("links on TCP send at once", option_on(l, IPPROTO_TCP, TCP_NODELAY) && option_on(c, IPPROTO_TCP, TCP_NODELAY) && option_on(l, SOL_SOCKET, SO_REUSEADDR));
  SAY("a port in use is refused", ENDS(_exit(sock(at, 1) < 0 ? 2 : 0)) == 2); SAY("a missing socket is refused", ENDS(_exit(sock("unix:/nowhere/x", 0) < 0 ? 2 : 0)) == 2);
#elif defined QUORUM
  wait_ = 5; slow = 9; span = 5; memset(k, 0x11, 64);
  for (int e = -1; e < 17; e++) for (int over = e < 0; over < 2; over++) { static const u8 bits[] = {0, 19, 19, 19, 19, 24, 24, 14, 17, 15, 0, 13}; int s[2]; lane *l = L; buf a;      /* unasked answers and long ones are not read */
    socketpair(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK, 0, s); l->fd = s[0]; l->up = 1; if (e >= 0) ask(l, e, 0, 0, 0, 0, 0, &a);
    put(x, 4, (1u << (e > 0 && e < 12 ? bits[e] : 0)) + over); x[4] = 0; write(s[1], x, 5); take(l); if ((l->fd < 0) != over) SAY("the bound on an answer", 0); hang(l); close(s[1]); }
  SAY("bounds on answers", 1);
  nl = 1; L->up = 1; L->fd = -1; L->miss = 1; L->next = now() + 99; L->used = now(); before(wait_); int rest = *behind; before(slow); SAY("a resting link is left behind, but not in runs", rest && !*behind); nl = 0;
  ch.nd = 2; memcpy(ch.disp, "\0\1\2\3", 4); SAY("pairs", paired(3, (u8 *)"\2", 1) && paired(2, (u8 *)"\3", 1) && paired(0, (u8 *)"\1", 1) && !paired(3, (u8 *)"\1", 1) && !paired(2, (u8 *)"\0", 1));
  memset(&ch, 0, sizeof ch); memset(of, 255, sizeof of); ch.N = 5; ch.T = 3; ch.f = 1; int e2[2], keep2 = dup(2); pipe2(e2, O_NONBLOCK); dup2(e2[1], 2); F.nc = 2; F.cheat[1] = 1; int j = judge(1); dup2(keep2, 2); x[read(e2[0], x, 999)] = 0;
  SAY("more than f names are cancelled", j < 0 && !strcmp((char *)x, "the findings are cancelled\n")); SAY("findings end with the judgement", !F.nc && !F.open);
  for (int t = 0; t < 2; t++) { memcpy(M + 64, t ? "test of sharing 1" : "best of sharing 1", mn = 17); load(); if (test != t) SAY("a test of sharing", 0); }
  setenv("X", "1073741824", 1); int in = ENDS(option("X", 0)); setenv("X", "1073741825", 1); SAY("times up to 2^30", in == 0 && ENDS(option("X", 0)) == 2);
  setenv("COORD_STATE", "state", 1); save(); SAY("the state is kept whole", slurp("state", (u8 *)M, sizeof M) == 128 + (long)sizeof ch);
  SAY("room for 128 parties and 256 links", sizeof of / sizeof *of >= 128 && sizeof use / sizeof *use >= 256 && sizeof L / sizeof *L >= 256 && sizeof behind >= 256 && sizeof list >= 128 && sizeof aye >= 128 && sizeof nay >= 128 && sizeof keep >= 128);
  { line a = {{0}}; u8 y[48]; memset(y, 0xc7, 48); paint(); nonce(&a, 0); SAY("no coins on the stack", !below(y, 48)); }
  { static u8 h[64], y[64]; paint(); hmac(h, k, x, 9); memset(y, 0x11 ^ 0x5c, 64); SAY("no key on the stack", !below(y, 64)); paint(); sha3_512(h, k, 64); SAY("no state on the stack", !below(h, 64)); }
#else
  memcpy(S, "\0\1\2", 3); buf m[3] = {{x, 0}, {(u8 *)"\2\2", 2}, {(u8 *)"\1", 1}}; SAY("a complaint has one byte", complaints(3, m) == 2 && F.nc == 1 && F.cheat[0] == 1 && F.np == 1);
  out = "o"; SAY("a signature is no miss", ENDS(close(1); open("/dev/null", O_WRONLY); told("signed"); int a = missed; told("unsigned"); _exit(a + 2 * missed)) == 6);
  SAY("room for 256 links", sizeof S >= 256 && sizeof num / sizeof *num >= 256 && sizeof up / sizeof *up >= 256 && sizeof L / sizeof *L >= 256);
#endif
  return bad; }
#endif
