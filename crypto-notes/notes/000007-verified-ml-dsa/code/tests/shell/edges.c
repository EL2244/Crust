/* The decisions of the shell for one set (-DSET=..; shell.c is included). The test simulates the entries, the allocator, the coins, the stack pointer
   and the system call that blocks signals and the features of the processor, and checks what the shell passes on, returns and restores, and the order
   of its actions: a allocates memory, f frees it, w wipes, b blocks signals, u unblocks them, d draws coins, E is the entry; letters for assembly are
   in ran. */
#define _GNU_SOURCE
#include "mldsa.h"
#include <malloc.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/random.h>
#include <sys/syscall.h>
#include <unistd.h>
typedef uint8_t u8; typedef uint64_t u64;
static long checks, bad;
#define WANT(x) (checks++, (x) || (bad++, printf("line %d: %s\n", __LINE__, #x)))
static int all(const u8 *p, u64 n, int v) { while (n--) if (p[n] != v) return 0; return 1; }
const char *__asan_default_options(void) { return "detect_leaks=0"; }
static u8 *just(const u8 *p, u64 n) { return memcpy(malloc(n), p, n); }      /* the sanitizer sees a read beyond */
static int cancel(void) { int s; pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &s); pthread_setcancelstate(s, 0); return s; }
static u64 mask(void) { u64 s = 0; syscall(SYS_rt_sigprocmask, SIG_BLOCK, 0, &s, 8); return s; }
#ifdef __aarch64__
static u64 mode(void) { u64 m = 0; if (getauxval(AT_HWCAP) & HWCAP_DIT) __asm__ __volatile__("mrs %0, s3_3_c4_c2_5" : "=r"(m)); return m; }
static void set(int on) { if (getauxval(AT_HWCAP) & HWCAP_DIT) __asm__ __volatile__("msr s3_3_c4_c2_5, %0" :: "r"((u64)on << 24)); }
#else
static u64 mode(void) { return __builtin_ia32_stmxcsr(); }
static void set(int on) { __builtin_ia32_ldmxcsr(on ? 0x3f81 : 0x1f80); }
#endif
/* The play: what the next call finds and what it did. */
static struct { u64 n, m, byte, fail, coins, blocked, sp, attr; const char *entry; u8 in[4][5000]; u64 len[4], asked, taken, freed, drawn, looked, closed, off; char did[99]; } P;
static void did(char c) { P.did[strlen(P.did)] = c; }
/* c: general registers cleared, then x18 (C), or before them zmm16 and up (Z) and ymm (Y) or xmm (X). M, S, I: mode set, with barriers. R: mode restored. */
static void ran(const char *s) { static const char *const part[] = {"cmovi", "ceax", "Cx18,", "Zzmm", "Yvzero", "X pxor", "Mstmx", "Mmrs", "S30ff", "Iisb", "Rldmx", "Rmsr"};
  for (int i = 0; i < 12; i++) if (strstr(s, part[i] + 1)) return did(*part[i]); }
static jmp_buf out;
static void entry(const char *name, const mldsa_io *io, mldsa_work *w, const u8 *p[4], const u64 n[4]) {
  static u8 x[5000], y[5000]; P.entry = name; did('E'); WANT(cancel() == PTHREAD_CANCEL_DISABLE && (u64)w % 8 == 0);
  for (int i = 0; i < 4; i++) { WANT(p[i] && (p[i] + n[i] <= (u8 *)w || p[i] >= (u8 *)(w + 1))); memcpy(P.in[i], p[i], P.len[i] = n[i]);
    for (int j = 0; j < i; j++) WANT(p[i] != p[j] && (p[i] + n[i] <= p[j] || p[j] + n[j] <= p[i])); }
  memset(x, (int)P.byte, sizeof x); memset(y, 9, sizeof y); io->reveal(io->ctx, x, 8); WANT(all(x, 8, (int)P.byte)); io->reply(io->ctx, x, P.n, y, P.m); }
#define PLAY(e, last, n) static void play_##e(const mldsa_io *io, mldsa_work *w, const u8 *a, u64 an, const u8 *b, u64 bn, const u8 *c, u64 cn, const u8 *d last) \
  { entry(#e, io, w, (const u8 *[]){a, b, c, d}, (u64[]){an, bn, cn, n}); }
#define LEN , u64 dn
PLAY(keygen, , 32) PLAY(sign, , 32) PLAY(sign_mu, , 32) PLAY(quick, , 32) PLAY(quick_mu, , 32) PLAY(verify, LEN, dn)
static void *taken(size_t n, int zero) { P.asked = n; if (--P.fail == 0 || n >> 30) return 0; P.taken++; did('a'); u8 *p = malloc(n);
  memset(p, 0, malloc_usable_size(p)); return zero ? p : memset(p, 5, n); }
static void freed(void *p) { if (p) { P.freed++; did('f'); WANT(P.blocked || all(p, malloc_usable_size(p), 0)); } free(p); }
static ssize_t coins(void *p, size_t n, unsigned flags) { WANT(n == 32 && !flags); P.drawn++; did('d'); memset(p, 7, n); return (ssize_t)(32 + P.coins); }
static int attr(pthread_t t, pthread_attr_t *a) { (void)a; WANT(pthread_equal(t, pthread_self())); P.looked++; return P.attr == 1; }
static int stack(void **p, size_t *k) { *p = (void *)(1 << 20); *k = 1 << 20; return P.attr == 2; }
#define mldsa_keygen play_keygen
#define mldsa_sign play_sign
#define mldsa_sign_mu play_sign_mu
#define mldsa_quick play_quick
#define mldsa_quick_mu play_quick_mu
#define mldsa_verify play_verify
#define malloc(n) taken(n, 0)
#define calloc(k, n) taken((k) * (n), 1)
#define free freed
#define getrandom coins
#define abort() longjmp(out, 1)
#define syscall(n, how, ...) (how == SIG_BLOCK && P.blocked ? -1 : (did(how == SIG_BLOCK ? 'b' : 'u'), WANT(!syscall(n, how, __VA_ARGS__)), 0))
#define pthread_getattr_np attr
#define pthread_attr_getstack(a, p, k) stack(p, k)
#define pthread_attr_destroy(a) P.closed++
#define __builtin_frame_address(k) (P.sp + (k))
#define explicit_bzero(p, n) (did('w'), ((volatile u8 *)(p))[(n) - 1] = 0, explicit_bzero(p, n))
#define getauxval(x) (getauxval(x) & ~P.off)
#define __builtin_cpu_supports(x) (__builtin_cpu_supports(x) && !(P.off & (x[3] ? 2 : 1)))
#define __asm__
#define __volatile__(...) ({ ran(#__VA_ARGS__); asm volatile(__VA_ARGS__); })
#include "shell.c"
#undef syscall

#ifdef __aarch64__
enum { N = 32 };
static const char *setting(void) { u64 h = getauxval(AT_HWCAP); return !(h & HWCAP_DIT) ? "" : h & HWCAP_SB ? "MS" : "MI"; }
static const char *clearing(void) { return "cC"; }
#else
enum { N = 16 };
static const char *setting(void) { return "M"; }
static const char *clearing(void) { return __builtin_cpu_supports("avx512f") ? __builtin_cpu_supports("avx") ? "ZYc" : "ZXc" : __builtin_cpu_supports("avx") ? "Yc" : "Xc"; }
#endif
static u8 pk[PK + 1], sk[SK + 1], sig[SIG + 1], seed[33], m[300], ctx[300], key[SK];
static void start(u64 n, u64 k, u64 byte) { memset(&P, 0, sizeof P); P.n = n; P.m = k; P.byte = byte; P.sp = 1ul << 40; P.entry = "";
  memset(pk, 1, sizeof pk); memset(sk, 1, sizeof sk); memset(sig, 1, sizeof sig); memset(seed, 1, sizeof seed); }
static int lens(const char *e, u64 a, u64 b, u64 c, u64 d) { return !strcmp(P.entry, e) && P.len[0] == a && P.len[1] == b && P.len[2] == c && P.len[3] == d; }
static int formed(u64 n, u64 c) { return P.in[1][0] == 0 && P.in[1][1] == c && !memcmp(P.in[1] + 2, ctx, c) && !memcmp(P.in[1] + 2 + c, m, n); }
static int keys(int a, int b, int c) { return all(pk, PK, a) && all(sk, SK, b) && all(seed, 32, c) && pk[PK] == 1 && sk[SK] == 1 && seed[32] == 1; }
static int signed_(int a) { return all(sig, SIG, a) && sig[SIG] == 1; }
/* Call k. 0: the result, -1: the failure, each with its outputs; 1: neither. */
static int call(int k) { int r, ok;
  if (k == 0) { r = F(keygen)(pk, sk, seed); ok = r ? keys(0x55, 0, 7) : keys(3, 9, 7); }
  else if (k == 1) { r = F(keygen_from_seed)(pk, sk, just(m, 32)); ok = r ? keys(0x55, 0, 1) : keys(3, 9, 1); }
  else if (k < 4) { r = k == 2 ? F(sign)(sig, just(m, 9), 9, just(ctx, 3), 3, just(key, SK), 0) : F(sign_mu)(sig, just(m, 64), just(key, SK), 0); ok = signed_(r ? 0 : 3); }
  else { r = F(verify)(just(key, SIG), SIG, just(m, 9), 9, just(ctx, 3), 3, just(key, PK)); ok = 1; }
  return ok && P.taken == P.freed ? r : 1; }
/* The reply has the lengths for call k, and d and e bytes more. */
static void ready(int k, int d, int e) { start((u64)((k < 2 ? PK : k < 4 ? SIG : 1) + d), (u64)((k < 2 ? SK : 0) + e), k < 4 ? 3 : 1); }
/* In a new thread, whose stack seems to lie from 2^20 to 2^21. */
static void *bounds(void *x) { u64 lo = 1 << 20, a = (u64)x, hi = lo + MLDSA_STACK_BYTES + 4096, at[] = {lo - 65537, lo - 65536, lo, hi - 1, hi, 4 * lo, 1ul << 63};
  for (int i = 0; i < 7; i++) { ready(1, 0, 0); P.attr = a; P.sp = at[i]; WANT(call(1) == -(!a && i > 0 && i < 4) && P.looked == !i && P.closed == (!i && a != 1)); }
  return 0; }

int main(void) {
  for (int i = 0; i < SK; i++) key[i] = (u8)(i * 7 + i / 256);
  for (int i = 0; i < 256; i++) { m[i] = (u8)(i + 1); ctx[i] = (u8)~i; }
  for (u64 a = 0; a < 3; a++) { pthread_t t; pthread_create(&t, 0, bounds, (void *)a); pthread_join(t, 0); }
  for (int k = 0; k < 5; k++) for (int on = 0; on < 2; on++) {
    u64 before = on * 0x2a4000a00; syscall(SYS_rt_sigprocmask, SIG_SETMASK, &before, 0, 8); pthread_setcancelstate(on, 0); set(on); u64 was = mode();
    for (int d = -1; d < 2; d++) for (int e = -(k < 2); e < 2; e++) { ready(k, d, e); WANT(call(k) == -(d || e)); }
    for (u64 f = 1; f < 4; f++) { ready(k, 0, 0); P.fail = f; WANT(call(k) == -(f <= 1 + (k > 1))); }
    ready(k, 0, 0); P.blocked = 1; WANT(call(k) == -1 && !*P.entry);
    WANT(mask() == before && cancel() == on && mode() == was); }
  for (int k = 0; k < 5; k++) for (u64 off = 0; off < 8; off++) {
    static const char *const order[] = {"ab+d-E--w-w=uf", "ab+-E--w-w=uf", "aab+d-E--w-w=ufwf", "aab+d-E--w-w=ufwf", "aab+E--w-w=ufwf"}; char want[99] = "";
    ready(k, 0, 0); P.off = N == 16 ? off : (off & 1) << 24 | (off & 2) << 28 | (off >> 2) * ~(0x21ul << 24);
    for (const char *p = order[k]; *p; p++) strcat(want, *p == '+' ? setting() : *p == '=' ? *setting() ? "R" : "" : *p == '-' ? clearing() : (char[]){*p, 0});
    WANT(call(k) == 0 && !strcmp(P.did, want)); }
  for (volatile int k = 0; k < 5; k++) for (volatile int d = -33; d < 2; d++) { ready(k, 0, 0); P.coins = (u64)d;
    if (setjmp(out)) WANT(d && !*P.entry && k != 1 && k != 4); else WANT(call(k) == 0 && (!d || !P.drawn)); }
  ready(0, 0, 0); WANT(call(0) == 0 && lens("keygen", 0, 0, 0, 32) && all(P.in[3], 32, 7) && P.drawn == 1);
  ready(0, 0, 0); WANT(F(keygen)(pk, sk, 0) == 0 && keys(3, 9, 1) && all(P.in[3], 32, 7));
  ready(0, 0, 0); P.fail = 1; WANT(F(keygen)(pk, sk, 0) == -1 && keys(0x55, 0, 1) && !P.drawn);
  ready(1, 0, 0); WANT(call(1) == 0 && lens("keygen", 0, 0, 0, 32) && !memcmp(P.in[3], m, 32) && !P.drawn);
  for (unsigned f = 0; f < 9; f++) for (int mu = 0; mu < 2; mu++) { static const char *name[] = {"sign", "sign_mu", "quick", "quick_mu"}; ready(2, 0, 0);
    int r = mu ? F(sign_mu)(sig, m, key, f) : F(sign)(sig, m, 1, ctx, 1, key, f);
    WANT(f > 3 ? r == -1 && signed_(0) && !*P.entry && P.taken == P.freed : r == 0 && lens(name[(f & 2) + mu], 0, mu ? 64 : 4, SK, 32) && !memcmp(P.in[2], key, SK) &&
         all(P.in[3], 32, f & 1 ? 0 : 7) && (mu ? !memcmp(P.in[1], m, 64) : formed(1, 1))); }
  for (u64 c = 0; c < 258; c++) for (u64 n = 0; n < 3; n++) {
    ready(2, 0, 0); int r = F(sign)(sig, n ? m : 0, n, c ? ctx : 0, c, key, 1); WANT(c > 255 ? r == -1 && !P.asked && signed_(0) : r == 0 && P.len[1] == 2 + c + n && formed(n, c));
    ready(4, 0, 0); r = F(verify)(key, SIG, n ? m : 0, n, c ? ctx : 0, c, key + 1);
    WANT(c > 255 ? r == -1 && !P.asked : r == 0 && lens("verify", PK, 2 + c + n, SIG, 0) && formed(n, c) && !memcmp(P.in[0], key + 1, PK) && !memcmp(P.in[2], key, SIG)); }
  for (u64 n = 0x7ffffefe; n < 0x7fffff01; n++) {      /* the longest message reaches the allocator */
    ready(2, 0, 0); WANT(F(sign)(sig, m, n, ctx, 255, key, 0) == -1 && P.asked == (n < 0x7ffffeff ? n + 257 : 0));
    ready(4, 0, 0); WANT(F(verify)(key, SIG, m, n, ctx, 255, key) == -1 && P.asked == (n < 0x7ffffeff ? n + 257 : 0)); }
  for (u64 b = 0; b < 256; b++) { ready(4, 0, 0); P.byte = b; WANT(call(4) == -(b != 1)); }
  for (int d = -1; d < 2; d += 2) { ready(4, 0, 0); WANT(F(verify)(key, (u64)(SIG + d), m, 1, ctx, 1, key) == -1 && !P.asked); }
  printf("%d edges: %ld checks, %s\n", SET, checks, bad ? "FAILED" : "passed"); return bad != 0;
}
