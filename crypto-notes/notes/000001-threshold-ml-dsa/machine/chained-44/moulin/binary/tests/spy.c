/* Wrappers at entries, callbacks and returns: Ready at the call, registers at callbacks, swept and the store at the return. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <fcntl.h>
#include <unistd.h>
#include <signal.h>
typedef uint64_t u64; typedef uint8_t u8;
/* Registers by their numbers, then the flags. ARG: arguments; VIA: the address of a callback; FP: the frame; ZERO: free registers and those that the code uses
   besides; BACK: what the caller gets back; OVER: bytes that a call pushes; NS: arguments on the stack. */
#if defined(__x86_64__)
enum { NR = 16, SP = 4, FP = 15, VIA = 0, OVER = 8, NS = 8, NFREE = 9 };
static const int ARG[] = {7, 6, 2, 1, 8, 9}, ZERO[] = {0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14}, BACK[] = {3, 5, 12, 13, 14, 15}, LEFT[] = {5};
#else
enum { NR = 32, SP = 31, FP = 28, VIA = 9, OVER = 0, NS = 6, NFREE = 18 };
static const int ARG[] = {0, 1, 2, 3, 4, 5, 6, 7}, ZERO[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27},
  BACK[] = {18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29}, LEFT[] = {18, 29};
#endif
#define LEN(a) (int)(sizeof a / sizeof *a)
u64 spy_in[NR + 1], spy_out[NR + 1], spy_c[NR + 1], spy_c2[NR + 1], spy_target, spy_ret, spy_cbt, spy_cbret; int spy_k;
u8 spy_alt[262144] __attribute__((aligned(64))), spy_xs[8192] __attribute__((aligned(64)));
extern u8 moulin_image[]; extern void spy_back(void), spy_cbback(void), spy_cb1(void), spy_cb2(void), spy_cb3(void);
static const struct { const char *n; u64 at, work; } E[] = {
#include "spec.inc"
};
enum { DEEP = 200000, PAINT = 0xE7 };
static u64 realio[4], fake[5], arr[6], len[6], top, work, wlen, low, ncommit, callno; static const char *nm; static int fd = -1;
static u64 *S; static size_t ns, cap; static u8 image[IMG];
static void say(const char *f, u64 a, u64 b, u64 c) { char s[400]; int n = snprintf(s, 200, "%s ", nm); n += snprintf(s + n, 199, f, a, b, c); s[n++] = '\n'; if (write(fd, s, n)) {} }
static int rich(u64 x) { int seen[256] = {0}, d = 0; for (int i = 0; i < 8; i++) { int b = x >> 8*i & 255; if (!seen[b]++) d++; } return d >= 7; }
/* of a long array, the first 64 kB and then one word in 512 bytes */
static void secret(const u8 *p, u64 n) { for (u64 i = 0; i + 8 <= n; i += i < 65536 ? 1 : 512) { u64 x; memcpy(&x, p + i, 8); if (rich(x)) { if (ns == cap) S = realloc(S, 8 * (cap = 2 * cap + 65536)); S[ns++] = x; } } }
static int cmp(const void *a, const void *b) { u64 x = *(u64 *)a, y = *(u64 *)b; return x < y ? -1 : x > y; }
static u64 hits(const u8 *p, u64 n) { u64 c = 0; for (u64 i = 0; i + 8 <= n; i += 8) { u64 x; memcpy(&x, p + i, 8); if (rich(x) && bsearch(&x, S, ns, 8, cmp)) c++; } return c; }
static u64 nonzero(const u8 *p, u64 n, u8 v) { u64 c = 0; for (u64 i = 0; i < n; i++) c += p[i] != v; return c; }
static u64 hash(const u8 *p, u64 n, u64 h) { u64 i = 0, x; for (; i + 8 <= n; i += 8) { memcpy(&x, p + i, 8); h = (h ^ x) * 0x100000001b3ull; h ^= h >> 29; } /* the step of FNV-1a */
  for (; i < n; i++) h = (h ^ p[i]) * 0x100000001b3ull; return h; } /* the step of FNV-1a */
static u64 kept;
static u64 store(void) { return hash((u8 *)arr[1], len[1], hash((u8 *)arr[0], len[0], 7)); }
static int apart(u64 a, u64 n, u64 b, u64 m) { return !n || !m || a + n <= b || b + m <= a; }
#if defined(__x86_64__)
/* xsave (standard form): xmm at 160, ymm upper at 576, k at 1088, zmm upper at 1152, zmm16-31 at 1664 */
static u64 bv(void) { u64 x; memcpy(&x, spy_xs + 512, 8); return x; }
static void wide(const char *at) {
  u64 b = bv(), y = b & 4 ? hits(spy_xs + 576, 256) : 0, z = b & 64 ? hits(spy_xs + 1152, 512) : 0, h = b & 128 ? hits(spy_xs + 1664, 1024) : 0;
  if (y || z || h) say(at, y, z, h);
}
static int vectors(void) { return bv() & 2 && nonzero(spy_xs + 160, 256, 0); }
static u64 control(void) { uint32_t x; memcpy(&x, spy_xs + 24, 4); return x; }
static u64 *link_of(u64 *r) { return (u64 *)r[SP]; }
static void note_left(u64 *r) { (void)r; }
static int left_changed(void) { return 0; }
#define FLAGS(x) (((x) & 0xcd5) != 0x44)
#else
/* v0 to v31 in 16 bytes each, then FPCR. The binary writes neither x18 nor v8 to v15; a callback may change x18 and the upper halves of v8 to v15. */
static u8 left[128];
static void wide(const char *at) { u64 y = hits(spy_xs + 128, 128); if (y) say(at, y, 0, 0); }
static int vectors(void) { return nonzero(spy_xs, 128, 0) || nonzero(spy_xs + 256, 256, 0); }
static u64 control(void) { u64 x; memcpy(&x, spy_xs + 512, 8); return x; }
static u64 *link_of(u64 *r) { return r + 30; }
static void note_left(u64 *r) { spy_in[18] = r[18]; memcpy(left, spy_xs + 128, 128); }
static int left_changed(void) { return memcmp(left, spy_xs + 128, 128) != 0; }
#define FLAGS(x) ((x) >> 28 != 6)
#endif
void at_entry(void) {
  if (fd < 0) { fd = open(getenv("SPY_LOG"), O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0644);
    FILE *f = fopen(getenv("SPY_IMG"), "rb"); if (!f || fread(image, 1, IMG, f) != IMG) abort(); fclose(f); }
  u64 code = (u64)moulin_image; int e = -1; for (unsigned i = 0; i < sizeof E / sizeof *E; i++) if (code + E[i].at == spy_target) e = i;
  nm = e < 0 ? "?" : E[e].n; if (e < 0) { say("BAD entry offset %lx", spy_target - code, 0, 0); abort(); }
  top = spy_in[SP]; u64 a[14]; for (int i = 0; i < 14; i++) a[i] = i < LEN(ARG) ? spy_in[ARG[i]] : ((u64 *)(top + OVER))[i - LEN(ARG)];
  u64 io = a[0]; work = a[1]; wlen = E[e].work; for (int i = 0; i < 6; i++) { arr[i] = a[2 + 2 * i]; len[i] = a[3 + 2 * i]; } kept = store();
  memcpy(realio, (void *)io, 32); spy_ret = *link_of(spy_in); note_left(spy_in);
  int bad = 0; if (memcmp(image, moulin_image, IMG)) bad |= 1; if (code % 16) bad |= 2; if ((top + OVER) % 16) bad |= 4;
  u64 w[4][2] = {{top - STK, STK + OVER}, {work, wlen}, {arr[0], len[0]}, {arr[1], len[1]}};
  u64 r[7][2] = {{code, IMG}, {io, 32}, {top + OVER, 8 * NS}, {arr[2], len[2]}, {arr[3], len[3]}, {arr[4], len[4]}, {arr[5], len[5]}};
  for (int i = 0; i < 4; i++) { for (int j = 0; j < i; j++) if (!apart(w[i][0], w[i][1], w[j][0], w[j][1])) bad |= 8;
    for (int j = 0; j < 7; j++) if (!apart(w[i][0], w[i][1], r[j][0], r[j][1])) bad |= 16; }
  u64 o[4] = {spy_ret, realio[1], realio[2], realio[3]};
  for (int i = 0; i < 4; i++) { for (int j = 0; j < i; j++) if (o[i] == o[j]) bad |= 32; if (!apart(o[i], 1, code, IMG)) bad |= 64; }
  for (int i = 0; i < 6; i++) if (len[i] > 1ull << 31) bad |= 128;
  sigset_t m; sigprocmask(0, 0, &m); u64 mask; memcpy(&mask, &m, 8);
  ns = 0; secret((u8 *)arr[1], len[1]);
  if (strcmp(nm, "c_ending") || len[4] > 64 || *(u8 *)arr[2]) secret((u8 *)arr[4], len[4]), secret((u8 *)arr[5], len[5]);      /* the period and the file that binds a number are public */
  qsort(S, ns, 8, cmp);
  u64 reg[LEN(BACK)]; for (int i = 0; i < LEN(BACK); i++) reg[i] = spy_in[BACK[i]];
  say("ENTRY bad=%lu control=%lx sigmask=%lx", bad, control(), mask);
  say("LENS %lu %lu %lu", len[0], len[1], len[2]); say("LENS2 %lu %lu %lu", len[3], len[4], len[5]);
  say("ALIGN work%%16=%lu pub%%16=%lu sec%%16=%lu", work % 16, arr[0] % 16, arr[1] % 16);
  if (hits((u8 *)reg, sizeof reg)) say("BAD kept register holds a secret", 0, 0, 0);
  wide("WIDE-entry %lu %lu %lu");
  memset((u8 *)(top - DEEP), PAINT, DEEP); memset((u8 *)work, 0x5A, wlen);
  fake[0] = realio[0]; fake[1] = (u64)spy_cb1; fake[2] = (u64)spy_cb2; fake[3] = (u64)spy_cb3; fake[4] = 0;
  spy_in[ARG[0]] = (u64)fake; *link_of(spy_in) = (u64)spy_back; low = top; ncommit = 0; callno++;
}
static u64 h0, nrev;
static u64 all(u64 sp) { u64 h = hash((u8 *)work, wlen, 1); for (int i = 0; i < 6; i++) h = hash((u8 *)arr[i], len[i], h); return hash((u8 *)sp, top + OVER + 8 * NS - sp, h); }
void at_cb(void) {
  u64 sp = spy_c[SP], x[5]; int k = spy_k, bad = 0; spy_cbt = realio[k]; for (int i = 0; i < 5; i++) x[i] = spy_c[ARG[i]];
  if ((sp + OVER) % 16) bad |= 1;
  for (int i = 0; i < LEN(ZERO); i++) { int r = ZERO[i], arg = r == VIA || (OVER && r == 10); for (int j = 0; j < (k == 2 ? 4 : 5); j++) arg |= r == ARG[j]; if (!arg && spy_c[r]) bad |= 2; }
  for (int i = 0; i < LEN(LEFT); i++) if (spy_c[LEFT[i]] != spy_in[LEFT[i]]) bad |= 2;
  if (spy_c[FP] - work >= wlen || left_changed()) bad |= 2;
  if (vectors()) bad |= 4;
  if (k == 1) { secret((u8 *)x[3], x[4]); qsort(S, ns, 8, cmp); if (x[1] != arr[0] || x[2] != len[0] || x[3] != arr[1] || x[4] != len[1]) bad |= 8; kept = store(); }
  if (k == 3) { secret((u8 *)x[3], x[4]); qsort(S, ns, 8, cmp); }
  if (k != 2 || bad) say("CB k=%lu bad=%lu depth=%lu", k, bad, top - sp);
  spy_cbret = *link_of(spy_c); memset((u8 *)(top - DEEP), PAINT, sp - (top - DEEP)); if (k != 2 || nrev < 2) h0 = all(sp + OVER); *link_of(spy_c) = (u64)spy_cbback;
}
void at_cbret(void) {
  u64 sp = spy_c[SP], a = top - DEEP; note_left(spy_c2); while (a < sp && *(u8 *)a == PAINT) a++;
  if (a < low) low = a;
  if (spy_k != 2) say("CBRET k=%lu used_to_depth=%lu beyond=%ld", spy_k, top - a, (top - a) - STK);
  if ((spy_k != 2 || nrev < 2) && all(sp + OVER) != h0) say("BAD callback wrote a range k=%lu", spy_k, 0, 0);
  u64 h = hits((u8 *)((a + 7) & ~7ull), sp - ((a + 7) & ~7ull)); if (h) say("CBSTACK secret words left by callback: %lu", h, 0, 0);
  if (spy_k == 1 && (int)spy_c2[0] != 1) say("BAD commit returns %lx", spy_c2[0], 0, 0);
  if (spy_k == 1) ncommit++; if (spy_k == 2) nrev++;
}
void at_return(void) {
  say("REVEALS %lu lowest=%lu", nrev, top - low, 0); nrev = 0; int bad = 0;
  for (int i = 0; i < NFREE; i++) if (spy_out[ZERO[i]]) bad |= 1;
  for (int i = 0; i < LEN(BACK); i++) if (spy_out[BACK[i]] != spy_in[BACK[i]]) bad |= 2;
  if (left_changed()) bad |= 2;
  if (spy_out[SP] != top + OVER) bad |= 4;
  if (vectors()) bad |= 8;
  if (FLAGS(spy_out[NR])) bad |= 256;   /* those of a comparison of 0 with 0 */
  if (nonzero((u8 *)(top - STK), STK, 0)) bad |= 16;
  if (nonzero((u8 *)work, wlen, 0)) bad |= 32;
  if (store() != kept) bad |= 64;   /* memory holds the last commit, or the store at the call */
  if (ncommit > 1) bad |= 128;
  u64 below = nonzero((u8 *)(top - DEEP), DEEP - STK, PAINT);
  say("RET bad=%lu flags=%lx below=%lu", bad, spy_out[NR], below);
  say("LEFT secretwords_below=%lu coins_left=%lu priv_left=%lu", hits((u8 *)(top - DEEP), DEEP - STK), nonzero((u8 *)arr[5], len[5], 0), nonzero((u8 *)arr[4], len[4], 0));
  wide("WIDE-return %lu %lu %lu");
}
