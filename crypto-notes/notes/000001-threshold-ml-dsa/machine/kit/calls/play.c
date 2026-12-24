/* play [-e EXPECTED] TAPE...: the calls of tapes (record.h) on one build (../ct/adapt.c or adapt.rs). One line for each call holds a hash of reveals, reply and stores
   at the commit and at the return; some calls run again with a commit that fails. With -e the run ends at the first line that differs from the file.
   Arrays end at a guard page. A call fails if it writes an input, and a call of a party or of its calling program if it leaves more than zeros in the workspace or on its stack. */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/time.h>
#include <ucontext.h>
#include "ct.h"
typedef uint8_t u8; typedef uint64_t u64;
struct head { char name[16]; u64 store[2], input[4], pages, refuse, slot, fresh, dry; };
enum { FILL = 0xa5, STACK = 6 << 20, FRAMES = 400 };      /* FRAMES: bytes of return addresses and saved pointers around the wipe of the stack */
static struct slot { u64 n[2]; u8 *kept[2], *now[2]; } slots[4], *z;
static u64 hash; int tape_dry; static int marked, refuse, entry, event, secret; static ct_args args; static ucontext_t outer, inner;
static const u8 *given[2]; static u64 length[2];
static void stop(const char *why) { printf("FAIL %s\n", why); exit(1); }
void prog_fault(void) { stop("fault"); }
static u8 *guarded(u64 n) { u64 r = (n + 4095) & ~4095ull; u8 *p = mmap(0, r + 8192, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED || mprotect(p + 4096, r, PROT_READ | PROT_WRITE)) stop("memory"); return p + 4096 + r - n; }
static void drop(u8 *p, u64 n) { u64 r = (n + 4095) & ~4095ull; if (p) munmap(p + n - r - 4096, r + 8192); }
static void mix(const u8 *p, u64 n) { u64 i = 0, x; for (; i + 8 <= n; i += 8) { memcpy(&x, p + i, 8); hash = (hash ^ x) * 0x9e3779b97f4a7c15u; hash ^= hash >> 29; }
  for (; i < n; i++) hash = (hash ^ p[i]) * 0x100000001b3u; hash = (hash ^ n) * 31; } /* the step of FNV-1a */
static void stores(int end) { for (int s = 0; s < 2; s++) for (u64 a = 0; a < z->n[s]; a += 4096) { u64 n = z->n[s] - a < 4096 ? z->n[s] - a : 4096;
  if (memcmp(z->now[s] + a, z->kept[s] + a, n)) { mix((u8 *)&a, 8); mix(z->now[s] + a, n); if (end) refuse || tape_dry ? memcpy(z->now[s] + a, z->kept[s] + a, n) : memcpy(z->kept[s] + a, z->now[s] + a, n); } } }
/* The callbacks do their work on the stack of main, so that the stack of the call holds only what the call left. */
static void note(void) { hash += event;
  if (event == 1) { if (given[0] != args.pub || given[1] != args.sec || length[0] != args.pub_len || length[1] != args.sec_len) stop("commit of other arrays"); if (!marked) stores(0); }
  else if (event) mix(given[0], length[0]), mix(given[1], length[1]); }
#ifdef __SANITIZE_ADDRESS__      /* which knows one stack only */
#define swapcontext(from, to) (to == &inner ? run() : note())
#endif
static void run(void);
static void out(int e, const u8 *p, u64 n, const u8 *q, u64 m) { event = e; given[0] = p; given[1] = q; length[0] = n; length[1] = m; swapcontext(&inner, &outer); }
int ct_commit(u8 *p, u64 n, const u8 *s, u64 m) { out(1, p, n, s, m); return !refuse; }
void ct_reveal(u8 *p, u64 n) { out(2, p, n, p, 0); }
void ct_reply(const u8 *p, u64 n, const u8 *s, u64 m) { out(3, p, n, s, m); }
static void run(void) { ct_call(entry, &args); event = 0; }
static u64 left(u8 *p, u64 n) { static u8 page[4096]; u64 k = 0; if (!*page) memset(page, FILL, 4096);
  for (u64 a = 0; a < n; a += 4096) { u64 m = n - a < 4096 ? n - a : 4096; if (!memcmp(p + a, page, m)) continue;
    for (u64 i = 0; i < m; i++) k += p[a + i] && p[a + i] != FILL;
    memset(p + a, FILL, m); } return k; }
static void call(u8 *stack) { getcontext(&inner); inner.uc_stack.ss_sp = stack; inner.uc_stack.ss_size = STACK; inner.uc_link = &outer; makecontext(&inner, run, 0); hash = 1;
  setitimer(ITIMER_PROF, &(struct itimerval){{0, 0}, {60, 0}}, 0);      /* ends a call that does not return */
  do swapcontext(&outer, &inner), note(); while (event);
  stores(1); if (marked) return;
  u64 k = left(stack, STACK);
  if (left(args.work, ct_work_bytes) && secret) stop("workspace not cleared"); if (k > FRAMES && secret) stop("stack not cleared"); }
/* CHANGE=N: before each call, up to N calls with one changed input (for a party, not its secrets or coins), for a marked build to keep those that are new.
   A changed call that reads past an array or divides by 0 is outside the premises of its entry. It is dropped, or passed over if only the binary does so. */
int tape_sides(const u8 *, u64 (*)[2]) __attribute__((weak)); extern u8 **tape_kept __attribute__((weak));
static sigjmp_buf back; static void past(int s) { siglongjmp(back, s); }
static u64 draw(u64 n) { static u64 s = 88172645463325252u; s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s % n; } /* xorshift64 (Marsaglia) */
static void changed(u8 *stack, u8 **from, const u64 *size, int inputs, int times) { static u8 *end; ct_args same = args;
  if (!end) end = guarded(1 << 25) + (1 << 25);
  u64 sides[256][2]; tape_dry = 1; if (sigsetjmp(back, 1)) stores(1), times = 0; else call(stack);
  int compared = tape_sides(0, sides);
  for (tape_dry = 2; times && tape_dry < 5 && size[0] >> 24 == 0; tape_dry++) { u64 n = size[0], m = n + (tape_dry == 2) - (tape_dry == 3 && n); args = same;      /* a byte more, a byte less, no store */
    if (tape_dry == 4) args.pub_len = args.sec_len = 0; else end[-1] = 0, args.inp = memcpy(end - m, from[0], m < n ? m : n), args.inp_len = m;
    if (sigsetjmp(back, 1)) stores(1); else call(stack); }
  tape_dry = 1;
  while (times--) { u64 *s = sides[draw(compared + !compared)], k = draw(2), was = s[k], to = s[!k] + draw(3) - 1; int i = draw(2) ? 0 : draw(inputs); const u8 *in = from[i]; u64 n = size[i]; if (n >> 19) continue;
    u64 m = i || draw(4) ? n : draw(3) ? n + draw(9) - 4 : draw(2) ? n + 64 * draw(3) - 64 : draw(n + 2); if (m > n + 64) m = 0;
    if (compared && n == was && to < 1 << 19) m = to;
    u8 *x = end - m; memset(x, 0, m); memcpy(x, in, m < n ? m : n);
    u64 w = was >> 16 || to >> 16 ? 3 + draw(2) : was >> 8 || to >> 8 ? 2 : 1, at = draw(m + 1); u8 *found = compared && draw(3) ? memmem(x + at, m - at, &was, w) ?: memmem(x, m, &was, w) : 0;
    if (found) memcpy(found, &to, w); else for (u64 k = m == n || draw(2) ? 1 + draw(3) : 0; m && k--; ) { u64 at = draw(3) ? draw(m < 300 ? m : 300) : draw(2) ? draw(m) : m - 1 - draw(m < 300 ? m : 300);
      switch (draw(6)) { case 0: x[at] ^= 1 << draw(8); break; case 1: x[at] += 1; break; case 2: x[at] -= 1; break; case 3: x[at] = draw(256); break;
        case 4: x[at] = (u8[]){0, 1, 2, 3, 4, 31, 32, 33, 63, 64, 127, 128, 129, 192, 254, 255}[draw(16)]; break; default: x[at] = x[draw(m)]; } }
    args = same; *(const u8 **[]){&args.inp, &args.msg, &args.priv, &args.coins}[i] = x; *(u64 *[]){&args.inp_len, &args.msg_len, &args.priv_len, &args.coins_len}[i] = m;
    u8 state = z->n[0] ? *z->kept[0] : 0; if (inputs > 2 && z->n[0] && was == state && to < 256) args = same, *z->now[0] = *z->kept[0] = to;      /* the coordinator in another state */
    if (sigsetjmp(back, 1)) stores(1); else call(stack);
    if (z->n[0]) *z->now[0] = *z->kept[0] = state; }
  tape_dry = 0; args = same; }
int main(int c, char **v) { marked = !!tape_sides; FILE *want = c > 2 && !strcmp(v[1], "-e") ? fopen(v[2], "r") : 0; u8 *stack = guarded(STACK); u64 calls = 0, refused = 0; char line[99], other[99];
  if (!want) sigaltstack(&(stack_t){malloc(1 << 16), 0, 1 << 16}, 0), sigaction(SIGSEGV, &(struct sigaction){.sa_handler = past, .sa_flags = SA_ONSTACK}, 0), signal(SIGFPE, past);
  args.work = guarded((ct_work_bytes + 15) & ~15ull); memset(args.work, FILL, ct_work_bytes); memset(stack, FILL, STACK);
  for (int t = want ? 3 : 1; t < c; t++) { FILE *f = fopen(v[t], "r"); struct head h; if (!f) stop(v[t]);
    while (fread(&h, sizeof h, 1, f) == 1) { u8 *in[4], *copy[4];
      z = slots + h.slot; for (int s = 0; h.fresh && s < 2; s++) drop(z->now[s], z->n[s]), free(z->kept[s]), z->now[s] = guarded(z->n[s] = h.store[s]), z->kept[s] = calloc(h.store[s] + 4096, 1);
      for (int i = 0; i < 4; i++) { in[i] = guarded(h.input[i]); copy[i] = malloc(h.input[i] + 1); if (fread(copy[i], 1, h.input[i], f) != h.input[i]) stop("short tape"); memcpy(in[i], copy[i], h.input[i]); }
      for (u64 place; h.pages--; ) { if (fread(&place, 8, 1, f) != 1) stop("short tape"); u64 s = place & 1, a = place - s; if (fread(z->kept[s] + a, 4096, 1, f) != 1) stop("short tape");
        memcpy(z->now[s] + a, z->kept[s] + a, z->n[s] - a < 4096 ? z->n[s] - a : 4096); }
      if ((entry = ct_find(h.name)) < 0) stop(h.name);
      if (marked) tape_kept = z->kept;
      secret = strchr("jc", *h.name) && !marked;
      args = (ct_args){args.work, z->now[0], z->n[0], z->now[1], z->n[1], in[0], h.input[0], in[1], h.input[1], in[2], h.input[2], in[3], h.input[3]};
      refuse = 0; if (getenv("CHANGE") && h.store[0] + h.store[1] < 100 << 20) changed(stack, copy, h.input, *h.name == 'j' ? 2 : 4, 1 + atoi(getenv("CHANGE")) / (1 + (h.store[0] + h.store[1] >> 22)));
      for (refuse = h.refuse && !marked; refuse >= 0; refuse--) { calls++; tape_dry = h.dry;
        if (want && strstr(fgets(other, sizeof other, want) ?: "", " past\n")) continue;
        if (sigsetjmp(back, 1)) { if (!h.dry) stop(h.name); stores(1); left(args.work, ct_work_bytes); left(stack, STACK); printf("%lu %s past\n", calls, h.name); continue; }
        call(stack); refused += refuse; snprintf(line, sizeof line, "%lu %s %d %016lx\n", calls, h.name, refuse, hash);
        if (!want) fputs(line, stdout); else if (strcmp(line, other)) stop(line); }
      for (int i = 0; i < 4; i++) { if (memcmp(in[i], copy[i], h.input[i])) stop("input written"); drop(in[i], h.input[i]); free(copy[i]); } }
    fclose(f); }
  if (want) { if (fgets(other, sizeof other, want) || !calls) stop("calls missing"); printf("%lu calls, %lu of them with a commit that fails, equal\n", calls, refused); }
  return 0; }
