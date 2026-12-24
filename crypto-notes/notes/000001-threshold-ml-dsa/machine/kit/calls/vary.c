/* vary < LIST: calls of procedures (record.h), and changed calls that set a new mark, as lines for ../drv. Build: cc -fno-stack-protector -I MARKED vary.c
   Changes draw on the values that the call compared. A call that reads past an array or runs too long is dropped. */
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>
typedef uint8_t u8; typedef uint64_t u64;
static sigjmp_buf back; static u64 steps, most, sides[256][2]; static int compared, ended; static volatile int inside;
#define SET(k) (tape_mark[k] = 1, ++steps > most ? siglongjmp(back, 1) : (void)0)
#include "prog_procs.c"
typedef struct { u64 v[40], n[40]; u8 *a[40]; } call;      /* n: bytes */
static u8 seen[sizeof tape_mark], *end[40]; static struct { call *c; int n; } pool[1024];
static u64 draw(u64 n) { static u64 s = 88172645463325252u; s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s % n; } /* xorshift64 (Marsaglia) */
static void past(int s) { if (!inside) _exit(0); siglongjmp(back, s); }      /* outside a call: a changed call wrote over the stack of this process, which ends */
static const prog_proc *now; static const u64 *v; static void *a[40]; static u64 n[40]; static u8 *stack;
static void run(void) { now->call(0, 0, v, a, n); }
static int fresh(const prog_proc *p, const call *c) { static ucontext_t outer, inner; int k = 0;
  for (int j = 0; j < p->narrs; j++) memcpy(a[j] = end[j] - c->n[j], c->a[j], c->n[j]), n[j] = c->n[j] / p->arr[j].bytes;
  memset(tape_mark, 0, sizeof tape_mark); most = steps + 30000000; ended = 0; if (sigsetjmp(back, 1)) return inside = 0;
  now = p; v = c->v; getcontext(&inner); inner.uc_stack.ss_sp = stack; inner.uc_stack.ss_size = 1 << 23; inner.uc_link = &outer; makecontext(&inner, run, 0); inside = 1; swapcontext(&outer, &inner); inside = 0; ended = 1;
  for (unsigned i = 0; i < sizeof seen; i++) if (tape_mark[i] && seen[i] < 3) seen[i]++, k = 1;      /* three times, since Rust may refuse a call */
  return k; }
static void keep(const prog_proc *p, const call *c) { __auto_type t = pool + (p - prog_procs); t->c = realloc(t->c, ++t->n * sizeof *c); call *d = t->c + t->n - 1; *d = *c;
  printf("proc %s", p->name); for (int i = 0; i < p->nargs; i++) printf(" %lx", c->v[i]);
  for (int j = 0; j < p->narrs; j++) { memcpy(d->a[j] = malloc(c->n[j] + 8), c->a[j], c->n[j]); fputs(c->n[j] ? " " : " -", stdout); for (u64 k = 0; k < c->n[j]; k++) printf("%02x", c->a[j][k]); }
  putchar('\n'); }
static u64 other(u64 x, u64 *from) { u64 *s = sides[draw(compared + !compared)], k = draw(2); *from = s[k];
  switch (draw(8)) { case 0: return x + 1; case 1: return x - 1; case 2: return x ^ 1ull << draw(draw(2) ? 8 : 40); case 3: return draw(2) ? draw(4) : draw(260);
    case 4: return x + s[!k] - s[k] + draw(3) - 1; default: return s[!k] + draw(3) - 1; } }
static void change(const prog_proc *p, call *c) { static u8 room[40][1 << 18]; u64 from; int j = draw(p->nargs + p->narrs);
  if (j < p->nargs) { c->v[j] = other(c->v[j], &from); return; }
  j -= p->nargs; u64 w = p->arr[j].bytes, n = c->n[j], x = 0; if (c->a[j] != room[j]) memcpy(room[j], c->a[j], n), c->a[j] = room[j];
  if (p->arr[j].size < 0 && !draw(6)) { u64 m = w * other(n / w, &from); if (m < 1 << 18) { if (m > n) memset(room[j] + n, 0, m - n); c->n[j] = m; } return; }
  if (!n) return;
  if (!draw(12)) { u64 a = w * draw(n / w), b = w * draw(n / w), m = draw(n - (a > b ? a : b) + 1); draw(3) ? memmove(room[j] + a, room[j] + b, m) : memset(room[j] + a, draw(2) * 255, m); return; }
  if (w == 1) w = (u64[]){1, 1, 1, 2, 3, 4, 8}[draw(7)]; if (w > n) w = 1;
  u64 step = p->arr[j].bytes, at = step * draw((n - w) / step + 1), y = other(0, &from);
  if (draw(2)) for (u64 i = 0, k = at; i < n; i += step, k = k + step + w > n ? 0 : k + step) if (!memcmp(room[j] + k, &from, w)) { at = k; break; }      /* where a compared value stands */
  if (!draw(5) && n > 16) { u64 *s = sides[draw(compared + !compared)], k = draw(2); w = 8; at = n - 8 - step * draw(9 / step + 1); memcpy(&y, room[j] + at, 8);      /* packed near the end */
    y += s[k] - s[!k] + draw(3) - 1 << 2 * draw(14); memcpy(room[j] + at, &y, 8); return; }
  memcpy(&x, room[j] + at, w); if (x != from) y = other(x, &from); memcpy(room[j] + at, &y, w); }
int main(void) { char *line = 0; size_t cap = 0; static u8 room[40][1 << 18];
  sigaltstack(&(stack_t){malloc(1 << 16), 0, 1 << 16}, 0); for (int s = 0; s < 4; s++) sigaction((int[]){SIGSEGV, SIGFPE, SIGBUS, SIGILL}[s], &(struct sigaction){.sa_handler = past, .sa_flags = SA_ONSTACK}, 0);
  for (int j = 0; j < 40; j++) mprotect((end[j] = (u8 *)mmap(0, 1 << 30, 0, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0) + (1 << 29)) - (1 << 18), 1 << 18, PROT_READ | PROT_WRITE);
  mprotect(stack = end[39] + (1 << 28), 1 << 23, PROT_READ | PROT_WRITE);      /* the call may overrun its own stack */
  while (getline(&line, &cap, stdin) > 0) { strtok(line, " "); char *name = strtok(0, " \n"); const prog_proc *p = prog_procs; call c; while (p->name && strcmp(p->name, name)) p++;
    if (!p->name) continue;
    for (int i = 0; i < p->nargs; i++) c.v[i] = strtoull(strtok(0, " \n"), 0, 16);
    for (int j = 0; j < p->narrs; j++) { char *s = strtok(0, " \n"); c.n[j] = strlen(s) / 2; c.a[j] = room[j]; for (u64 k = 0; k < c.n[j]; k++) room[j][k] = (s[2 * k] % 16 + 9 * (s[2 * k] > '9')) << 4 | (s[2 * k + 1] % 16 + 9 * (s[2 * k + 1] > '9')); }
    if (fresh(p, &c) || (ended && pool[p - prog_procs].n < 8)) keep(p, &c); }
  for (const prog_proc *p = prog_procs; p->name; p++) { __auto_type t = pool + (p - prog_procs); steps = 0; fflush(stdout);
    if (fork()) { wait(0); continue; }
    for (int i = 0; t->n && i < 30000 && steps < 200000000; ) { call c = t->c[draw(t->n)]; u64 small = 0; for (int j = 0; j < p->narrs; j++) small += c.n[j];
      steps += small / 2; small = small < 8192;
      fresh(p, &c); compared = tape_sides(seen, sides);
      for (int r = 0; r < 6; r++, i++) { call d = c; for (int k = 1 + !draw(3) + !draw(9); k--; ) change(p, &d);
        if (i < p->narrs && p->arr[i].out) { static u8 junk[1 << 18]; d = c; for (u64 k = 0; k < d.n[i]; k++) junk[k] = k % p->arr[i].bytes < 2 ? draw(256) : 0; d.a[i] = junk; }      /* an array that should only be written */
        if (fresh(p, &d) || (ended && i < (small ? 40 : p->narrs))) keep(p, &d), fflush(stdout); } }
    return 0; }
  return 0; }
