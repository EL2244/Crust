/* runner SCENARIO MODE [N]: runs each call of the scenario once and records its reveals, then runs it on other secrets with the reveals replayed.
   trace: compares the hash of the trace of rewritten code; places: the first difference and all differing sites of the first call that differs;
   taint: marks the secrets (build with shadows); residue: compares stack, registers, workspace and public store after the call, on N sets of secrets.
   VARY lists the other secrets: 0 zeros, 1 ones, 2 random, 3 those of another run. calls.h reads the scenarios. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>
#include "ct.h"
#include "shared.h"
#ifdef CT_SHADOW                                            /* shadow.c */
void *ct_room(size_t n); int ct_low_stack(void (*f)(void)); void ct_arguments(const char *what, unsigned which);
void ct_mark(const volatile void *p, size_t n), ct_unmark(const volatile void *p, size_t n); intptr_t ct_marked(const volatile void *p, size_t n);
#else
#define ct_arguments(what, which)
#endif
typedef uint8_t u8; typedef uint64_t u64;
typedef struct { u8 *p; u64 n; } bytes;
static int entry = -1, alts; static bytes pub0, sec0, inp0, msg0, priv0, coins0, alt[1][3];
static ct_args A; static u8 *inp, *msg, *priv, *coins, *tape; static u64 tape_n, tape_at, outh;
static int record, taint, bad_taint;
static void die(const char *s) { fprintf(stderr, "runner: %s\n", s); exit(2); }
static u64 rs[2] = {0x243f6a8885a308d3ull, 0x13198a2e03707344ull};
static u64 rnd(void) { u64 a = rs[0], b = rs[1]; rs[0] = b; a ^= a << 23; rs[1] = a ^ b ^ a >> 17 ^ b >> 26; return rs[1] + b; } /* xorshift128+ (Vigna) */
static void fill(u8 *p, u64 n, int how) {
  if (how != 2) { memset(p, how ? 255 : 0, n); return; }
  for (; n >= 8; p += 8, n -= 8) { u64 x = rnd(); memcpy(p, &x, 8); }
  while (n--) *p++ = rnd();
}
static void mix(u64 x) { outh = (outh ^ x) * 0x100000001b3ull; outh ^= outh >> 29; } /* the step of FNV-1a */
static void seen(const char *what, const u8 *p, u64 n) {   /* bytes that the adversary sees */
#ifdef CT_SHADOW
  long k = taint ? ct_marked(p, n) : -1;
  if (k >= 0) { printf("taint: secret byte in %s at %ld\n", what, k); bad_taint++; return; }
#endif
  (void)what; mix(n); for (; n >= 8; p += 8, n -= 8) { u64 x; memcpy(&x, p, 8); mix(x); } for (u64 i = 0; i < n; i++) mix(p[i]);
}
static void replay(u8 *p, u64 n) {
#ifdef CT_SHADOW
  ct_unmark(p, n);
#endif
  if (record) { if (tape_n + n > (250 << 20)) die("tape"); memcpy(tape + tape_n, &n, 8); memcpy(tape + tape_n + 8, p, n); tape_n += 8 + n; return; }
  u64 m = 0; if (tape_at < tape_n) memcpy(&m, tape + tape_at, 8);
  if (tape_at < tape_n && m == n) { memcpy(p, tape + tape_at + 8, n); tape_at += 8 + n; } else mix(0xbad);
}
int ct_commit(u8 *p, u64 n, const u8 *s, u64 m) {          /* a commit opens nothing: the public store holds no secret */
  ct_arguments("commit", 31);
  ct_event(0xf0001, (u64)p); ct_event(0xf0001, n); ct_event(0xf0001, (u64)s); ct_event(0xf0001, m); mix(1); seen("pub at a commit", p, n); return 1;
}
void ct_reply(const u8 *p, u64 n, const u8 *s, u64 m) {
  ct_arguments("reply", 31);
  ct_event(0xf0002, (u64)p); ct_event(0xf0002, n); ct_event(0xf0002, (u64)s); ct_event(0xf0002, m); mix(2); mix(m); seen("reply", p, n);
}
void ct_reveal(u8 *p, u64 n) {
  ct_arguments("reveal", 7);
  ct_event(0xf0003, (u64)p); ct_event(0xf0003, n); mix(3); mix(n);
  replay(p, n);
}
static void finish(int fault) { if (ct_out) { ct_out->g = ct_g; ct_out->out = outh; ct_out->fault = fault; ct_out->done = 1; } }
void prog_fault(void) { finish(1); fflush(stdout); _exit(3); }
/* variant: -1 the scenario, 0 zeros, 1 ones, 2 random, 3 + k the secrets of another valid run */
static void load(int v) {
  memcpy(A.pub, pub0.p, pub0.n); memcpy(A.sec, sec0.p, sec0.n); memcpy(inp, inp0.p, inp0.n); memcpy(msg, msg0.p, msg0.n);
  memcpy(priv, priv0.p, priv0.n); memcpy(coins, coins0.p, coins0.n);
  if (v >= 0 && v <= 2) { fill(A.sec, sec0.n, v); fill(priv, priv0.n, v); fill(coins, coins0.n, v); }
  else if (v > 2) {
    memcpy(A.sec, alt[v-3][0].p, sec0.n); memcpy(coins, alt[v-3][2].p, coins0.n);
    if (alt[v-3][1].n == priv0.n) memcpy(priv, alt[v-3][1].p, priv0.n); else fill(priv, priv0.n, 2);
  }
  fill(A.work, ct_work_bytes, v < 0 ? 0 : v > 2 ? 2 : v);   /* what an earlier call left in the workspace is secret too */
  tape_at = 0; outh = 0; ct_g = 0;
}
static void run1(void) { ct_call(entry, &A); }
static void run(void) {                                     /* all runs of a call on one stack */
  static ucontext_t back, there; static u8 stack[8 << 20] __attribute__((aligned(64)));
  if (taint) { run1(); return; }
  getcontext(&there); there.uc_stack.ss_sp = stack; there.uc_stack.ss_size = sizeof stack; there.uc_link = &back; makecontext(&there, run1, 0); swapcontext(&back, &there);
}

/* rewritten code calls these in place of the C library */
void *ct_memcpy(void *d, const void *s, size_t n) { ct_event(0xf0004, (u64)d); ct_event(0xf0004, (u64)s); ct_event(0xf0004, n); return memmove(d, s, n); }
void *ct_memset(void *d, int c, size_t n) { ct_event(0xf0005, (u64)d); ct_event(0xf0005, n); return memset(d, c, n); }
int ct_memcmp(const void *a, const void *b, size_t n) {
  size_t i = 0; while (i < n && ((u8 *)a)[i] == ((u8 *)b)[i]) i++;
  ct_event(0xf0006, (u64)a); ct_event(0xf0006, (u64)b); ct_event(0xf0006, n); ct_event(0xf0006, i); return i < n ? ((u8 *)a)[i] - ((u8 *)b)[i] : 0;
}
void *ct_memmove(void *d, const void *s, size_t n) { return ct_memcpy(d, s, n); }
static struct ct_shared *shared(void) { return mmap(0, sizeof(struct ct_shared), 3, MAP_SHARED | MAP_ANONYMOUS, -1, 0); }
static pid_t start(struct ct_shared *o, int v, u64 seed, u64 want) {
  memset(o, 0, sizeof *o); o->want = want; fflush(stdout);
  pid_t p = fork();
  if (!p) { rs[0] ^= seed * 0x9e3779b97f4a7c15ull; for (int i = 0; i < 9; i++) rnd(); load(v); ct_out = o; run(); finish(0); _exit(0); }
  return p;
}
static void child(struct ct_shared *o, int v, u64 seed, u64 want) { int st; waitpid(start(o, v, seed, want), &st, 0); }
/* ---- what a call leaves behind: stack, registers, workspace and store ---- */
#define STACK (4 << 20)
#ifdef __aarch64__
#define REGS 18
static const char *R[REGS] = {"x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17"};
#define PAIRS(op) op(0, 1) op(2, 3) op(4, 5) op(6, 7) op(8, 9) op(10, 11) op(12, 13) op(14, 15) op(16, 17)
#define X(a, b) " stp x" #a ", x" #b ", [x19], #16\n"
#define V(a, b) " stp q" #a ", q" #b ", [x19], #32\n"
__asm__(".text\nct_left_call:\n stp x19, x30, [sp, #-16]!\n bl ct_call\n adrp x19, ct_left_reg\n add x19, x19, :lo12:ct_left_reg\n" PAIRS(X)
        " adrp x19, ct_left_area\n ldr x19, [x19, :lo12:ct_left_area]\n" PAIRS(V) V(18, 19) V(20, 21) V(22, 23) V(24, 25) V(26, 27) V(28, 29) V(30, 31) " ldp x19, x30, [sp], #16\n ret\n");
static int vector_differs(const u8 *ve, int j) { int d = 0; for (int b = 0; b < 16; b++) d |= ve[16 * j + b]; return d; }
static void clear(ucontext_t *there, u8 *area) { (void)area; for (int i = 20; i < 29; i++) there->uc_mcontext.regs[i] = 0; }      /* makecontext uses x19 and x29 */
#else
#define REGS 9
static const char *R[REGS] = {"rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"};
__asm__(".text\nct_left_call:\n push %rbx\n call ct_call\n lea ct_left_reg(%rip), %rbx\n mov %rax, (%rbx)\n mov %rcx, 8(%rbx)\n mov %rdx, 16(%rbx)\n"
        " mov %rsi, 24(%rbx)\n mov %rdi, 32(%rbx)\n mov %r8, 40(%rbx)\n mov %r9, 48(%rbx)\n mov %r10, 56(%rbx)\n mov %r11, 64(%rbx)\n"
        " mov ct_left_area(%rip), %rbx\n mov $0xe6, %eax\n xor %edx, %edx\n xsave (%rbx)\n pop %rbx\n ret\n");
static int vector_differs(const u8 *ve, int j) {
  int d = 0; for (int b = 0; b < 64; b++) d |= j >= 16 ? ve[1664 + 64 * (j - 16) + b] : b < 16 ? ve[160 + 16 * j + b] : b < 32 ? ve[576 + 16 * j + b - 16] : ve[1152 + 32 * j + b - 32];
  return d;
}
static void clear(ucontext_t *there, u8 *area) {            /* vector registers start as zeros */
  greg_t *g = there->uc_mcontext.gregs; g[REG_RBP] = g[REG_R12] = g[REG_R13] = g[REG_R14] = g[REG_R15] = 0;
  __asm__ volatile("xor %%edx, %%edx; mov $0xe6, %%eax; xrstor (%0)" : : "r"(area) : "rax", "rdx", "memory");
}
#endif
static struct left { u8 stack[STACK], vec[4096]; u64 reg[REGS], work; } *left;
static u8 area[4096] __attribute__((aligned(64))); u64 ct_left_reg[REGS]; u8 *ct_left_area = area;
void ct_left_call(int e, const ct_args *a);
static void left_run(void) { ct_left_call(entry, &A); }
static void leave(struct left *o, int v, u64 seed) {
  int st; pid_t p = fork();
  if (p) { waitpid(p, &st, 0); return; }
  static ucontext_t back, there; static u8 stack[STACK] __attribute__((aligned(64)));
  rs[0] ^= seed; load(v); memset(stack, 0xa5, STACK); memset(A.work, 0x5a, ct_work_bytes); getcontext(&there);
  there.uc_stack.ss_sp = stack; there.uc_stack.ss_size = STACK; there.uc_link = &back; makecontext(&there, left_run, 0);
  clear(&there, area);
  swapcontext(&back, &there);
  memcpy(o->stack, stack, STACK); memcpy(o->vec, area, 4096); memcpy(o->reg, ct_left_reg, sizeof ct_left_reg);
  outh = 0; seen("", A.work, ct_work_bytes); seen("", A.pub, A.pub_len); o->work = outh; _exit(0);
}
static int residue(int n) {
  if (!left) left = mmap(0, 2 * sizeof *left, 3, MAP_SHARED | MAP_ANONYMOUS, -1, 0); leave(left, -1, 0);
  static u8 st[STACK], ve[4096]; memset(st, 0, STACK); memset(ve, 0, 4096); int reg = 0, work = 0, k = 0; u64 low = 0;
  for (int i = 0; i < n; i++) {
    leave(left + 1, i < alts ? 3 + i : 2, i);
    for (u64 j = 0; j < STACK; j++) st[j] |= left->stack[j] != left[1].stack[j];
    for (int j = 0; j < 4096; j++) ve[j] |= left->vec[j] != left[1].vec[j];
    for (int j = 0; j < REGS; j++) reg |= (left->reg[j] != left[1].reg[j]) << j;
    work |= left->work != left[1].work;
  }
  while (low < STACK && left->stack[low] == 0xa5) low++;
  for (u64 j = STACK; j--;) if (st[j] && k++ < 4) printf("stack at depth %lu, ", STACK - j);
  if (k) printf("%d bytes; ", k);
  for (int j = 0; j < REGS; j++) if (reg >> j & 1) { printf("%s ", R[j]); k++; }
  for (int j = 0; j < 32; j++) if (vector_differs(ve, j)) { printf("v%d ", j); k++; }
  if (work) { printf("workspace or public store "); k++; }
  printf("%s, stack used %lu\n", k ? "left behind" : "clean", STACK - low); return k != 0;
}
static const char *mode, *vary; static int n; static u64 seed = 1; static struct ct_shared *sa, *sb;
static int places(void) {
  struct ct_shared *a = sa, *b = sb; int bad = 0, runs = 0, st;
  pid_t first = start(a, -1, 0, ~0ull);
  for (int i = 0; vary[i]; i++) {
    int v = vary[i] - '0'; if (v == 3 && !alts) continue;
    child(b, v, seed + i, ~0ull); runs++;
    if (first) { waitpid(first, &st, 0); first = 0; if (!a->done || a->fault) die("the replay of the scenario did not end"); }
    int dt = a->g != b->g || a->events != b->events, dout = a->out != b->out;
    if (b->done && !b->fault && !dt && !dout) continue;
    bad++; printf("differs variant %d:%s%s%s%s\n", v, dt ? " trace" : "", dout ? " output" : "", b->fault ? " fault" : "", b->done ? "" : " crash");
    if (dt && bad == 1) {
      u64 c = 0, m = (a->events < b->events ? a->events : b->events) >> CT_CHUNK;
      while (c < m && c < CT_CHUNKS && a->chunk[c] == b->chunk[c]) c++;
      int shown = 0;
      for (u64 k = 0; k < CT_SITES; k++) if (a->site[k] != b->site[k] && shown++ < 12) printf("site %lu\n", a->name[k] | b->name[k]);
      printf("sites %d\n", shown);
      first = start(a, -1, 0, c); child(b, v, seed + i, c); waitpid(first, &st, 0); first = 0;
      for (u64 k = 0; k < 1 << CT_CHUNK; k++) if (a->log[k][0] != b->log[k][0] || a->log[k][1] != b->log[k][1]) {
        printf("first %lu event %lu values %lx %lx other %lu before %lu\n", a->log[k][0], (c << CT_CHUNK) + k, a->log[k][1], b->log[k][1], b->log[k][0], k ? a->log[k-1][0] : 0); break;
      }
      break;
    }
  }
  printf("%s runs %d events %lu hash %016lx\n", bad ? "LEAK" : "same", runs, a->events, a->g);
  return bad != 0;
}

static FILE *f; static int bad_calls, calls, only = -1; static u64 count;
static bytes get(void) { bytes x; if (fread(&x.n, 8, 1, f) != 1) die("scenario"); x.p = malloc(x.n + 1); if (fread(x.p, 1, x.n, f) != x.n) die("scenario"); return x; }
static int wanted(u64 k) {                                  /* CALLS = a,b,..: only these calls; EACH = n: each n-th call */
  const char *s = getenv("CALLS"); if (only >= 0) return k == only; if (!s) return !getenv("EACH") || k % atoi(getenv("EACH")) == 0;
  for (char *e; *s; s = e + (*e != 0)) { if (strtoul(s, &e, 10) == k) return 1; if (e == s) break; } return 0;
}
static void head(char name[33]) { if (fread(name, 32, 1, f) != 1) die("scenario"); if ((entry = ct_find(name)) < 0) die("entry"); }
static void inputs(void) { inp0 = get(); msg0 = get(); priv0 = get(); coins0 = get(); A.inp_len = inp0.n; A.msg_len = msg0.n; A.priv_len = priv0.n; A.coins_len = coins0.n; }
static u64 first_g, first_out;
static void first_run(u64 k, const char *name) {
  record = 1; tape_n = 0; load(-1);
#ifdef CT_SHADOW
  extern u8 ct_T[1088], ct_flag[]; static int sites; int was = bad_taint, now = 0;
  ct_unmark(A.pub, pub0.n); ct_mark(A.sec, sec0.n); ct_mark(priv, priv0.n); ct_mark(coins, coins0.n); ct_mark(A.work, ct_work_bytes);
  memset(ct_T, 0, 1088); ct_unmark((u8 *)__builtin_frame_address(0) - 2048, 2048);
  run(); for (u64 i = 0; i < (1 << 20); i++) now += ct_flag[16 * i] != 0;
  if (now > sites || bad_taint > was) printf("taint: call %lu, %s\n", k, name);
  sites = now;
#else
  (void)k; (void)name; run();
#endif
  first_g = ct_g; first_out = outh; record = 0;
}
static void examine(u64 k, const char *name) {
  int r = 0; calls++;
  if (!strcmp(mode, "trace")) for (int i = 0; vary[i]; i++) {
    int v = vary[i] - '0'; if (v == 3 && !alts) continue;
    child(sb, v, seed + i + k, ~0ull);
    if (!sb->done || sb->fault || sb->g != first_g || sb->out != first_out) {
      r = 1; printf("differs variant %d:%s%s%s\n", v, sb->g != first_g ? " trace" : "", sb->out != first_out ? " output" : "", sb->done && !sb->fault ? "" : " crash");
    }
  }
  else if (!strcmp(mode, "residue")) { printf("call %lu: ", k); residue(n); }
  else r = places();
  if (r && !bad_calls++) { FILE *h = fopen("bad-call", "w"); fprintf(h, "%lu\n", k); fclose(h); printf("call %lu, %s\n", k, name); }
}
#include "calls.h"
int main(int argc, char **argv) {
  if (argc < 3 || !(f = fopen(argv[1], "rb"))) die("usage");
  u64 h[3]; if (fread(h, 8, 3, f) != 3) die("scenario");
  count = h[2]; pub0 = (bytes){calloc(h[0] + 1, 1), h[0]}; sec0 = (bytes){calloc(h[1] + 1, 1), h[1]}; alt[0][0] = (bytes){calloc(h[1] + 1, 1), h[1]};
#ifdef CT_SHADOW
#define ROOM ct_room
#else
#define ROOM(n) aligned_alloc(64, ((n) + 127) / 64 * 64)
#endif
  A = (ct_args){ROOM(ct_work_bytes), ROOM(h[0]), h[0], ROOM(h[1]), h[1], inp = ROOM(64 << 20), 0, msg = ROOM(1 << 20), 0, priv = ROOM(1 << 20), 0, coins = ROOM(4096), 0};
  tape = malloc(256 << 20);
  mode = argv[2];
  n = argc > 3 ? atoi(argv[3]) : 1; vary = getenv("VARY") ? getenv("VARY") : "32"; taint = !strcmp(mode, "taint");
  if (!strcmp(mode, "places")) { FILE *g = fopen("bad-call", "r"); if (!g || fscanf(g, "%d", &only) != 1) die("bad-call"); }
  if (!taint) sa = shared(), sb = shared();
#ifdef CT_SHADOW
  bad_taint += ct_low_stack(all);
#else
  all();
#endif
  if (taint) { printf("taint done %d\n", bad_taint); return bad_taint != 0; }
  if (!strcmp(mode, "trace")) printf("%s calls %d\n", bad_calls ? "LEAK" : "same", calls);
  else if (only >= 0) printf("LEAK at call %d\n", only);
  return bad_calls != 0;
}
