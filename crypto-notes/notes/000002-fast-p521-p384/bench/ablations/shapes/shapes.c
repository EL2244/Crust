/* shapes test SCALAR..: every routine against the portable code, on random scalars, the ends of the range and those given.
 * shapes time: ECDH by each routine and by the programs with six bases. Built on stamped assembly (-DSTAMPS), it times
 * the phases of the routines. shapes time N takes the first N forms. BITS is added to the CPU feature word. */
#include "../turns.h"
#include "curve.c"

static const struct { int bits; unsigned keep; int routine; const char *comparison, *name; } forms[] = {
    {384, ~0u, r384_times, "shape-256", "four bases"},
    {384, ~0u, r384_times_two, "shape-256", "two bases"},
    {384, ~0u, r384_times_merged, "shape-256", "four merged digits"},
    {384, ~0u, r384_times_table, "shape-256", "one table"},
    {384, ~0u, 0, "shape-256", "six bases in bytecode"},
    {384, ~FASTP_SPACED, 0, "shape-256", "six bases without fences"},
    {521, ~0u, r521_windows, "designs", "paired windows"},
    {521, ~0u, 0, "designs", "six bases in bytecode"},
    {521, ~FASTP_SPACED, 0, "designs", "six bases without fences"},
    {521, FASTP_MULX | FASTP_AVX2, r521avx2_times, "designs", "paired windows"},
    {521, FASTP_MULX | FASTP_AVX2, 0, "designs", "six bases in bytecode"},
    {384, FASTP_MULX, r384_times_adx, "designs", "one table"},
    {384, FASTP_MULX, 0, "designs", "six bases in bytecode"},
    {521, FASTP_MULX, r521_times_adx, "designs", "one table"},
    {521, FASTP_MULX, 0, "designs", "six bases in bytecode"}};
enum { FORMS = sizeof forms / sizeof *forms };
static fastp_curve curves[FORMS] __attribute__((aligned(64))), plain[2];
static fastp_extra further[2];
static fastp_work work __attribute__((aligned(64)));
static int wanted = FORMS;
static uint8_t secret[66], points[2][132], seed[32], out[132];

/* A stamp logs the time and the number of the phase that begins; 0 ends the routine. */
uint64_t stamp_log[2 * 400], *stamp_at = stamp_log, stamp_saved[3];

static void draw(uint8_t *k, int n) {
  for (int i = 0; i < n; i++) k[i] = (uint8_t)random();
  if (n == 66) k[0] &= 1;
}

/* init makes the curves, with the word CHOICE naming the form's routine for TIMES. avx2 is for AMD's cores, and
 * the form without fences for cores on which only the programs have them. */
static int init(int f) {
  unsigned cpu = fastp_cpu() | (getenv("BITS") ? (unsigned)atoi(getenv("BITS")) : 0), r = (unsigned)forms[f].routine;
  if (forms[f].keep == (FASTP_MULX | FASTP_AVX2) && !(cpu & FASTP_AVX2)) return 0;
  if (forms[f].keep == ~(unsigned)FASTP_SPACED && (cpu & (FASTP_SPACED | FASTP_PACED)) != FASTP_SPACED) return 0;
  fastp_init(&curves[f], &work, forms[f].bits, cpu & forms[f].keep & ~FASTP_TUNED);
  if (r) ((curve *)&curves[f])->constants[CHOICE] = (uint64_t)r << 24 | (uint64_t)(routines[r].stack + 64 + 16384 + 4095) / 4096 << 8;
  return 1;
}

/* by_choice is fastp_ecdh for a routine, with the program given. */
static int by_choice(const curve *c, const uint64_t *program, uint8_t *to, const uint8_t *d, const uint8_t *point) {
  drain();
  stamp_at = stamp_log;
  memory *m = memory_for_routines(c, &work, NO_INVERT);
  if (comb_of_bytes(c, m, 0, m->tables, point, seed) || run(c, POINT_CHECK, m, 0, 0, 0, 0)) return 1;
  for (int i = 0; i < 256; i += 8) __builtin_prefetch(program + i);
  return execute(c, program, m, m->tables, d, 0, to);
}

static void ecdh(void *arg) {
  const curve *c = arg;
  const uint8_t *point = points[c->bits == 521];
  secret[20]++;
  if (routine(c, TIMES) ? by_choice(c, c->store + c->start[ECDH_BY], out, secret, point)
                        : fastp_ecdh(arg, &work, out, secret, point, seed)) abort();
}

static void flush(void *arg) {
  const curve *c = arg;
  flush_bytes(c, offsetof(curve, store) + 8 * (size_t)c->base[PUBLIC]);
  flush_bytes(&work, sizeof work);
}

static int test(int given, char **scalars) {
  int failed = 0;
  for (int f = 0; f < FORMS; f++) {
    if (!forms[f].routine || !init(f)) continue;
    const curve *c = (const curve *)&curves[f];
    int wide = c->bits == 521, wrong = 0, all = 2064 + 2 * given;
    uint64_t both[128], t[9];
    program p = {c, both, 0, 0, 0}; /* as ECDH_BY, with both coordinates */
    frame g = begin(&p);
    scalar(&p, T0, 0);
    scale_point(g);
    affine(g, TIMES, T0, 1);
    fastp_emit(&p, STORE, c->size, 0, SLOT * T0, 0);
    fastp_emit(&p, STORE, c->size, c->size, SLOT * T1, 0);
    fastp_emit(&p, END, pages(TIMES), 0, 0, 0);
    for (int i = 0; i < all; i++) { /* those given and 1 to 32, each with n less it, then random ones */
      uint8_t k[66], a[132], b[132], x[66];
      draw(k, c->size);
      draw(seed, 32);
      if (i < 64 + 2 * given) {
        memset(t, 0, sizeof t);
        if (i / 2 < given) hex(t, scalars[i / 2]);
        else t[0] = (uint64_t)(i / 2 - given + 1);
        if (i % 2) fastp_sub(t, c->constants + SLOT * N, t);
        fastp_store(k, t, c->size, -1);
      }
      wrong += fastp_multiply(&plain[wide], &further[wide], &work, a, k, points[wide], seed) || by_choice(c, both, b, k, points[wide])
          || by_choice(c, c->store + c->start[ECDH_BY], x, k, points[wide]) || memcmp(a, b, 2 * (size_t)c->size) || memcmp(a, x, (size_t)c->size);
      if (i % 8 == 0) memcpy(points[wide], a, 132);
    }
    printf("P-%d %s, %s: %d of %d wrong\n", c->bits, field_of(c)->name, forms[f].name, wrong, all);
    failed += wrong > 0;
  }
  return failed;
}

#ifdef STAMPS
static const char *const phases[] = {"ends", "run", "lanes", "look-ups", "chain", "additions", "loop of the chain"};
typedef struct { curve *c; int phase; uint64_t whole; } stamped;

static void stamped_ecdh(void *arg) {
  stamped *s = arg;
  s->whole = now();
  ecdh(s->c);
  s->whole = now() - s->whole;
}

static uint64_t phase(void *arg) {
  const stamped *s = arg;
  uint64_t sum = 0;
  for (uint64_t *x = stamp_log; x + 2 < stamp_at; x += 2)
    if (x[1] == (uint64_t)s->phase || (!s->phase && x[1]) || (s->phase == 4 && x[1] == 6)) sum += x[2] - x[0];
  return s->phase ? sum : s->whole - sum;
}

/* by_itself runs one kernel of the chain 48 times by itself, on zeros. */
extern char Ltimes384double[], Ltimes384add[];
static void by_itself(void *kernel) {
  static uint64_t room[4096] __attribute__((aligned(64)));
  for (int i = kernel == Ltimes384add ? 48 : 1; i > 0; i--)
    __asm__ volatile("sub $128, %%rsp; push %%rbp; mov %0, %%r14; lea 8192(%0), %%r9; lea 2048(%%r9), %%r10; xor %%ebp, %%ebp; mov $48, %%ebx\n"
                     "call *%1; pop %%rbp; add $128, %%rsp"
        : : "r"(room), "r"(kernel) : "rax", "rbx", "r9", "r10", "r14", "memory", "cc");
}

static void timed(void) {
  static stamped s[FORMS][7];
  for (int i = 0; i < 2; i++) {
    turn_t *t = turn("steps", 384, "ifma", "step", i ? "addition alone" : "doubling alone", 0, by_itself, i ? Ltimes384add : Ltimes384double);
    t->units = 48;
    strcpy(t->how, "the kernel in a loop of its own without fences");
  }
  for (int f = 0; f < wanted; f++) {
    if (!forms[f].routine || !init(f)) continue;
    curve *c = (curve *)&curves[f];
    turn_t *call = turn("phases", c->bits, field_of(c)->name, "ecdh", forms[f].name, 0, ecdh, c);
    for (int i = 0; i < 7; i++) {
      s[f][i] = (stamped){c, i, 0};
      stamped_ecdh(&s[f][i]);
      if (stamp_at < stamp_log + 6 || !phase(&s[f][i])) continue;
      turn_t *t = turn("phases", c->bits, field_of(c)->name, "ecdh", phases[i], call, stamped_ecdh, &s[f][i]);
      t->part = phase;
      strcpy(t->how, "share of the call by time stamps");
    }
  }
}
#else
/* The two loops of the programs with six bases, alone: 200 doublings, and the 64 or 87 steps 2R + T of ECDH. */
typedef struct { const curve *c; uint64_t op[2]; } loop;
static void looped(void *arg) {
  const loop *l = arg;
  memory *m = memory_of(l->c, &work);
  m->w[PACE] &= ~(uint64_t)COLD;
  execute(l->c, l->op, m, 0, 0, 0, 0);
}

static void timed(void) {
  static loop loops[FORMS][2];
  turn_t *base = 0;
  for (int f = 0; f < wanted; f++) {
    if (!init(f)) continue;
    const curve *c = (const curve *)&curves[f];
    if (f && forms[f].routine && !forms[f - 1].routine) base = 0;
    turn_t *t = turn(forms[f].comparison, c->bits, field_of(c)->name, "ecdh", forms[f].name, base, ecdh, &curves[f]);
    if (!strcmp(t->comparison, "designs")) t->flush = flush; /* the added routines have the prefetches of four bases */
    if (!base) base = t;
    if (forms[f].routine || forms[f].keep != ~0u) continue;
    const uint64_t *op = c->store + c->start[ECDH];
    while ((*op & 255) != STEP) op += 1 + ((*op & 255) == SCAN);
    loops[f][0] = (loop){c, {TWICE | 200 << 8 | (uint64_t)(FIELD_AT + plane.at) << 16, END}};
    loops[f][1] = (loop){c, {*op, END}};
    for (int i = 0; i < 2; i++) {
      t = turn("steps", c->bits, field_of(c)->name, "step", i ? "STEP" : "TWICE", 0, looped, &loops[f][i]);
      t->units = (double)(loops[f][i].op[0] >> 8 & 255);
      strcpy(t->how, "the handler alone");
    }
  }
}
#endif

int main(int argc, char **argv) {
  srandom((unsigned)now());
  for (int i = 0; i < 2; i++) {
    fastp_init(&plain[i], &work, i ? 521 : 384, 0);
    fastp_extend(&plain[i], &further[i]);
    draw(secret, 66);
    if (fastp_public_key(&plain[i], &work, points[i], secret)) return 1;
  }
  draw(seed, 32);
  if (argc > 1 && !strcmp(argv[1], "test")) return test(argc - 2, argv + 2);
  if (argc > 2) wanted = atoi(argv[2]);
  timed();
  for (int i = 0; i < turn_count; i++) all_turns[i].settle = 3000; /* each form runs at the clock that it causes */
  turns();
}
