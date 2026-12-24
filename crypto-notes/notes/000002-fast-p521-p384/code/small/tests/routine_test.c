/* BASE and TIMES give what the portable code gives, and DIVIDE and PAIR quotients, on scalars and points at the edges, whatever registers and
 * stack held before; the routines keep to the stack that routines.h names. */
#define _GNU_SOURCE
#ifdef __APPLE__ /* for ucontext.h, and all else beside it */
#define _XOPEN_SOURCE 700
#define _DARWIN_C_SOURCE
#endif
#include "oracle.h"
#include <signal.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>

typedef struct { number x, y; } point;
static fastp_curve portable;
static number p, n;

static number from_bytes(const uint8_t *b) {
  number a = nought;
  for (int i = 0; i < c->size; i++) a.w[i / 8] |= (uint64_t)b[c->size - 1 - i] << i % 8 * 8;
  return a;
}

static point of_g(number k) {
  uint8_t d[66], out[132];
  to_bytes(d, k, c->size);
  if (fastp_public_key(&portable, &work, out, d)) FAIL("the portable code refuses");
  return (point){from_bytes(out), from_bytes(out + c->size)};
}

static number x_of(number k, point q) {
  uint8_t d[66], in[132] = {0}, out[66];
  to_bytes(d, k, c->size), to_bytes(in, q.x, c->size), to_bytes(in + c->size, q.y, c->size);
  if (fastp_ecdh(&portable, &work, out, d, in, in)) FAIL("the portable code refuses");
  return from_bytes(out);
}

static number power(number a, number e) {
  number z = unity;
  for (int i = c->bits; i >= 0; i--) {
    z = times(z, z, p);
    if (bit(e, i)) z = times(z, a, p);
  }
  return z;
}

/* strange returns a point whose x is at an edge. Both primes are 3 modulo 4. */
static point strange(void) {
  number quarter = sum(p, unity), b, g = of_g(unity).x, three = {{3}};
  for (int i = 0; i < 9; i++) quarter.w[i] = quarter.w[i] >> 2 | (i < 8 ? quarter.w[i + 1] << 62 : 0);
  b = minus(times(of_g(unity).y, of_g(unity).y, p), times(g, minus(times(g, g, p), three, p), p), p);
  for (;;) {
    number x = edgy(p), square = plus(times(x, minus(times(x, x, p), three, p), p), b, p), y = power(square, quarter);
    if (equal(times(y, y, p), square)) return (point){x, below(2) ? y : difference(p, y)};
  }
}

/* scalar_for returns the numbers next to 0, n/2 and n first, then those that routines on P-384 treat apart, under a mask,
 * since an addition would meet equal points. */
static number scalar_for(int step) {
  number small = {{(uint64_t)step / 4 + 1}}, half = *slot(HALF), k;
  if (step < 136) return (number[]){small, difference(n, small), sum(half, small), difference(half, small)}[step % 4];
  static const char *const apart[] = {
      "66", "1e00000000001e00000000001e00000000001e00000000000e000000000005fffffffffffa000000000006",
      "1e00000000000000000000001e000000000000000000000006000000000000000000000006",
      "2222222222222221e221ddde1e221de1dde1de21de1e22221e1dde21ddde1e22",
      "f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ef6f2fcf10506fd0f090afd02f900f70afcfd08fafcf4f903",
      "333333333333333333333333333333333333333333333333132f10cd30f2f1130cced0ef0cecf32f3130cd2f1110ed2f"};
  if (step > 136 && step <= 166) {
    k = nought;
    for (const char *s = apart[step > 148 ? (step - 149) / 6 : (step - 137) / 2]; *s; s++)
      k = sum(sum(sum(k, k), sum(k, k)), nought), k = sum(sum(sum(k, k), sum(k, k)), (number){{(uint64_t)(*s > '9' ? *s - 87 : *s - 48)}});
    if (step <= 148) return step % 2 ? k : difference(n, k);
    k = difference(n, k), k.w[(step - 149) % 6] -= 2; /* as the first three of them, but for one word */
    return k;
  }
  if (step > 166 && step <= 171) { /* and for one bit of two words */
    k = difference(n, (number){{102}});
    uint64_t ones = k.w[step - 166] & ~(uint64_t)1, lowest = ones & -ones;
    k.w[step - 166] ^= lowest, k.w[0] ^= lowest;
    return k;
  }
  if (step % 4 == 0) {
    for (int i = 0; i < 9; i++) k.w[i] = random_word();
    return times(unity, k, n);
  }
  do k = edgy(n);
  while (equal(k, nought));
  return k;
}

static __attribute__((noinline)) void litter(void) {
  volatile uint64_t junk[8192];
  for (int i = 0; i < 8192; i++) junk[i] = random_word();
  (void)junk[0];
}

static int public; /* the routines are those of fastp_run_open384 */

/* chosen is the instruction for routine r, and RUN_FOR runs it on its machine. */
static uint64_t chosen(enum code code, int r) {
  m.w[CHOICE] = (uint64_t)(r - (public && code == TIMES)) << 8 * byte_of(code);
  return op(code, byte_of(code), SLOT * WORK, SLOT * T0, SLOT * POINT);
}
#if defined(FASTP_X86) && !defined(FASTP_NO_ASM384)
#define OPEN_MACHINE fastp_run_open384
#else
#define OPEN_MACHINE 0
#endif
#define RUN_FOR(code, ...) \
  (scramble(), public ? OPEN_MACHINE : field_of(c)->run)((uint64_t[]){__VA_ARGS__, END}, m.w, 0, 0, 0, 0)

/* multiply runs routine r on k, k2 and q, after a check that fails if asked to. For TIMES, k2 is the scale of q. */
static void multiply(enum code code, int r, number k, number k2, point q, int fails) {
  *slot(T0) = k, *slot(T1) = k2, *slot(POINT) = q.x, *slot(POINT + 1) = q.y, *slot(POINT + 2) = unity;
  if (code == TIMES && !public) {
    number square = times(k2, k2, p);
    *slot(POINT) = times(q.x, square, p), *slot(POINT + 1) = times(q.y, times(square, k2, p), p), *slot(POINT + 2) = k2;
  }
  uint64_t instruction = chosen(code, r);
  if (code <= TIMES) m.w[PACE] = (uint64_t)below(2) * PACED | (uint64_t)below(2) * RUNS; /* with and without fences */
  before = m;
  litter();
  int status = RUN_FOR(code, op(CHECK, 0, 0, SLOT * (fails ? ZERO : ONE), SLOT * N), instruction);
  if (status != fails) FAIL("routine %d changes the status", r);
  unchanged(WORK, 0, "a routine");
  for (int i = WORK; i < WORK + (code > TIMES ? 1 : 3); i++) {
    if (!less(*slot(i), code > TIMES ? p : sum(p, p))) FAIL("routine %d gives too large a number", r);
    if (!less(*slot(i), p)) *slot(i) = difference(*slot(i), p);
  }
}

/* The denominators of x and y. */
static number under_x(int r) { return routines[r].form == JAC ? times(*slot(WORK + 2), *slot(WORK + 2), p) : *slot(WORK + 2); }
static number under_y(int r) {
  return routines[r].form == JAC ? times(under_x(r), *slot(WORK + 2), p) : *slot(WORK + 2);
}
static int has_x(int r, number x) { return !equal(under_x(r), nought) && equal(times(x, under_x(r), p), *slot(WORK)); }
static int is(int r, point q) {
  number v = under_y(r);
  return has_x(r, q.x) && equal(times(q.y, v, p), *slot(WORK + 1));
}

static void test_base(int r, int steps) {
  point junk = {edgy(p), edgy(p)};
  for (int i = 0; i < steps; i++) {
    number k = scalar_for(i);
    multiply(BASE, r, k, nought, junk, 0);
    if (!is(r, of_g(k))) FAIL("routine %d, step %d", r, i);
  }
  for (int i = 0; i < 3; i++) {
    multiply(BASE, r, (number[]){nought, n, difference(nought, unity)}[i], nought, junk, 1);
    if (!is(r, of_g(unity))) FAIL("routine %d after a failed check", r);
  }
}

static void test_times(int r, int steps) {
  for (int i = 0; i < steps; i++) {
    number k = scalar_for(i), j = scalar_for(below(steps));
    multiply(TIMES, r, k, scalar_for(below(steps)), of_g(j), 0);
    if (!is(r, of_g(times(j, k, n)))) FAIL("routine %d, step %d", r, i);
  }
  for (int i = 0; i < steps / 20; i++) { /* the portable code gives x; q, [k]q and −[k + 1]q lie on a line */
    point q = strange(), a[2];
    number k = scalar_for(136 + i);
    if (less(k, (number){{2}}) || !less(sum(k, (number){{2}}), n)) continue;
    for (int j = 0; j < 2; j++, k = sum(k, unity)) {
      multiply(TIMES, r, k, scalar_for(136 + i), q, 0);
      a[j] = (point){x_of(k, q), times(*slot(WORK + 1), inverse(under_y(r), p), p)};
      if (!has_x(r, a[j].x)) FAIL("routine %d, strange point %d", r, i);
    }
    if (!equal(times(minus(a[0].y, q.y, p), minus(q.x, a[1].x, p), p), times(plus(a[1].y, q.y, p), minus(a[0].x, q.x, p), p)))
      FAIL("routine %d, y for strange point %d", r, i);
  }
  point q = strange();
  for (int i = 0; i < 3; i++) {
    multiply(TIMES, r, (number[]){nought, n, difference(nought, unity)}[i], unity, q, 1);
    if (!is(r, q)) FAIL("routine %d after a failed check", r);
  }
}

/* quotient says whether DIVIDE or PAIR gave b/a modulo p, and PAIR R/2b2 modulo n, as INVERT; multiply takes (b, b2) for a point. */
static int quotient(enum code code, number a, point b) {
  return equal(times(*slot(WORK), a, p), b.x) && (code == DIVIDE || (less(*slot(WORK + 1), n) && equal(times(*slot(WORK + 1), b.y, n), *slot(HALF))));
}

#if defined(__x86_64__) && defined(__linux__)
#include <sys/mman.h>
/* Other rules than that of period three (chapter 7) divide most numbers too, so the loop is stopped after each pass of 51
 * steps. It has 64f, 64g modulo 2^32 and, while the counter c has stayed small, the byte 128 − c in r8, r11 and r10, and
 * for the second inverse in rax, rsi and rdi. */
enum { PASSES = 28 };
static uint8_t *back[2], *last;
static uint64_t seen[PASSES][6];
static int covered, passes, stop; /* if stop is not 0, the loop is left after so many passes */

static void stepped(int signal, siginfo_t *info, void *context) {
  greg_t *r = ((ucontext_t *)context)->uc_mcontext.gregs;
  uint8_t *at = (uint8_t *)r[REG_RIP];
  (void)signal;
  if (info->si_code == TRAP_TRACE) { /* looking for the loop, the only long jump back */
    if (last && last[0] == 0x0f && last[1] == 0x85 && at + 1024 < last) back[passes] = last;
    last = at;
    return;
  }
  static const int kept[] = {REG_R8, REG_R11, REG_R10, REG_RAX, REG_RSI, REG_RDI};
  for (int i = 0; i < 6 && passes < PASSES; i++) seen[passes][i] = (uint64_t)r[kept[i]];
  int32_t by;
  memcpy(&by, at + 1, 4);
  passes++, r[REG_RIP] += 5 + (r[REG_EFL] & 64 || passes == stop ? 0 : by);
}

/* watch puts a trap on the jump. */
static void watch(enum code code, int r) {
  static char aside[65536];
  struct sigaction was;
  sigaction(SIGTRAP, 0, &was);
  if ((covered = was.sa_handler != SIG_DFL && was.sa_sigaction != stepped)) return; /* cover.c has the traps */
  sigaltstack(&(stack_t){.ss_sp = aside, .ss_size = sizeof aside}, 0);
  sigaction(SIGTRAP, &(struct sigaction){.sa_sigaction = stepped, .sa_flags = SA_SIGINFO | SA_ONSTACK}, 0);
  uint64_t instruction = chosen(code, r);
  passes = code - DIVIDE, last = 0;
  __asm__ volatile("lea -128(%%rsp), %%rsp; pushf; orw $256, (%%rsp); popf; lea 128(%%rsp), %%rsp" : : : "cc", "memory");
  RUN_FOR(code, instruction);
  __asm__ volatile("lea -128(%%rsp), %%rsp; pushf; andw $~256, (%%rsp); popf; lea 128(%%rsp), %%rsp" : : : "cc", "memory");
  uint8_t *at = back[code - DIVIDE];
  if (!at || mprotect((void *)((uintptr_t)at & -4096ul), 4096, PROT_READ | PROT_WRITE | PROT_EXEC)) FAIL("routine %d has no loop", r);
  *at = 0xcc;
}

/* follows also checks the result, which is w·f/a for the f at the end (late: before the last pass), with the sign that makes it 1 modulo 4. Few numbers need the last pass. */
static int follows(int late, const uint64_t *first, number modulus, number a, number w, number result) {
  number f = modulus, g = a, before = f;
  for (int k = 0, counter = 0, small = 1; k < 51 * passes; k++) {
    int odd = g.w[0] & 1, swap = odd && counter >= 0;
    if (k % 51 == 0) before = f;
    number next = !odd ? g : k % 3 == 2 ? sum(g, f) : difference(g, f);
    for (int i = 0; i < 9; i++) next.w[i] = i < 8 ? next.w[i] >> 1 | next.w[i + 1] << 63 : (uint64_t)((int64_t)next.w[i] >> 1);
    if (swap) f = g;
    g = next, counter = swap ? -counter : counter + (k % 3 > 0), small &= abs(counter) < 63;
    if (k % 51 < 50) continue;
    const uint64_t *r = first + k / 51 * 6;
    f = difference(nought, f), g = difference(nought, g); /* a pass turns both signs */
    if ((uint32_t)(r[0] ^ f.w[0] << 6) || (uint32_t)(r[1] ^ g.w[0] << 6)) return 0;
    if (small && (uint8_t)(r[2] + (uint64_t)counter) != 128) return 0;
  }
  if (late) f = before;
  if (f.w[0] & 2) f = difference(nought, f);
  if (f.w[8] >> 63) f = sum(f, modulus);
  return equal(times(result, a, modulus), times(w, f, modulus));
}

/* stepwise says whether the last division took its steps by the rule. */
static int stepwise(enum code code, number a, point b) {
  int late = code == DIVIDE, good = passes == (stop ? stop : (c->bits == 384 ? 20 : 27) + late) && follows(late, seen[0], p, a, b.x, *slot(WORK)) &&
             (code == DIVIDE || follows(0, seen[0] + 3, n, b.y, *slot(HALF), *slot(WORK + 1)));
  passes = 0;
  return good || covered;
}
#else
static void watch(enum code code, int r) { (void)code, (void)r; }
static int stepwise(enum code code, number a, point b) { return (void)code, (void)a, (void)b, 1; }
static int passes, stop;
#endif

/* Numbers with many zeros at the low end make the counter large before it turns. */
static number divisor(number modulus, int i) {
  number a = edgy(modulus);
  for (int k = 0, zeros = below(c->bits - 1); i % 2 && k < 9; k++) a.w[k] &= zeros >= 64 * k + 64 ? 0 : zeros > 64 * k ? ~0ull << zeros % 64 : ~0ull;
  return equal(a, nought) ? unity : a;
}

/* Half of the cases have results at the edges, for the carries of the last reduction. */
static point dividends(number a, int i) {
  number small = {{random_word() >> below(64), below(2) ? random_word() : 0}}, x = i % 16 < 12 ? edgy(p) : small, y = divisor(n, i);
  if (i % 16 > 13) x = difference(p, sum(x, unity)), y = difference(n, sum(small, unity));
  else if (i % 16 > 11) y = sum(small, unity);
  else if (i % 16 == 7) /* 64x has ones up to the size of p, and the multiple of p carries through them */
    x = difference(single_bit(c->bits - 6), sum(small, unity)), x.w[(c->bits - 6) / 64] |= (1 + (uint64_t)below(62)) << (c->bits - 6) % 64;
  return i % 16 < 8 ? (point){x, i % 4 > 1 ? y : scalar_for(i)} : (point){times(a, x, p), times(inverse(y, n), *slot(HALF), n)};
}

static void test_division(enum code code, int steps) {
  const int r = 0;
  watch(code, r);
  for (int i = 0; i < 4 * steps; i++) {
    number a = divisor(p, i);
    point b = dividends(a, i);
    passes = 0, stop = i % 3 ? 0 : 1 + below(19);
    multiply(code, r, a, nought, b, 0);
    if (!stepwise(code, a, b)) FAIL("instruction %d, step %d, steps", code, i);
    stop = 0;
    multiply(code, r, a, nought, b, 0);
    if (!quotient(code, a, b)) FAIL("routine %d, step %d", r, i);
  }
}

/* On a painted stack. The unit writes zeros to the pages that it probes, and the machine has a frame of its own. */
static enum code called;
static int number_called;
static uint64_t *top;
static void call_routine(void) {
  top = __builtin_frame_address(0);
  RUN_FOR(called, chosen(called, number_called));
}

static void test_depth(enum code code, int r) {
  enum { FRAME = 1024 };
  static uint64_t stack[16384];
  static ucontext_t here, there;
  static int deepest;
  deepest = 0;
  multiply(code, r, scalar_for(136), scalar_for(136), of_g(unity), 0);
  for (int shift = 0; shift < 16; shift += 2) { /* frames are aligned */
    memset(stack, 0xa5, sizeof stack);
    getcontext(&there);
    there.uc_stack = (stack_t){.ss_sp = stack, .ss_size = sizeof stack - 8 * (size_t)shift}, there.uc_link = &here;
    makecontext(&there, call_routine, 0);
    called = code, number_called = r;
    swapcontext(&here, &there);
    uint64_t *low = stack;
    while (*low == 0xa5a5a5a5a5a5a5a5 || !*low) low++;
    if (8 * (top - low) > deepest) deepest = (int)(8 * (top - low));
  }
  if (deepest > routines[r].stack + FRAME || deepest < routines[r].stack - 4096)
    FAIL("routine %d takes %d bytes of stack, not %d", r, deepest, routines[r].stack);
}

/* END clears as many pages as CHOICE says. */
static void end_alone(void) {
  top = __builtin_frame_address(0);
  field_of(c)->run((uint64_t[]){op(END, 2 + number_called, 0, 0, 0)}, m.w, 0, 0, 0, 0);
}

static void test_end(void) {
  static uint64_t stack[16384];
  static ucontext_t here, there;
  static int i, pages;
  for (i = 0; i < 16; i++) {
    pages = 5 + i / 2, number_called = i % 2, m.w[CHOICE] = (uint64_t)pages << 8 * number_called;
    memset(stack, 0xa5, sizeof stack);
    getcontext(&there);
    there.uc_stack = (stack_t){.ss_sp = stack, .ss_size = sizeof stack - 16 * (size_t)i}, there.uc_link = &here;
    makecontext(&there, end_alone, 0);
    swapcontext(&here, &there);
    for (uint64_t *w = top - 512 * pages; w < top - 128; w++)
      if (*w) FAIL("END leaves a word %d bytes down", (int)(8 * (top - w)));
#if defined(__x86_64__) && !__has_feature(address_sanitizer) /* which aligns the frame below top */
    static int beyond;
    int more = 0; /* the same at each place in a cache line */
    while (!top[-512 * pages - more - 1]) more++;
    if (i && more != beyond) FAIL("END clears %d words beyond its pages, then %d", beyond, more);
    beyond = more;
#endif
  }
}

/* Numbers that name no routine of the curve trap, as the instructions do where a field lacks them. */
static void test_unknown(enum code code, int r) {
  int status;
  fflush(stdout);
  if (!fork()) _exit(RUN_FOR(code, chosen(code, r)));
  wait(&status);
  if (WIFSIGNALED(status) ? WTERMSIG(status) != SIGILL && WTERMSIG(status) != SIGTRAP : WEXITSTATUS(status) < 99) /* cover.c */
    FAIL("instruction %d runs with routine %d", code, r);
}

static void test_other(int code) {
  int status;
  fflush(stdout);
  if (!fork()) _exit(RUN_FOR(code, op(code, 1, 0, 0, 0)));
  wait(&status);
  if (WIFSIGNALED(status) ? WTERMSIG(status) != SIGILL && WTERMSIG(status) != SIGTRAP : WEXITSTATUS(status) < 99)
    FAIL("instruction %d runs", code);
}

static void test(int steps) {
  static char done[ROUTINES];
  fastp_init(&portable, &work, c->bits, 0);
  p = *slot(P), n = *slot(N);
  extern const char fastp_text_end384[] __attribute__((weak)), fastp_text_end521[] __attribute__((weak));
  long kib = (long)(c->constants[CHOICE] >> 56), text = (c->bits == 384 ? fastp_text_end384 : fastp_text_end521) - (const char *)text_of(c);
  if (kib && text < 1024 * kib && !getenv("PLAIN")) FAIL("BASE loads %ld KiB of %ld bytes", kib, text);
#define OTHER(name, curve, kind, form, stack) \
  if (curve != c->bits) test_unknown(kind, r##name);
  ROUTINES_ARM(OTHER) ROUTINES_X86(OTHER)
  for (int i = 0; i < 3 && divides(c) && !c->constants[CHOICE]; i++) {
    m.w[PACE] = i / 2 * WIDE_PAIR;
    test_division(i ? PAIR : DIVIDE, steps / 8);
  }
  m.w[PACE] = c->constants[PACE];
  for (enum code code = BASE; code <= TIMES; code++) {
    int r = routine(c, code);
    test_unknown(code, NO_ROUTINE), test_unknown(code, ROUTINES);
    if (!r || done[r]++) continue;
    (code == BASE ? test_base : test_times)(r, steps / 8);
    test_depth(code, r);
  }
  int first = opens(c);
  for (enum code code = BASE; code <= TIMES && opens(c) && !done[first + 1]; code++) {
    int r = first + (code == TIMES);
    done[r] = 1;
    test_unknown(code, r); /* the field does not run them */
    public = 1;
    test_unknown(code, ROUTINES + 1), test_unknown(code, first - 1);
    for (int other = SET; other <= ASK + 1 && code == BASE; other++) /* that machine has no elements */
      if ((other < BASE || other > TIMES) && other != REPEAT && other != NEXT) test_other(other);
    *slot(T0) = nought;
    if (RUN_FOR(code, op(REPEAT, 3, 0, 0, 0), op(WADD, 0, SLOT * T0, SLOT * T0, SLOT * ONE), NEXT) || slot(T0)->w[0] != 3 * slot(ONE)->w[0]) FAIL("a loop fails");
    (code == BASE ? test_base : test_times)(r, steps / 8);
    test_depth(code, r);
    public = 0;
  }
  if (routed(c)) test_end();
}
