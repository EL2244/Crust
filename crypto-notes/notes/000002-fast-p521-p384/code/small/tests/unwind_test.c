/* From timer signals in the assembly, some thousands in two programs and in the routines, an unwinder finds the caller and the registers
 * in kept (Linux). The few instructions around the return are seldom hit. */
#include "oracle.h"
#include <signal.h>
#include <sys/time.h>
#include <unwind.h>

#ifdef __x86_64__
static const int kept[] = {3, 6, 12, 13, 14, 15};
#else
static const int kept[] = {19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 72, 73, 74, 75, 76, 77, 78, 79}; /* and d8 to d15 */
#endif
static volatile int turn, inside, samples;
static uintptr_t want, got, lost;
static uint8_t bytes[200] = {0, 1};

/* Turn 0 has compiled code in place of the machine, which shows what to want. */
static int compiled(const uint64_t *p, uint64_t *w, const uint64_t *t, const uint8_t *a, const uint8_t *b, uint8_t *out) {
  return (void)p, (void)w, (void)t, (void)a, (void)b, (void)out, raise(SIGUSR1);
}
static machine *volatile run_on; /* these in no register */
static const uint64_t *volatile to_run, *volatile to_read;
static __attribute__((noinline)) void next_turn(void) {
  int by = turn % 5;
  if (!(int[]){1, 1, routine(c, BASE), routine(c, TIMES), opens(c)}[by]) by %= 2;
  to_run = c->store + c->start[(int[]){ONCE_COMB, SIGN, SIGN_BY, ECDH_BY, ROUTINE_SUM}[by]];
  to_read = by < 2 ? c->store + c->base[SECRET] : text_of(c);
  run_on = turn++ ? field_of(c)->run : compiled;
#if defined(FASTP_X86) && !defined(FASTP_NO_ASM384)
  if (by == 4) run_on = fastp_run_open384, to_run -= OPEN_WORDS;
#endif
}
static __attribute__((noinline)) void caller(void) {
  next_turn();
  memcpy(m.w, c->constants, sizeof c->constants);
#ifdef __aarch64__ /* distinct values, or wrong places would agree */
  __asm__ volatile(".irp r,19,20,21,22,23,24,25,26,27,28\n\tmov x\\r, #\\r\n\t.endr" ::: "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28");
  __asm__ volatile(".irp r,8,9,10,11,12,13,14,15\n\tfmov d\\r, #\\r\\().0\n\t.endr" ::: "d8", "d9", "d10", "d11", "d12", "d13", "d14", "d15");
#endif
  inside = 1;
  run_on(to_run, m.w, to_read, bytes, bytes, bytes + 66);
  inside = 0;
}
static _Unwind_Reason_Code look(struct _Unwind_Context *u, void *place) {
  int stopped; /* here, by the signal */
  uintptr_t ip = _Unwind_GetIPInfo(u, &stopped);
  if (stopped) *(uintptr_t *)place = ip;
  if (_Unwind_FindEnclosingFunction((void *)ip) != (void *)caller) return _URC_NO_REASON;
  got = stopped ? want : 0;
  for (size_t i = 0; i < sizeof kept / sizeof *kept && !stopped; i++) got = got * 31 + _Unwind_GetGR(u, kept[i]);
  return _URC_END_OF_STACK;
}
static void on_signal(int signal) {
  uintptr_t place = 1;
  if (inside && (signal == SIGUSR1 || turn > 1)) {
    got = ~want, samples++;
    _Unwind_Backtrace(look, &place);
    if (signal == SIGUSR1) want = got;
    if (got != want) lost = place;
  }
  setitimer(ITIMER_REAL, &(struct itimerval){{0, 0}, {0, 23}}, 0); /* the next one */
}

static void test(int steps) {
  signal(SIGUSR1, on_signal), signal(SIGALRM, on_signal);
  for (turn = samples = 0; c->field >= KIND_MULX && samples < (c->constants[CHOICE] ? 10 : 5) * steps;) caller();
  signal(SIGALRM, SIG_IGN);
  if (lost) FAIL("the caller is lost at caller%+ld", (long)(lost - (uintptr_t)caller));
}
