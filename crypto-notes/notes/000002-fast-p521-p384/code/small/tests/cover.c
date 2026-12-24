/* For coverage.py, which puts a trap with a number at each label of the assembly and on both ways of each branch. The
 * first time that a trap is met, its number is written down and it becomes a nop. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

extern char __executable_start[], etext[];
static int file;

static void trapped(int number) { exit(99 + number); } /* the code's own trap: exit saves the counts */

static void met(int number, siginfo_t *info, void *context) {
  mcontext_t *m = &((ucontext_t *)context)->uc_mcontext;
#ifdef __x86_64__
  uint8_t *at = (uint8_t *)--m->gregs[REG_RIP]; /* int3 and two bytes */
  uint16_t mark = (uint16_t)(at[1] | at[2] << 8);
  memcpy(at, "\x0f\x1f\x00", 3);
#else
  uint32_t *at = (uint32_t *)m->pc; /* brk */
  uint16_t mark = (uint16_t)(*at >> 5);
  if (mark < 8) trapped(0);
  *at = 0xd503201f;
  __builtin___clear_cache((char *)at, (char *)(at + 1));
#endif
  (void)number, (void)info;
  if (write(file, &mark, 2) != 2) _exit(99);
}

__attribute__((constructor)) static void start(void) {
  file = open("marks", O_WRONLY | O_APPEND | O_CREAT, 0600);
  if (mprotect(__executable_start, (size_t)(etext - __executable_start), PROT_READ | PROT_WRITE | PROT_EXEC)) _exit(99);
  static char aside[1 << 16]; /* the frame of a trap would step over the guard page of a short stack (guard_test) */
  sigaltstack(&(stack_t){.ss_sp = aside, .ss_size = sizeof aside}, 0);
  sigaction(SIGTRAP, &(struct sigaction){.sa_sigaction = met, .sa_flags = SA_SIGINFO | SA_ONSTACK}, 0);
  signal(SIGILL, trapped);
}

/* The tests take their seed from the clock. A fixed one gives the same coverage in each run. */
time_t time(time_t *t) { return (void)t, 1; }
