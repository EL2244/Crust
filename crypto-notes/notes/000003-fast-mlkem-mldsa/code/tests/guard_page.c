/* A call that overflows the stack faults at the guard page and writes nothing below it. */
#ifdef __linux__
#define _GNU_SOURCE
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>
#include "fastpq.h"

enum { BELOW = 1 << 18, STACK = 1 << 15 };
static uint8_t pk[2592], sk[4896], sig[4627], seed[32], *below;
static void report(int signal) {
  size_t changed = 0;
  for (size_t i = 0; i < BELOW; i++) changed += below[i] != 0xa5;
  printf("%zu bytes changed below the guard\n", changed), fflush(stdout);
  _exit(!signal || changed);
}
static void sign(void) { fastpq_mldsa87_sign(fastpq_cpu(), sig, sk, seed, 3, 0, 0, seed), report(0); }

int main(void) {
  static char other[1 << 16];
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  ucontext_t small;
  fastpq_mldsa87_keygen(0, pk, sk, seed);
  below = mmap(0, BELOW + page + STACK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  memset(below, 0xa5, BELOW), mprotect(below + BELOW, page, PROT_NONE);
  sigaltstack(&(stack_t){.ss_sp = other, .ss_size = sizeof other}, 0);
  sigaction(SIGSEGV, &(struct sigaction){.sa_handler = report, .sa_flags = SA_ONSTACK}, 0);
  sigaction(SIGBUS, &(struct sigaction){.sa_handler = report, .sa_flags = SA_ONSTACK}, 0);
  getcontext(&small);
  small.uc_stack = (stack_t){.ss_sp = below + BELOW + page, .ss_size = STACK};
  makecontext(&small, sign, 0);
  return setcontext(&small);
}
#else
int main(void) { return 0; }
#endif
