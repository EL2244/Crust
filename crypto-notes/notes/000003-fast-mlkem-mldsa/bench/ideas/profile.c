/* profile time N: the instruction addresses at which a timer interrupts operation N. profile steps N: the instructions that one call
 * runs (signing: the mean over 16 messages) and the 64-byte lines that hold them. profile names, cpu, sizes. Linux. */
#define _GNU_SOURCE
#include <elf.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>
#include "fastpq.h"

static const char *names[] = {"ML-KEM-768:keygen", "ML-KEM-768:encaps", "ML-KEM-768:encaps, precomputed key", "ML-KEM-768:decaps",
                              "ML-KEM-768:decaps, precomputed key", "ML-DSA-65:keygen", "ML-DSA-65:sign", "ML-DSA-65:sign, precomputed key",
                              "ML-DSA-65:verify", "ML-DSA-65:verify, precomputed key"};
static uint8_t ek[1184], dk[2400], ct[1088], pk[1952], sk[4032], sig[3309], a[5000], b[5000], m[64], zero[64];
static fastpq_mlkem768_ek kept_ek;
static fastpq_mlkem768_dk kept_dk;
static fastpq_mldsa65_signer signer;
static fastpq_mldsa65_verifier verifier;
static unsigned cpu;

static void call(int n, unsigned i) {
  memcpy(m, &i, sizeof i);
  switch (n) {
  case 0: fastpq_mlkem768_keygen(cpu, a, b, m); break;
  case 1: fastpq_mlkem768_encaps(cpu, a, b, ek, m); break;
  case 2: fastpq_mlkem768_encaps_prepared(a, b, &kept_ek, m); break;
  case 3: fastpq_mlkem768_decaps(cpu, b, ct, dk); break;
  case 4: fastpq_mlkem768_decaps_prepared(b, ct, &kept_dk); break;
  case 5: fastpq_mldsa65_keygen(cpu, a, b, m); break;
  case 6: fastpq_mldsa65_sign(cpu, a, sk, m, 32, 0, 0, zero); break;
  case 7: fastpq_mldsa65_sign_prepared(a, &signer, m, 32, 0, 0, zero); break;
  case 8: fastpq_mldsa65_verify(cpu, pk, sig, zero, 32, 0, 0); break;
  default: fastpq_mldsa65_verify_prepared(&verifier, sig, zero, 32, 0, 0);
  }
}

enum { SAMPLES = 20000 };
static unsigned long found[SAMPLES];
static volatile int count;
static void look(int signal, siginfo_t *info, void *context) {
  mcontext_t *at = &((ucontext_t *)context)->uc_mcontext;
#ifdef __x86_64__
  found[count % SAMPLES] = at->gregs[REG_RIP];
#else
  found[count % SAMPLES] = at->pc;
#endif
  count++;
}

static unsigned long place(pid_t child) {
  struct user_regs_struct r;
  struct iovec v = {&r, sizeof r};
  ptrace(PTRACE_GETREGSET, child, NT_PRSTATUS, &v);
#ifdef __x86_64__
  return r.rip;
#else
  return r.pc;
#endif
}

int main(int words, char **word) {
  cpu = fastpq_cpu();
  if (words < 2 || (words > 2 && ((strcmp(word[1], "time") && strcmp(word[1], "steps")) || (unsigned)atoi(word[2]) > 9)))
    return puts("profile cpu | sizes | names | time N | steps N"), 2;
  if (!strcmp(word[1], "cpu"))
    return printf("%u\n", cpu), 0;
  if (!strcmp(word[1], "sizes"))
    return printf("%zu %zu %zu %zu\n", sizeof kept_ek, sizeof kept_dk, sizeof signer, sizeof verifier), 0;
  for (int i = 0; i < 10 && words == 2; i++)
    puts(names[i]);
  if (words == 2)
    return 0;
  int n = atoi(word[2]), status;
  fastpq_mlkem768_keygen(cpu, ek, dk, zero), fastpq_mlkem768_encaps(cpu, ct, b, ek, zero);
  fastpq_mlkem768_prepare_ek(cpu, &kept_ek, ek), fastpq_mlkem768_prepare_dk(cpu, &kept_dk, dk);
  fastpq_mldsa65_keygen(cpu, pk, sk, zero), fastpq_mldsa65_sign(cpu, sig, sk, zero, 32, 0, 0, zero);
  fastpq_mldsa65_prepare_sk(cpu, &signer, sk), fastpq_mldsa65_prepare_pk(cpu, &verifier, pk);
  if (!strcmp(word[1], "time")) {
    struct sigaction action = {.sa_sigaction = look, .sa_flags = SA_SIGINFO};
    struct itimerspec often = {{0, 101000}, {0, 101000}};
    timer_t timer;
    sigaction(SIGALRM, &action, 0);
    timer_create(CLOCK_MONOTONIC, 0, &timer), timer_settime(timer, 0, &often, 0);
    for (unsigned i = 0; count < SAMPLES; i++)
      call(n, i);
    timer_delete(timer);
    for (int i = 0; i < SAMPLES; i++)
      printf("%lx\n", found[i]);
    return 0;
  }
  unsigned calls = n == 6 || n == 7 ? 16 : 1;
  pid_t child = fork();
  if (!child) {
    call(n, 99);
    ptrace(PTRACE_TRACEME, 0, 0, 0), raise(SIGSTOP);
    for (unsigned i = 0; i < calls; i++)
      call(n, i);
    _exit(0);
  }
  static char seen[1 << 20];
  extern char __executable_start, etext;
  long steps = 0, lines = 0;
  while (waitpid(child, &status, 0), WIFSTOPPED(status)) {
    unsigned long at = place(child) - (unsigned long)&__executable_start;
    if (at < (unsigned long)(&etext - &__executable_start))
      steps++, lines += !seen[at / 64], seen[at / 64] = 1;
    ptrace(PTRACE_SINGLESTEP, child, 0, 0);
  }
  printf("%ld %ld\n", steps / calls, lines);
}
