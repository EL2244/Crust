/* Signing runs the same instructions whatever the secrets, in C and in the assembly, which valgrind does not always run
 * (Linux, not under an emulator). Addresses are not compared. It takes minutes. */
#include "choices.h"
#include <elf.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>

#ifdef __x86_64__
enum { PC = 16, SP = 19 }; /* in struct user_regs_struct */
#else
enum { PC = 32, SP = 31 };
#endif
static fastp_curve c;
static fastp_work w;
static uint8_t d[66], k[66], digest[64], out[132];

/* trace returns a hash of the places of all instructions of a call. */
static uint64_t trace(size_t length, int refused) {
  pid_t child = fork();
  if (!child) {
    ptrace(PTRACE_TRACEME, 0, 0, 0);
    raise(SIGSTOP);
    _exit(fastp_sign(&c, &w, out, d, k, digest, length));
  }
  uint64_t hash = 0, r[40];
  int status;
  while (waitpid(child, &status, 0) == child && WIFSTOPPED(status)) {
    ptrace(PTRACE_GETREGSET, child, NT_PRSTATUS, &(struct iovec){r, sizeof r});
    hash = (hash ^ r[PC]) * 0x9e3779b97f4a7c15 + r[SP];
    int signal = WSTOPSIG(status); /* a fault is handed on, or it would repeat for ever */
    ptrace(PTRACE_SINGLESTEP, child, 0, signal == SIGTRAP || signal == SIGSTOP ? 0 : signal);
  }
  if (!WIFEXITED(status) || WEXITSTATUS(status) != refused) {
    puts("the call does not end as it should");
    exit(1);
  }
  return hash;
}

int main(void) {
  unsigned cpu[CHOICES];
  int count = choices(cpu);
  for (int bits = 384; bits <= 521; bits += 137)
    for (int i = 0; i < count; i++) {
      uint64_t first = 0;
      fastp_init(&c, &w, bits, cpu[i]);
      for (int input = 0; input < 3; input++) { /* random; 1; out of range */
        for (int j = 0; j < 66; j++)
          d[j] = k[j] = digest[j % 64] = input == 0   ? (uint8_t)(j ? rand() : 0)
                                         : input == 1 ? j == (bits - 1) / 8
                                                      : 255;
        uint64_t hash = trace(64, input == 2);
        if (input && hash != first)
          return printf("P-%d, cpu %u: input %d takes other steps\n", bits, cpu[i], input);
        first = hash;
      }
      if (trace(33, 1) == first) return printf("the control, a shorter digest, takes the same steps\n");
      printf("P-%d, cpu %u: ok\n", bits, cpu[i]), fflush(stdout);
    }
  return 0;
}
