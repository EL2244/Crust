/* Key generation and signing on different seeds (Linux, not under an emulator).
 * secrets trace: they run the same instructions, single-stepped; addresses are not compared.
 * secrets stack: they leave the same bytes on their stack.
 * secrets taint CPU, under valgrind: no branch or address depends on the seed. */
#include <schnorr.h>
#include <elf.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>
#if __has_include(<valgrind/memcheck.h>)
#include <valgrind/memcheck.h>
#endif

static schnorr s;
static fastp_work w;
static schnorr_key key;
static uint8_t seed[66], sig[133], msg[200];
static size_t len = 32;

static void calls(void) {
  schnorr_keygen(&s, &w, &key, seed);
  schnorr_sign(&s, &w, sig, &key, msg, 5, msg, len);
}

static uint64_t mix(uint64_t hash, uint64_t x) { return (hash ^ x) * 0x9e3779b97f4a7c15 + 1; }

/* trace returns a hash of the places of all instructions. */
static uint64_t trace(void) {
#ifdef __x86_64__
  enum { PC = 16 }; /* in struct user_regs_struct */
#else
  enum { PC = 32 };
#endif
  pid_t child = fork();
  if (!child) ptrace(PTRACE_TRACEME, 0, 0, 0), raise(SIGSTOP), calls(), _exit(0);
  uint64_t hash = 0, r[40];
  int status;
  while (waitpid(child, &status, 0) == child && WIFSTOPPED(status)) {
    ptrace(PTRACE_GETREGSET, child, NT_PRSTATUS, &(struct iovec){r, sizeof r});
    hash = mix(hash, r[PC]);
    int signal = WSTOPSIG(status);
    ptrace(PTRACE_SINGLESTEP, child, 0, signal == SIGTRAP || signal == SIGSTOP ? 0 : signal);
  }
  if (!WIFEXITED(status)) exit(2);
  return hash;
}

/* stack returns a hash of what the calls leave on a stack of their own. */
static uint64_t stack(void) {
  static uint64_t words[32768];
  static ucontext_t here, there;
  memset(words, 0x55, sizeof words);
  if (!there.uc_link) getcontext(&there); /* once, so that the calls begin with the same registers */
  there.uc_stack.ss_sp = words, there.uc_stack.ss_size = sizeof words, there.uc_link = &here;
  makecontext(&there, calls, 0);
  swapcontext(&here, &there);
  uint64_t hash = 0;
  for (size_t i = 0; i < sizeof words / 8; i++) hash = mix(hash, words[i]);
  return hash;
}

int main(int argc, char **argv) {
  const char *what = argc > 1 ? argv[1] : "";
  if (!strcmp(what, "taint")) {
#ifdef VALGRIND_MAKE_MEM_UNDEFINED
    unsigned char marks[133];
    schnorr_init(&s, &w, (unsigned)atoi(argv[2]));
    VALGRIND_MAKE_MEM_UNDEFINED(seed, sizeof seed);
    unsigned before = VALGRIND_COUNT_ERRORS;
    calls();
    if (VALGRIND_COUNT_ERRORS != before) return 1;
    if (VALGRIND_GET_VBITS(sig, marks, sizeof marks) != 1 || marks[2 * s.size] != 255) return 2; /* the seed reaches s */
    return printf("%s: ok\n", what), 0;
#else
    return puts("needs the headers of valgrind"), 2;
#endif
  }
  uint64_t (*look)(void) = !strcmp(what, "trace") ? trace : stack;
  for (int portable = 0; portable < (look == trace ? 1 : 2); portable++) {
    schnorr_init(&s, &w, fastp_cpu() & (portable ? FASTP_DIT | FASTP_SB : -1u));
    calls(), stack(); /* these bind the calls of the C library */
    uint64_t first = look();
    for (int i = 0; i < (look == trace ? 2 : 20); i++) {
      for (int j = 0; j < 66; j++) seed[j] = (uint8_t)rand();
      if (look() != first) return printf("%s: seed %d differs\n", what, i), 1;
    }
  }
  printf("%s: ok\n", what);
  return 0;
}
