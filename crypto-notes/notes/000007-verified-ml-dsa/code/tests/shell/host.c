/* The shell under a filter that refuses a system call, and beside a thread whose calls of setuid signal all threads.
   For keygen, hedged and deterministic signing and verify: + a result, - an error with spoilt outputs, a the process aborted. */
#define _GNU_SOURCE
#include "ml_dsa.h"
#include <errno.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
static uint8_t pk[MLDSA65_PK], sk[MLDSA65_SK], s[MLDSA65_SIG];
static int same(const uint8_t *p, size_t n, int v) { return p[0] == v && !memcmp(p, p + 1, n - 1); }
static int call(int k) {
  if (k == 0) return mldsa65_keygen(pk, sk, 0) ? same(pk, sizeof pk, 0x55) && same(sk, sizeof sk, 0) ? 1 : 2 : 0;
  if (k == 3) return !!mldsa65_verify(s, sizeof s, pk, 9, 0, 0, pk);
  return mldsa65_sign(s, pk, 9, 0, 0, sk, k - 1) ? same(s, sizeof s, 0) ? 1 : 2 : 0; }
static void *refused(void *x) { int n = ((int *)x)[0];
  struct sock_filter f[] = {BPF_STMT(BPF_LD | BPF_W | BPF_ABS, 0), BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, n, 0, 1),
                            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM), BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)};
  struct sock_fprog p = {4, f};
  _exit(prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) || prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &p) ? 3 : call(((int *)x)[1])); }
static volatile long turns;
static void *churn(void *x) { for (;;) turns += !setuid(getuid()); return x; }

int main(void) {
  static const struct { int n; const char *name, *want; } row[] = {{SYS_rt_sigprocmask, "rt_sigprocmask", "----"}, {SYS_getrandom, "getrandom", "aa++"},
    {SYS_sched_getaffinity, "sched_getaffinity", "++++"}, {SYS_sigaltstack, "sigaltstack", "++++"}};
  int bad = call(0) || call(1); pthread_t t; setrlimit(RLIMIT_CORE, &(struct rlimit){0, 0});
  for (int i = 0; i < 4; i++) { char got[5] = "";
    for (int k = 0; k < 4; k++) { int st, x[2] = {row[i].n, k}; pid_t c = fork();
      if (!c) { pthread_create(&t, 0, refused, x); pause(); }
      waitpid(c, &st, 0); got[k] = WIFEXITED(st) ? "+-??"[WEXITSTATUS(st) & 3] : WTERMSIG(st) == SIGABRT ? 'a' : '?'; }
    if (strcmp(got, row[i].want)) { bad = 1; printf("without %s: %s\n", row[i].name, got); } }
  alarm(60); bad |= pthread_create(&t, 0, churn, 0);
  for (int i = 0; i < 400 || turns < 100; i++) bad |= call(i % 4);
  puts(bad ? "host: FAILED" : "host: four refused system calls, calls beside setuid, passed"); return bad;
}
