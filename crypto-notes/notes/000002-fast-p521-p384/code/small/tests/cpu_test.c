/* cpu_test WANT: fastp_cpu gives WANT, under an emulator of a known core. Without it, fastp_cpu agrees with the
 * compiler's run-time library (x86-64), or with the instructions that fault (AArch64). */
#include "fastp.h"
#ifdef __x86_64__
#include <cpuid.h>
#endif
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef __linux__
#include <sys/prctl.h>

/* Where the kernel leaves the choice to the thread, it reports what fastp_store_bypass has set. Else the call fails. */
static int bypass_follows(void) {
  int state = prctl(PR_GET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, 0, 0, 0);
  if (state < 0 || !(state & PR_SPEC_PRCTL)) return puts("store bypass: SKIPPED, the kernel decides") >= 0 && fastp_store_bypass(0);
  for (int allowed = 0; allowed < 3; allowed++) {
    int want = PR_SPEC_PRCTL | (allowed ? PR_SPEC_ENABLE : PR_SPEC_DISABLE);
    if (fastp_store_bypass(allowed) || prctl(PR_GET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, 0, 0, 0) != want) return 0;
  }
  return !prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, PR_SPEC_FORCE_DISABLE, 0, 0) && fastp_store_bypass(1);
}
#else
static int bypass_follows(void) { return fastp_store_bypass(0); }
#endif

static sigjmp_buf back;
static void on_fault(int signal) { siglongjmp(back, signal); }

int main(int argc, char **argv) {
  unsigned got = fastp_cpu(), want = got;
  signal(SIGILL, on_fault);
#if defined(__x86_64__) && !defined(FASTP_NO_ASM)
#define HAS __builtin_cpu_supports
  unsigned a, b = 0, c, d;
  __get_cpuid_count(7, 0, &a, &b, &c, &d); /* clang 18 has no name for ADX */
  int mulx = HAS("bmi") && HAS("bmi2") && b & bit_ADX && HAS("avx2");
  int ifma = HAS("avx512vbmi2") && HAS("avx512f") && HAS("avx512dq") && HAS("avx512bw") && HAS("avx512vl") && HAS("avx512ifma");
  want = mulx * (FASTP_MULX | ifma * (FASTP_IFMA | FASTP_TUNED) | !!__builtin_cpu_is("amd") * FASTP_AVX2 | (got & (FASTP_TUNED | FASTP_PAIRS | FASTP_PACED | FASTP_WIDE | FASTP_SPACED | FASTP_SHORT | FASTP_MIXED)));
#elif defined(__aarch64__) && (defined(__linux__) || defined(__APPLE__))
  volatile unsigned runs = FASTP_A64;
  if (!sigsetjmp(back, 1)) { __asm__ volatile("mrs x9, s3_3_c4_c2_5" ::: "x9"); runs |= FASTP_DIT | FASTP_PAIRS; }
  if (!sigsetjmp(back, 1)) { __asm__ volatile(".inst 0xd50330ff"); runs |= FASTP_SB; }
  if (!sigsetjmp(back, 1)) { __asm__ volatile(".inst 0x04e07400" ::: "v0"); runs |= FASTP_SVE2; } /* sqrdmulh z0.d */
  want = runs | (got & (FASTP_TUNED | FASTP_LANES | FASTP_WIDE));
#endif
  (void)back;
  if (argc > 1) want = (unsigned)atoi(argv[1]);
  printf("cpu %u, want %u\n", got, want);
  if (!bypass_follows()) return puts("store bypass does not follow"), 1;
  return got != want;
}
