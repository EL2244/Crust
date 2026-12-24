/* fastp_cpu on processors that the host is not. */
#include "fastp.h"
#include "machine.h"
#include <stdio.h>

#ifdef FASTP_X86
#define __get_cpuid real
#define __get_cpuid_count real_count
#include <cpuid.h>
#undef __get_cpuid
#undef __get_cpuid_count
enum { MULX = bit_BMI | bit_BMI2 | bit_ADX | bit_AVX2, AMD = signature_AMD_ebx, INTEL = signature_INTEL_ebx,
       AVX = bit_OSXSAVE | bit_AVX, FMA = bit_FMA, VBMI2 = bit_AVX512VBMI2, Z = FASTP_MULX | FASTP_AVX2 };
#define T FASTP_TUNED
#define IFMA (bit_AVX512F | bit_AVX512DQ | bit_AVX512BW | bit_AVX512VL | bit_AVX512IFMA)
static struct cpu { unsigned want, top, maker, model, c1, b7, c7, xcr0; } now, cpus[] = {
  {T | 515, 13, INTEL, 0x806c1, AVX | FMA, MULX | IFMA, VBMI2, 0xe7}, /* Tiger Lake */
  {T | 3, 13, INTEL, 0x606a6, AVX | FMA, MULX | IFMA, VBMI2, 0xe7}, /* Ice Lake */
  {T | 579, 13, INTEL, 0x806f8, AVX | FMA, MULX | IFMA, VBMI2, 0x602e7}, /* Sapphire Rapids */
  {T | 8707, 13, INTEL, 0xc06f2, AVX | FMA, MULX | IFMA, VBMI2, 0x602e7}, /* Emerald Rapids */
  {T | 1539, 13, INTEL, 0xa06d1, AVX | FMA, MULX | IFMA, VBMI2, 0x602e7}, /* Granite Rapids */
  {T | 2, 13, INTEL, 0x50657, AVX | FMA, MULX | (IFMA ^ bit_AVX512IFMA), 0, 0xe7}, /* Cascade Lake */
  {2, 13, INTEL, 0x50657, AVX, MULX, 0, 7}, /* the same without FMA */
  {2, 13, INTEL, 0xb00f21, AVX, MULX, 0, 7}, /* the family of Zen 5, but not AMD's */
  {Z, 13, AMD, 0x800f12, AVX | FMA, MULX, 0, 7}, /* Zen */
  {Z, 13, AMD, 0x820f01, AVX | FMA, MULX, 0, 7}, /* its last model */
  {T | Z | FASTP_PAIRS, 13, AMD, 0x830f10, AVX | FMA, MULX, 0, 7}, /* Zen 2 */
  {Z | FASTP_PAIRS, 13, AMD, 0x830f10, AVX, MULX, 0, 7}, /* the same behind a hypervisor that hides FMA */
  {T | Z, 13, AMD, 0xa00f11, AVX | FMA, MULX, 0, 7}, /* Zen 3 */
  {T | Z | 1, 13, AMD, 0xa10f11, AVX | FMA, MULX | IFMA, VBMI2, 0xe7}, /* Zen 4 */
  {T | Z | 129, 13, AMD, 0xb00f21, AVX | FMA, MULX | IFMA, VBMI2, 0xe7}, /* Zen 5 */
  {0, 0, 0, 0, AVX, MULX | IFMA, VBMI2, 0xe7}, /* no leaf 0, 1 or 7 */
  {0, 1, AMD, 0, AVX, MULX | IFMA, VBMI2, 0xe7},
  {0, 7, AMD, 0, AVX, MULX | IFMA, VBMI2, 0xe7},
};
static int __get_cpuid(unsigned leaf, unsigned *a, unsigned *b, unsigned *c, unsigned *d) {
  *a = now.model, *b = leaf ? now.b7 : now.maker, *c = leaf == 7 ? now.c7 : now.c1, *d = 0;
  return leaf < now.top;
}
static int __get_cpuid_count(unsigned leaf, unsigned sub, unsigned *a, unsigned *b, unsigned *c, unsigned *d) {
  return __get_cpuid(leaf, a, b, c, d) && leaf == 7 && sub == 0;
}
#define __asm__ xcr0 = now.xcr0
#define volatile(...)
#include "../c/cpu.c"
#define fastp_cpu macos_cpu
#define fastp_store_bypass macos_store_bypass
#define __APPLE__ 1
#include "../c/cpu.c"
#undef fastp_cpu
#undef fastp_store_bypass
#undef __APPLE__
#define fastp_cpu openbsd_cpu
#define fastp_store_bypass openbsd_store_bypass
#define __OpenBSD__ 1
#include "../c/cpu.c"
#undef fastp_cpu

int main(void) {
  int failed = 0;
  for (size_t i = 0; i < sizeof cpus / sizeof *cpus; i++)
    if (now = cpus[i], fastp_cpu() != now.want) failed = printf("processor %zu: %u\n", i, fastp_cpu());
  if (now = cpus[0], macos_cpu() != FASTP_MULX) failed = printf("macOS: %u\n", macos_cpu());
  if (now.xcr0 = 3, macos_cpu()) failed = printf("macOS without the state of AVX\n");
  for (size_t i = 0; i < sizeof cpus / sizeof *cpus; i++) /* no routines with IFMA */
    if (now = cpus[i], openbsd_cpu() != (now.want & ~(now.want & FASTP_IFMA ? T : 0))) failed = printf("OpenBSD: %zu\n", i);
  for (int i = 0; i < 128; i++) { /* Tiger Lake less one bit */
    unsigned *word = (unsigned *[]){&now.c1, &now.b7, &now.c7, &now.xcr0}[i / 32], bit = 1u << i % 32;
    now = cpus[0], *word &= ~bit;
    unsigned want = bit & (unsigned[]){AVX, MULX, 0, 6}[i / 32] ? 0 : bit & (unsigned[]){0, IFMA, VBMI2, 0xe0}[i / 32] ? 2 : i == 12 ? 515 : T | 515;
    if (fastp_cpu() != want) failed = printf("word %d less %x: %u\n", i / 32, bit, fastp_cpu());
  }
  return failed;
}
#elif defined(__aarch64__) && defined(__linux__)
#include <sys/auxv.h>
#include <sys/prctl.h>
static unsigned long caps, caps2, core;
static int bytes; /* of a vector */
#define getauxval(what) (what == AT_HWCAP ? caps : what == AT_HWCAP2 ? caps2 : 0)
static int control(int what, ...) { return what == PR_SVE_GET_VL ? bytes : -1; }
#define prctl control
#define __asm__(...) midr = core
#include "../c/cpu.c"

int main(void) {
  int failed = 0;
  for (int i = 0; i < 256; i++) { /* each bit alone, and all but it */
    caps = caps2 = -(unsigned long)(i / 128);
    *(i / 64 % 2 ? &caps2 : &caps) ^= 1ul << i % 64;
    unsigned want = FASTP_A64 | (caps & HWCAP_DIT ? FASTP_DIT | FASTP_PAIRS : 0) | (caps & HWCAP_SB ? FASTP_SB : 0) |
                    (caps & HWCAP_SVE && caps2 & HWCAP2_SVE2 ? FASTP_SVE2 : 0);
    if (fastp_cpu() != want) failed = printf("%lx, %lx: %u\n", caps, caps2, fastp_cpu());
  }
  static const struct { unsigned long core; int bytes; unsigned want; } cores[] = {
      {0x4100d400, 32, FASTP_TUNED | FASTP_LANES}, /* Neoverse V1 */
      {0x4100d4f0, 16, FASTP_TUNED | FASTP_LANES}, /* V2 */
      {0x4100d4f0, 16 | 1 << 17, FASTP_TUNED | FASTP_LANES}, /* with PR_SVE_VL_INHERIT */
      {0x4100d4f0, 32, 0}, {0x4100d4f0, -1, 0},
      {0x4100d8e0, 16, FASTP_TUNED}}; /* N3 */
  for (int i = 0; i < 6 * 66; i++) { /* each with one bit flipped, as it is, and where the register cannot be read */
    unsigned long bit = i % 66 < 64 ? 1ul << i % 66 : 0;
    core = cores[i / 66].core ^ bit, bytes = cores[i / 66].bytes, caps = i % 66 < 65 ? HWCAP_CPUID : 0, caps2 = 0;
    if (fastp_cpu() != (FASTP_A64 | (bit & 0xff00fff0 || !caps ? 0 : cores[i / 66].want))) failed = printf("%lx: %u\n", core, fastp_cpu());
  }
  return failed;
}
#elif defined(__aarch64__) && defined(__APPLE__)
#include <string.h>
#include <sys/sysctl.h>
static int dit, sb, sme; /* the answers, or 3 if the name is unknown */
static int answer(const char *name, void *value, size_t *size, void *set, size_t length) {
  int v = !strcmp(name, "hw.optional.arm.FEAT_DIT") ? dit : !strcmp(name, "hw.optional.arm.FEAT_SB") ? sb
      : !strcmp(name, "hw.optional.arm.FEAT_SME") ? sme : 3;
  if (set || length || *size != sizeof v) return -1;
  *(int *)value = v == 3 ? 1 : v;
  return -(v == 3);
}
#define sysctlbyname answer
#include "../c/cpu.c"

int main(void) {
  int failed = 0;
  for (int i = 0; i < 64; i++) {
    dit = i % 4, sb = i / 4 % 4, sme = i / 16;
    if (fastp_cpu() != (FASTP_A64 | (dit == 1 ? FASTP_DIT | FASTP_PAIRS | FASTP_TUNED : 0u) | (sb == 1 ? FASTP_SB : 0u) |
                        (sme == 1 ? FASTP_WIDE : 0u)))
      failed = printf("%d, %d, %d: %u\n", dit, sb, sme, fastp_cpu());
  }
  return failed;
}
#else
int main(void) { return puts("detect_test: SKIPPED on this target") < 0; }
#endif
