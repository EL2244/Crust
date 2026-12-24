/* What the processor offers. A library that has its own detection passes that answer to fastp_init. */
#include "fastp.h"
#include "machine.h"

#if defined(__aarch64__) && defined(__linux__)
#include <sys/auxv.h>
#include <sys/prctl.h>
/* DIT stands in for a fast scalar multiplier, which FASTP_PAIRS wants: measured on Neoverse N1, V1, V2 and N3. SVE2 was
 * measured on V2 and N3, and is taken wherever it is offered. Some kernels report it for SME alone, without SVE. The
 * bits are HWCAP_DIT, HWCAP_SB, HWCAP_SVE and HWCAP2_SVE2. */
unsigned fastp_cpu(void) {
  unsigned long hw = getauxval(AT_HWCAP), midr = 0;
  if (hw >> 11 & 1) __asm__("mrs %0, midr_el1" : "=r"(midr)); /* HWCAP_CPUID */
  midr &= 0xff00fff0;
  int v2 = midr == 0x4100d4f0 && (prctl(PR_SVE_GET_VL, 0l, 0l, 0l, 0l) & 65535) == 16, n3 = midr == 0x4100d8e0;
  int v1 = midr == 0x4100d400;
  return (v1 | v2 | n3) * FASTP_TUNED | (v1 | v2) * FASTP_LANES | FASTP_A64
      | (hw >> 24 & 1) * (FASTP_DIT | FASTP_PAIRS) | (hw >> 29 & 1) * FASTP_SB
      | (hw >> 22 & getauxval(AT_HWCAP2) >> 1 & 1) * FASTP_SVE2;
}
#elif defined(__aarch64__) && defined(__APPLE__)
#include <sys/sysctl.h>
static unsigned has(const char *name) {
  int v = 0;
  size_t n = sizeof v;
  return sysctlbyname(name, &v, &n, 0, 0) == 0 && v == 1;
}
unsigned fastp_cpu(void) {
  return FASTP_A64 | has("hw.optional.arm.FEAT_DIT") * (FASTP_DIT | FASTP_PAIRS | FASTP_TUNED)
      | has("hw.optional.arm.FEAT_SME") * FASTP_WIDE /* from M4 on */
      | has("hw.optional.arm.FEAT_SB") * FASTP_SB;
}
#elif defined(FASTP_X86) && !defined(__NetBSD__) /* whose signals spoil the AVX registers: go.dev/issue/80285 */
#include <cpuid.h>

unsigned fastp_cpu(void) {
  unsigned a, b, c, d, model, xcr0, amd = __get_cpuid(0, &a, &b, &c, &d) && b == signature_AMD_ebx;
  if (!__get_cpuid(1, &model, &b, &c, &d) || !(c & bit_OSXSAVE) || !(c & bit_AVX)) return 0;
  unsigned fma = c & bit_FMA;
  if (!__get_cpuid_count(7, 0, &a, &b, &c, &d)) return 0;
  __asm__ volatile("xgetbv" : "=a"(xcr0), "=d"(d) : "c"(0));
#ifdef __APPLE__
  xcr0 &= 7; /* no AVX-512: some releases lose the mask registers at a signal, go.dev/issue/49233 */
#endif
  const unsigned mulx = bit_BMI | bit_BMI2 | bit_ADX | bit_AVX2;
  const unsigned ifma = bit_AVX512F | bit_AVX512DQ | bit_AVX512BW | bit_AVX512VL | bit_AVX512IFMA;
  if ((xcr0 & 6) != 6 || (b & mulx) != mulx) return 0;
  unsigned cpu = FASTP_MULX;
  if ((xcr0 & 0xe6) == 0xe6 && (b & ifma) == ifma && c & bit_AVX512VBMI2) cpu |= FASTP_IFMA | FASTP_TUNED;
  if (!amd && cpu & FASTP_IFMA && model >> 4 != 0x606a) cpu |= FASTP_SPACED; /* on Ice Lake it does not help */
  if (amd) cpu |= FASTP_AVX2;
  if (amd && model >> 20 >= 11) cpu |= FASTP_WIDE;              /* family 26 and up */
  if (amd && model >> 16 >= 0x83) cpu |= FASTP_TUNED;           /* Zen 2 and up */
  if (amd && model >> 16 >= 0x83 && model >> 20 == 8) cpu |= FASTP_PAIRS; /* Zen 2 */
  if (model >> 4 == 0x5065) cpu |= FASTP_TUNED;                 /* Skylake and Cascade Lake servers */
  if (model >> 4 == 0x806f) cpu |= FASTP_PACED;                 /* Sapphire Rapids */
  if (model >> 4 == 0xc06f) cpu |= FASTP_MIXED;                 /* Emerald Rapids */
  if (model >> 4 == 0xa06d) cpu |= FASTP_SHORT;                 /* Granite Rapids */
#ifdef __OpenBSD__
  if (cpu & FASTP_IFMA) fma = 0; /* BASE may load its own text, which is execute-only there */
#endif
  return cpu & ~(!fma * FASTP_TUNED);
}
#else
unsigned fastp_cpu(void) { return 0; }
#endif

#ifdef __linux__
#include <sys/prctl.h>
/* PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, and PR_SPEC_ENABLE or PR_SPEC_DISABLE, which older headers lack. */
int fastp_store_bypass(int allowed) { return prctl(53, 0ul, allowed ? 2ul : 4ul, 0ul, 0ul) != 0; }
#else
int fastp_store_bypass(int allowed) {
  (void)allowed;
  return 1;
}
#endif
