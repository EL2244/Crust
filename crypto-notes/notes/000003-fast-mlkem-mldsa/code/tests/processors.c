/* Choosing a target on processors other than this one: c/cpu.c is compiled here with simulated feature registers. */
#include <stdio.h>
#include "edge.h"
#include "fastpq.h"
static int bad;
#define EXPECT(name, want) (void)(simulated() == (want) || (bad++, printf("FAIL %s: %u\n", name, simulated())))
#define fastpq_cpu simulated
unsigned simulated(void);

#if defined(FASTPQ_X86)
#include <cpuid.h>
enum { LEAVES, VENDOR, C1, B7, C7, D7, XCR0 };
static unsigned r[7];
static int leaf(unsigned n, unsigned part, unsigned *a, unsigned *b, unsigned *c, unsigned *d) {
  if (n > r[LEAVES])
    return 0;
  *a = n ? 0 : r[LEAVES], *b = n == 0 ? r[VENDOR] : n == 7 && !part ? r[B7] : 0;
  *c = n == 1 ? r[C1] : n == 7 && !part ? r[C7] : 0, *d = n == 7 && !part ? r[D7] : 0;
  return 1;
}
#undef __cpuid
#define __cpuid(n, a, b, c, d) leaf(n, 0, &a, &b, &c, &d)
#define __get_cpuid(n, a, b, c, d) leaf(n, 0, a, b, c, d)
#define __get_cpuid_count leaf
#define __asm__
#define volatile(...) (xcr0 = r[C1] >> 27 & 1 ? r[XCR0] : (bad++, printf("FAIL xgetbv without OSXSAVE\n"), 0), high = 0, (void)high)
#include "cpu.c"

/* A processor with all features, less one. Bit positions are those of the Intel manual, volume 2A, CPUID. */
static const struct { const char *name; int word, bit; unsigned intel, amd; } without[] = {
    {"nothing", D7, 0, FASTPQ_AVX512, FASTPQ_ZEN},           {"AVX512-FP16", D7, 23, FASTPQ_AVX512Y, FASTPQ_ZEN},
    {"VBMI", C7, 1, FASTPQ_AVX512Y, FASTPQ_AVX512Y},         {"VBMI2", C7, 6, FASTPQ_AVX512Y, FASTPQ_AVX512Y},
    {"VNNI", C7, 11, FASTPQ_AVX512Y, FASTPQ_AVX512Y},        {"AVX512F", B7, 16, FASTPQ_AVX2, FASTPQ_AVX2},
    {"AVX512DQ", B7, 17, FASTPQ_AVX2, FASTPQ_AVX2},          {"AVX512BW", B7, 30, FASTPQ_AVX2, FASTPQ_AVX2},
    {"AVX512VL", B7, 31, FASTPQ_AVX2, FASTPQ_AVX2},          {"mask state", XCR0, 5, FASTPQ_AVX2, FASTPQ_AVX2},
    {"upper ZMM state", XCR0, 6, FASTPQ_AVX2, FASTPQ_AVX2},  {"high ZMM state", XCR0, 7, FASTPQ_AVX2, FASTPQ_AVX2},
    {"AVX2", B7, 5, FASTPQ_PORTABLE, FASTPQ_PORTABLE},       {"BMI1", B7, 3, FASTPQ_PORTABLE, FASTPQ_PORTABLE},
    {"BMI2", B7, 8, FASTPQ_PORTABLE, FASTPQ_PORTABLE},       {"POPCNT", C1, 23, FASTPQ_PORTABLE, FASTPQ_PORTABLE},
    {"OSXSAVE", C1, 27, FASTPQ_PORTABLE, FASTPQ_PORTABLE},   {"AVX", C1, 28, FASTPQ_PORTABLE, FASTPQ_PORTABLE},
    {"SSE state", XCR0, 1, FASTPQ_PORTABLE, FASTPQ_PORTABLE}, {"AVX state", XCR0, 2, FASTPQ_PORTABLE, FASTPQ_PORTABLE}};
enum { CASES = sizeof without / sizeof *without };

int main(void) {
  for (int only = 0; only < 2; only++) /* all other bits set, or only the listed ones */
    for (int amd = 0; amd < 2; amd++) {
      for (int i = 0; i < CASES; i++) {
        for (int w = C1; w <= XCR0; w++)
          r[w] = only ? 0 : ~0u;
        for (int j = 1; j < CASES; j++)
          r[without[j].word] |= 1u << without[j].bit;
        r[LEAVES] = 13, r[VENDOR] = amd ? 0x68747541 : 0x756e6547; /* "Auth", "Genu" */
        r[without[i].word] &= ~(1u << without[i].bit);
        EXPECT(without[i].name, amd ? without[i].amd : without[i].intel);
      }
      r[XCR0] = ~0u;
      for (r[LEAVES] = 0; r[LEAVES] < 7; r[LEAVES]++)
        EXPECT("leaf 7", FASTPQ_PORTABLE);
    }
  printf("%d failures\n", bad);
  return bad != 0;
}
#elif defined(FASTPQ_ARM) && defined(__linux__)
#include <sys/auxv.h>
static unsigned long features, model;
#define getauxval(what) (what == AT_HWCAP ? features : 0)
#define __asm__
#define volatile(...) (midr = features >> 11 & 1 ? model : (bad++, printf("FAIL MIDR_EL1 read without HWCAP_CPUID\n"), 0))
#include "cpu.c"
#undef __asm__
#undef volatile

/* The entry code of c/api.c, with its routines replaced by numbers; the barrier SB is absent from cores that lack its flag. */
#include "api.h"
#undef FUNCTIONS
#define FUNCTIONS(X)
#define fastpq_edge_enter_dit() 1
#define fastpq_edge_enter_dit_sb() 2
#define fastpq_edge_wipe_portable unused_wipe
#define fastpq_edge_clear_portable unused_clear
void unused_wipe(void *, size_t), unused_clear(size_t);
#pragma GCC diagnostic ignored "-Wunused-function"
#include "api.c"

/* Bits of AT_HWCAP in Linux: 11 CPUID, 17 SHA3, 24 DIT, 29 SB. */
static const struct { const char *name; unsigned long midr; unsigned target; } cores[] = {
    {"Neoverse V1", 0x411fd401, FASTPQ_SHA3}, {"Neoverse V2", 0x410fd4f1, FASTPQ_V2},    {"Neoverse V2 r15p15", 0x41ffd4ff, FASTPQ_V2},
    {"Apple M2", 0x611f0320, FASTPQ_APPLE},   {"Apple, no part", 0x61000000, FASTPQ_APPLE}};

int main(void) {
  for (unsigned long rest = 0; rest < 2; rest++) /* no other bit set, or all of them */
    for (unsigned m = 0; m < 16; m++) {
      unsigned cpuid = m & 1, sha3 = m >> 1 & 1, dit = m >> 2 & 1, sb = m >> 3, flags = dit * FASTPQ_DIT | sb * FASTPQ_SB;
      features = (-rest & ~0x21020800ul) | cpuid << 11 | sha3 << 17 | dit << 24 | sb << 29;
      if (arm_enter(flags | FASTPQ_NEON) != dit * (1 + sb))
        bad++, printf("FAIL the entry code for flags %x\n", flags);
      for (size_t i = 0; i < sizeof cores / sizeof *cores; i++)
        model = cores[i].midr, EXPECT(cores[i].name, flags | (!sha3 ? FASTPQ_NEON : cpuid ? cores[i].target : FASTPQ_SHA3));
      for (int bit = 4; bit < 32; bit++) /* another part or another implementer; the fields between are ignored */
        model = 0x410fd4f0ul ^ 1ul << bit,
        EXPECT("one bit from V2", flags | (!sha3 ? FASTPQ_NEON : !cpuid ? FASTPQ_SHA3 : bit == 29 ? FASTPQ_APPLE : bit / 8 == 2 ? FASTPQ_V2 : FASTPQ_SHA3));
      for (int bit = 24; bit < 32; bit++)
        model = 0x611f0320ul ^ 1ul << bit, EXPECT("one bit from Apple", flags | (!sha3 ? FASTPQ_NEON : FASTPQ_SHA3));
    }
  printf("%d failures\n", bad);
  return bad != 0;
}
#else
int main(void) { return printf("no simulation for this platform\n"), bad; }
#endif
