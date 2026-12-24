/* The values of cpu that the tests try: those of the processors that fastp_cpu knows, as far as this one can run them. */
#include "fastp.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { CHOICES = 32 };

/* What the build leaves out. */
static const char gone[] = ""
#ifdef FASTP_NO_IFMA
    "ifma "
#endif
#ifdef FASTP_NO_AVX2
    "avx2 "
#endif
#ifdef FASTP_NO_MULX
    "mulx "
#endif
#if defined(FASTP_NO_ASM384) || defined(FASTP_NO_ASM521)
    "ifma avx2 mulx "
#endif
#ifdef FASTP_NO_SVE
    "sve "
#endif
#ifdef FASTP_NO_ASM
    "ifma avx2 mulx neon words sve "
#endif
    ;

/* choices writes them to list, the portable code first, and returns their number. It names what the processor lacks,
 * and stops unless each name of FASTP_REQUIRE in the environment is known, built and offered. */
static int choices(unsigned *list) {
  enum { INTEL = FASTP_MULX | FASTP_IFMA | FASTP_SPACED, AMD = FASTP_MULX | FASTP_AVX2, ARM = FASTP_A64 | FASTP_DIT };
  static const struct {
    const char *name;
    unsigned needs, cpu;
  } known[] = {
#ifdef __x86_64__
      {"mulx", FASTP_MULX, FASTP_MULX},
      {"avx2", FASTP_MULX, AMD},
      {"ifma", FASTP_IFMA, INTEL},
      {"ifma", FASTP_IFMA, INTEL | FASTP_PACED},
      {"ifma", FASTP_IFMA, INTEL | FASTP_SHORT},
      {"ifma", FASTP_IFMA, INTEL | FASTP_MIXED},
      {"ifma", FASTP_IFMA, INTEL | FASTP_NARROW},
      {"ifma", FASTP_IFMA, AMD | FASTP_IFMA},
      {"ifma", FASTP_IFMA, AMD | FASTP_IFMA | FASTP_WIDE},
      {"ifma", FASTP_IFMA, INTEL | FASTP_TUNED | FASTP_PACED},
      {"ifma", FASTP_IFMA, INTEL | FASTP_TUNED | FASTP_MIXED},
      {"ifma", FASTP_IFMA, INTEL | FASTP_TUNED | FASTP_SHORT},
      {"ifma", FASTP_IFMA, AMD | FASTP_IFMA | FASTP_TUNED},
      {"ifma", FASTP_IFMA, AMD | FASTP_IFMA | FASTP_WIDE | FASTP_TUNED},
      {"mulx", FASTP_MULX, FASTP_MULX | FASTP_TUNED},
      {"mulx", FASTP_MULX, FASTP_MULX | FASTP_TUNED | FASTP_SPACED},
      {"mulx", FASTP_MULX, FASTP_TUNED},
      {"ifma", FASTP_IFMA, INTEL | FASTP_TUNED | FASTP_NARROW},
      {"avx2", FASTP_MULX, AMD | FASTP_TUNED},
      {"avx2", FASTP_MULX, AMD | FASTP_TUNED | FASTP_PAIRS},
      {"ifma", FASTP_IFMA, INTEL | FASTP_TUNED},
#elif defined(__aarch64__)
      {"dit", FASTP_DIT, FASTP_DIT},
      {"sb", FASTP_DIT | FASTP_SB, FASTP_DIT | FASTP_SB},
      {"neon", FASTP_A64, FASTP_A64},
      {"neon", FASTP_A64, FASTP_A64 | FASTP_TUNED},
      {"neon", FASTP_A64, FASTP_TUNED},
      {"words", ARM, ARM | FASTP_PAIRS},
      {"sb", ARM | FASTP_SB, ARM | FASTP_SB | FASTP_PAIRS},
      {"sve", ARM | FASTP_SB | FASTP_SVE2, ARM | FASTP_SB | FASTP_PAIRS | FASTP_SVE2},
      {"sb", ARM | FASTP_SB, ARM | FASTP_SB | FASTP_PAIRS | FASTP_TUNED},
      {"words", ARM, ARM | FASTP_PAIRS | FASTP_TUNED | FASTP_WIDE},
      {"sve", ARM | FASTP_SB | FASTP_SVE2, ARM | FASTP_SB | FASTP_PAIRS | FASTP_SVE2 | FASTP_TUNED},
      {"words", ARM, ARM | FASTP_PAIRS | FASTP_TUNED | FASTP_LANES},
      {"lanes", FASTP_LANES | FASTP_SVE2, ARM | FASTP_SB | FASTP_PAIRS | FASTP_SVE2 | FASTP_TUNED | FASTP_LANES},
#endif
      {"all", 0, 0}}; /* what fastp_cpu gives */
  enum { KNOWN = sizeof known / sizeof *known };
  unsigned all = fastp_cpu();
  int n = 0;
  list[n++] = 0;
  for (size_t i = 0; i < KNOWN; i++) {
    unsigned cpu = known[i].needs ? known[i].cpu : all;
    int seen = 0;
    for (int j = 0; j < n; j++) seen |= list[j] == cpu;
    if ((all & known[i].needs) == known[i].needs) {
      if (!seen) list[n++] = cpu;
      continue;
    }
    printf("cpu %u: SKIPPED, this processor lacks %s\n", cpu, known[i].name);
  }
  char name[16];
  int length;
  for (const char *r = getenv("FASTP_REQUIRE"); r && sscanf(r += strspn(r, ","), "%15[^,]%n", name, &length) == 1; r += length) {
    int runs = 0, lacks = strstr(gone, name) != 0;
    for (size_t i = 0; i < KNOWN; i++)
      if (!strcmp(name, known[i].name)) (all & known[i].needs) == known[i].needs ? runs++ : lacks++;
    if (!runs || lacks) printf("%s is required, and does not run\n", name), exit(1);
  }
  return n;
}
