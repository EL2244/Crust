/* dump NAME BITS [CPU] writes a curve as a constant in C, for this processor or for CPU. Run it for the target (an
 * emulator will do, except for IFMA), built from the same files with the same switches as the program that takes the
 * constant. */
#include "fastp.h"
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
  static fastp_curve c;
  static fastp_work w;
  size_t n = sizeof c.opaque / 8;
  unsigned cpu = argc == 4 ? (unsigned)strtoul(argv[3], 0, 0) : fastp_cpu();
  if (argc < 3 || argc > 4 || fastp_init(&c, &w, atoi(argv[2]), cpu)) return 1;
  while (!c.opaque[n - 1]) n--;
  printf("#include \"fastp.h\"\n__attribute__((aligned(64))) const fastp_curve %s = {{", argv[1]);
  for (size_t i = 0; i < n; i++) printf("%s0x%llx,", i % 6 ? "" : "\n", (unsigned long long)c.opaque[i]);
  printf("\n}};\nconst unsigned %s_cpu = %u;\n", argv[1], cpu);
  return 0;
}
