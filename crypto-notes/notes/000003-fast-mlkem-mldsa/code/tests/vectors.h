/* Parsing of test vectors (format in vectors/README.md), and the targets that this processor supports. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "fastpq.h"

typedef struct { char *text; uint8_t *b; size_t n; } field;

/* Splits a line. Fields are also decoded from hexadecimal, each into an allocation of its exact size. */
static int split(char *line, field *f) {
  int n = 0;
  for (char *p = strtok(line, " \n"); p; p = strtok(0, " \n"), n++) {
    f[n].text = p, f[n].n = *p == '-' ? 0 : strlen(p) / 2, f[n].b = malloc(f[n].n + !f[n].n);
    for (size_t i = 0; i < f[n].n; i++) {
      unsigned x = 0;
      sscanf(p + 2 * i, "%2x", &x);
      f[n].b[i] = (uint8_t)x;
    }
  }
  return n;
}

static int targets(unsigned *cpu) {
  unsigned best = fastpq_cpu(), n = 0;
  cpu[n++] = FASTPQ_PORTABLE;
#ifdef FASTPQ_ALL_WIDTHS
  cpu[n++] = 102, cpu[n++] = 103, cpu[n++] = 104, cpu[n++] = 108;
#endif
  unsigned t = best & 255, wide = t == FASTPQ_AVX512 || t == FASTPQ_ZEN;
#ifdef __x86_64__ /* Ice Lake supports the 512-bit targets, which fastpq_cpu does not select */
  wide |= t == FASTPQ_AVX512Y && __builtin_cpu_supports("avx512vbmi2") && __builtin_cpu_supports("avx512vnni");
#endif
  unsigned first = t >= FASTPQ_NEON && !wide ? FASTPQ_NEON : FASTPQ_AVX2, sha3 = t >= FASTPQ_SHA3 && !wide, last = sha3 ? FASTPQ_APPLE : wide ? FASTPQ_AVX512 : t;
  if (wide)
    cpu[n++] = FASTPQ_ZEN;
  if (sha3)
    cpu[n++] = FASTPQ_V2 | (best & ~255u);
  for (unsigned c = first; t && c <= last; c++)
    cpu[n++] = c | (best & ~255u);
  const char *only = getenv("ONLY"); /* a list of targets, such as 0,3 */
  unsigned kept = 0;
  for (unsigned i = 0; i < n; i++)
    for (const char *p = only; p; p = strchr(p, ',') ? strchr(p, ',') + 1 : 0)
      if ((unsigned)atoi(p) == (cpu[i] & 255)) {
        cpu[kept++] = cpu[i];
        break;
      }
  return (int)(only ? kept : n);
}

/* Calls each(cpu, fields, count) for all lines of the files and all targets; each returns 1 for a pass, 0 for a failure. */
static int run_files(const char *directory, const char *const *names, int (*each)(unsigned, field *, int)) {
  static char line[1 << 20];
  unsigned cpu[16];
  long cases = 0, bad = 0;
  int count = targets(cpu);
  for (; *names; names++) {
    snprintf(line, sizeof line, "%s/%s", directory, *names);
    FILE *file = fopen(line, "r");
    if (!file)
      return printf("no file %s\n", line), 1;
    for (long at = 1; fgets(line, sizeof line, file); at++) {
      field f[16];
      int n = split(line, f);
      for (int i = 0; i < count; i++, cases++)
        if (!each(cpu[i], f, n) && bad++ < 20)
          printf("FAIL %s:%ld cpu %u\n", *names, at, cpu[i]);
      while (n)
        free(f[--n].b);
    }
    fclose(file);
  }
  printf("%ld cases on %d targets, %ld failures\n", cases, count, bad);
  return bad != 0;
}
