/* lib.c behind lines of hexadecimal fields (Drv in impl.py). Inputs have their exact sizes on the heap, so that sanitizers see overruns. */
#define _GNU_SOURCE
#include "lib.c"
#include <stdio.h>
static void hex(const uint8_t *p, uint64_t n) { putchar(' '); if (!n) putchar('-'); for (uint64_t i = 0; i < n; i++) printf("%02x", p[i]); }
int main(void) {
  char *line = 0; size_t cap = 0;
  while (getline(&line, &cap, stdin) > 0) {
    uint8_t *a[4]; uint64_t n[4], k; strtok(line, " \n"); int e = lib_find(strtok(0, " \n"));
    for (int j = 0; j < 4; j++) { const char *s = strtok(0, " \n"); n[j] = strlen(s) / 2; a[j] = malloc(n[j] + !n[j]);
      for (uint64_t i = 0; i < n[j]; i++) a[j][i] = (uint8_t)((s[2 * i] % 16 + 9 * (s[2 * i] > '9')) << 4 | (s[2 * i + 1] % 16 + 9 * (s[2 * i + 1] > '9'))); }
    lib_call(e, a, n);
    for (uint64_t p = 0; p < S.rn; p += 8 + k) { memcpy(&k, S.rev + p, 8); fputs("reveal", stdout); hex(S.rev + p + 8, k); putchar('\n'); }
    if (S.replies != 1) puts("fault");
    fputs("reply", stdout); hex(S.out, S.on); hex(S.sec, S.sn); puts("\nend"); fflush(stdout);
    for (int j = 0; j < 4; j++) free(a[j]);
  }
  free(line);
}
