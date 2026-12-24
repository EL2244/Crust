/* Driver for printed C through its table of procedures (prog_procs.c). Build: cc -I GEN procs.c
   In: call ENTRY ARRAYS, or proc NAME NUMBERS ARRAYS, in hex, - for an empty array. Out: lines commit, reveal, reply, out, fault or bad, then end. */
#define _GNU_SOURCE
#include "prog_procs.c"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static void hex(const uint8_t *p, uint64_t n) {
  putchar(' '); if (!n) putchar('-');
  for (uint64_t i = 0; i < n; i++) printf("%02x", p[i]);
}
static int on_commit(void *c, uint8_t *p, uint64_t n, const uint8_t *s, uint64_t m) { (void)c; fputs("commit", stdout); hex(p, n); hex(s, m); putchar('\n'); return 1; }
static void on_reveal(void *c, uint8_t *p, uint64_t n) { (void)c; fputs("reveal", stdout); hex(p, n); puts(n == 1 ? "00000000000000" : ""); }
static void on_reveal32(void *c, uint32_t *p, uint64_t n) {
  int k = 1; (void)c; fputs(n ? "reveal " : "reveal -", stdout);
  for (uint64_t i = 0; i < n; i++) if (p[i] > 255 || n == 1) k = 4;
  for (uint64_t i = 0; i < n; i++) for (int j = 0; j < k; j++) printf("%02x", p[i] >> 8 * j & 255);
  puts(n == 1 ? "00000000" : "");
}
static void on_reply(void *c, const uint8_t *o, uint64_t n, const uint8_t *s, uint64_t m) { (void)c; fputs("reply", stdout); hex(o, n); hex(s, m); putchar('\n'); }
int main(void) {
  const prog_io io = {0, on_commit, on_reveal, on_reply, on_reveal32}; char *line = 0, *f[80]; size_t cap = 0;
  prog_work *work = malloc(sizeof *work);
  while (getline(&line, &cap, stdin) > 0) {
    int k = 0, ok = 0; for (char *t = strtok(line, " \n"); t && k < 80; t = strtok(0, " \n")) f[k++] = t;
    for (const prog_proc *p = prog_procs; k >= 2 && p->name; p++)
      if (!strcmp(p->name, f[1]) && !strcmp(f[0], p->entry ? "call" : "proc") && k == 2 + p->nargs + p->narrs) {
        uint64_t v[40], n[40]; void *a[40]; ok = 1;
        for (int i = 0; i < p->nargs; i++) v[i] = strtoull(f[2 + i], 0, 16);
        for (int j = 0; j < p->narrs; j++) {               /* exact sizes on the heap, so that sanitizers see overruns */
          const char *s = f[2 + p->nargs + j]; uint64_t m = s[0] == '-' ? 0 : strlen(s) / 2; uint8_t *b = malloc(m ? m : 1);
          for (uint64_t i = 0; i < m; i++) b[i] = (uint8_t)((s[2*i] % 16 + 9 * (s[2*i] > '9')) << 4 | (s[2*i+1] % 16 + 9 * (s[2*i+1] > '9')));
          a[j] = b; n[j] = m / (uint64_t)p->arr[j].bytes;
          if (p->arr[j].size >= 0 && n[j] != (uint64_t)p->arr[j].size) ok = 2;
        }
        if (ok == 2) puts("fault");
        else {
          memset(work, 0xa5, sizeof *work);
          uint64_t r = p->call(&io, work, v, a, n);
          if (!p->entry) {
            printf("out %llx", (unsigned long long)r);
            for (int j = 0; j < p->narrs; j++) if (p->arr[j].out) hex(a[j], n[j] * (uint64_t)p->arr[j].bytes);
            putchar('\n');
          }
        }
        for (int j = 0; j < p->narrs; j++) free(a[j]);
      }
    if (!ok) puts("bad");
    puts("end"); fflush(stdout);
  }
  free(work); free(line);
  return 0;
}
