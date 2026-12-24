/* The printed procedures behind one call, for ctypes. Commits copy the store out; reveals and replies are kept. */
#include "prog_procs.c"
#include <stdlib.h>
#include <string.h>
static struct { uint8_t *pub, *sec; int commits; uint8_t *out, *os; uint64_t on, osn; int replies; uint8_t *rev; uint64_t rn, rcap; } S;
static int c_(void *c, uint8_t *p, uint64_t n, const uint8_t *s, uint64_t m) { (void)c; S.commits++;
  if (S.pub && S.pub != p) memcpy(S.pub, p, n); if (S.sec && S.sec != s) memcpy(S.sec, s, m); return 1; }
static void put(const void *p, uint64_t n) { if (S.rn + n + 8 > S.rcap) S.rev = realloc(S.rev, S.rcap = 2 * (S.rn + n + 8));
  memcpy(S.rev + S.rn, &n, 8); memcpy(S.rev + S.rn + 8, p, n); S.rn += n + 8; }
static void r_(void *c, uint8_t *p, uint64_t n) { (void)c; put(p, n); }
static void r32(void *c, uint32_t *p, uint64_t n) { (void)c; put(p, 4 * n); }
static void y_(void *c, const uint8_t *o, uint64_t n, const uint8_t *s, uint64_t m) { (void)c; S.replies++;
  S.out = realloc(S.out, n + 1); memcpy(S.out, o, n); S.on = n; S.os = realloc(S.os, m + 1); memcpy(S.os, s, m); S.osn = m; }
static prog_work *W;
int lib_find(const char *name) { int i = 0; for (const prog_proc *p = prog_procs; p->name; p++, i++) if (!strcmp(p->name, name)) return i; return -1; }
int lib_info(int i, int j, long *o) { const prog_proc *p = prog_procs + i; o[0] = p->entry; o[1] = p->nargs; o[2] = p->narrs;
  o[3] = p->arr[j].bytes; o[4] = p->arr[j].out; o[5] = p->arr[j].size; return 0; }
/* keep_pub, keep_sec: where commits go (null: nowhere) */
uint64_t lib_call(int i, const uint64_t *v, void *const *a, const uint64_t *n, uint8_t *keep_pub, uint8_t *keep_sec) {
  static const prog_io io = {0, c_, r_, y_, r32};
  if (!W) W = malloc(sizeof *W);
  S.pub = keep_pub; S.sec = keep_sec; S.commits = S.replies = 0; S.rn = S.on = S.osn = 0;
  return prog_procs[i].call(&io, W, v, a, n); }
void lib_got(uint64_t *o) { o[0] = S.commits; o[1] = S.replies; o[2] = (uint64_t)S.out; o[3] = S.on; o[4] = (uint64_t)S.os; o[5] = S.osn;
  o[6] = (uint64_t)S.rev; o[7] = S.rn; }
