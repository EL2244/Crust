/* Built on its own, with -I for the print of the coordinator only. */
#include <prog.c>
#include "core.h"
#include <stdlib.h>
#include <string.h>
typedef struct { uint8_t *p; uint64_t n; } got;
static int kept(void *x, uint8_t *p, uint64_t n, const uint8_t *s, uint64_t m) { (void)x; (void)p; (void)n; (void)s; (void)m; return 1; }
static void shown(void *x, uint8_t *p, uint64_t n) { (void)x; (void)p; (void)n; }
static void shown32(void *x, uint32_t *p, uint64_t n) { (void)x; (void)p; (void)n; }
static void told(void *x, const uint8_t *o, uint64_t n, const uint8_t *s, uint64_t m) { got *g = x; (void)s; (void)m;
  if (!(g->p = malloc(n + 1))) abort();
  memcpy(g->p, o, g->n = n); }
uint8_t *core(int e, uint8_t *pub, uint64_t pn, uint8_t *sec, uint64_t sn, const uint8_t *a, uint64_t an, const uint8_t *b, uint64_t bn,
              const uint8_t *c, uint64_t cn, const uint8_t *d, uint64_t dn, uint64_t *n) {
  static void (*const f[])(const prog_io *, prog_work *, uint8_t *, uint64_t, uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t,
    const uint8_t *, uint64_t, const uint8_t *, uint64_t) = {prog_r_open, prog_r_take, prog_r_next, prog_r_call, prog_r_claim, prog_h_open, prog_h_take, prog_h_next, prog_h_call};
  static __thread prog_work *w; static __thread uint8_t z[5]; got g = {0, 0}; prog_io io = {&g, kept, shown, told, shown32};
  if (!w && !(w = malloc(sizeof *w))) abort();
  f[e](&io, w, pub, pn, sec ? sec : z, sn, a ? a : z + 1, an, b ? b : z + 2, bn, c ? c : z + 3, cn, d ? d : z + 4, dn);
  *n = g.n; return g.p; }
#ifndef PROG_PRINT
#define PROG_PRINT 0
#endif
#ifdef IMAGE
extern const uint8_t IMAGE[];
#else
#define IMAGE 0
#endif
uint64_t core_print(const uint8_t **p) { *p = IMAGE; return PROG_PRINT; }      /* the hash of the print, or the binary and its length */
uint64_t core_stack(void) { return PROG_STACK_BYTES; }
