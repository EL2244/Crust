/* Stands before the printed code on the path of the coordinator: Assemble runs on the binary. */
#include_next "prog.c"
#include <moulin.h>
static int no_commit(void *c, uint8_t *p, uint64_t n, const uint8_t *s, uint64_t m) { (void)c; (void)p; (void)n; (void)s; (void)m; return 1; }
static void asm_on_image(const prog_io *io, prog_work *w, uint8_t *a, uint64_t an, uint8_t *b, uint64_t bn, const uint8_t *c, uint64_t cn, const uint8_t *d,
                         uint64_t dn, const uint8_t *e, uint64_t en, const uint8_t *f, uint64_t fn) {
  static moulin_work work; const moulin_io j = {io->ctx, no_commit, io->reveal, io->reply, 0}; (void)w;
  moulin_j_asm(&j, &work, a, an, b, bn, c, cn, d, dn, e, en, f, fn); }
#define prog_j_asm asm_on_image
