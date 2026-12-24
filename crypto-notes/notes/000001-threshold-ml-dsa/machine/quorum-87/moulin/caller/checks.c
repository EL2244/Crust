/* The tests of the calling program behind one call. Built on its own, with -I for their print or binary only. */
#include <prog.c>
#ifndef PROG_PRINT
#define PROG_PRINT 0
#endif
#ifdef IMAGE
extern const uint8_t IMAGE[];
#else
#define IMAGE 0
#endif
const uint64_t checks_room = sizeof(prog_work);
uint64_t checks_print(const uint8_t **p) { *p = IMAGE; return PROG_PRINT; }      /* the hash of the print, or the binary and its length */
static void (*const f[])(const prog_io *, prog_work *, uint8_t *, uint64_t, uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t,
  const uint8_t *, uint64_t) = {prog_c_hash, prog_c_ending, prog_c_place, prog_c_valid, prog_c_young, prog_c_naming, prog_c_committee, prog_c_share, prog_c_start, prog_c_request, prog_c_frame, prog_c_answer, prog_c_nonce};
uintptr_t checks_entry(int e) { return (uintptr_t)f[e]; }
void checks(int e, const void *io, void *work, uint8_t *pub, uint64_t pn, uint8_t *sec, uint64_t sn, const uint8_t *a, uint64_t an, const uint8_t *b, uint64_t bn,
            const uint8_t *c, uint64_t cn, const uint8_t *d, uint64_t dn) {
  f[e](io, work, pub, pn, sec, sn, a, an, b, bn, c, cn, d, dn); }
