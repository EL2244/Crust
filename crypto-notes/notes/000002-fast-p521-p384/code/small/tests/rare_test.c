/* Paths that no vector reaches: an unknown instruction, spoilt tables, and fields whose assembly is left out. */
#include "oracle.h"
#include <sys/wait.h>
#include <unistd.h>

static void test(int steps) {
  (void)steps;
  if (field_of(c)->last < STEP) {
    int status;
    fflush(stdout);
    if (!fork()) RUN(op(STEP, 1, at(0), at(0), at(0))), _exit(0);
    wait(&status);
    if (!WIFSIGNALED(status) && WEXITSTATUS(status) < 99 /* cover.c */) FAIL("STEP does not trap");
  }

  /* For e = r·d the two points of a verification are equal. If a sum has failed they only seem to be. */
  uint8_t d[66] = {[9] = 5}, k[66] = {[7] = 3}, point[132], r[132], digest[66], signature[132];
  number e, key, n = *slot(N);
  fastp_public_key(&storage, &work, point, d);
  fastp_public_key(&storage, &work, r, k);
  fastp_set_bytes(e.w, r, c->size), fastp_set_bytes(key.w, d, c->size);
  e = times(key, e, n);
  for (int i = c->bits; i % 8; i++) e = sum(e, e);
  to_bytes(digest, e, c->size);
  if (fastp_sign(&storage, &work, signature, d, k, digest, (size_t)c->size) ||
      fastp_verify(&storage, &work, point, digest, (size_t)c->size, signature))
    FAIL("equal points");
  memset(c->store + c->base[PUBLIC], 0, 8 * (size_t)(c->base[SECRET] - c->base[PUBLIC]));
  if (!set_of(c) && !fastp_verify(&storage, &work, point, digest, (size_t)c->size, signature)) FAIL("a failed sum is taken");

  program empty = {c, m.piece, 0, 0, 0};
  if (fastp_mov((frame){&empty, 0}, (vec){0, 0}, one), empty.length) FAIL("an empty run is written");
  if (pace(FASTP_PACED | FASTP_WIDE | FASTP_SPACED) != (PACED | WIDE | SPACED | COLD)) FAIL("pace");

  const field *was = field_of(c), none = {0};
  int i = c->field, wide = i % 2;
  fastp_fields[i] = &none;
#ifdef FASTP_X86
  if (i >= KIND_NARROW && choose(c->bits, FASTP_IFMA | FASTP_NARROW) != KIND_IFMA + wide) FAIL("ifma128 without a machine");
  if (i > 1 && i < KIND_NARROW && choose(c->bits, i < 4 ? FASTP_MULX : i < 6 ? FASTP_MULX | FASTP_IFMA : FASTP_MULX | FASTP_AVX2) !=
                   (i < 4 ? wide : 2 + wide))
    FAIL("a field without a machine is chosen");
#elif defined(FASTP_ARM)
  if (i == KIND_SVE + wide && choose(c->bits, FASTP_A64 | FASTP_SVE2) != KIND_NEON + wide)
    FAIL("a field without a machine is chosen");
#endif
  (void)wide;
  fastp_fields[i] = was;
}
