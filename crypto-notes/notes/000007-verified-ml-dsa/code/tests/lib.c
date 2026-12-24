/* The six entries of a binary or of the generated C behind one call, for ctypes (impl.py). Reveals and replies are kept.
   With ODD in the environment, arguments that an entry does not read are not empty, and the workspace holds noise and moves, for the binary to any address. */
#include "mldsa.h"
#include <stdlib.h>
#include <string.h>
static struct { uint8_t *out, *sec, *rev; uint64_t replies, on, sn, rn, cap; } S;
static void put(const void *p, uint64_t n) {
  if (S.rn + n + 8 > S.cap) S.rev = realloc(S.rev, S.cap = 2 * (S.rn + n + 8));
  memcpy(S.rev + S.rn, &n, 8); memcpy(S.rev + S.rn + 8, p, n); S.rn += n + 8; }
static void reveal(void *c, uint8_t *p, uint64_t n) { (void)c; put(p, n); }
static void reply(void *c, const uint8_t *o, uint64_t n, const uint8_t *s, uint64_t m) { (void)c; S.replies++;
  S.out = realloc(S.out, n + 1); memcpy(S.out, o, S.on = n); S.sec = realloc(S.sec, m + 1); memcpy(S.sec, s, S.sn = m); }
static const char *const names[] = {"keygen", "sign", "sign_mu", "quick", "quick_mu", "verify"};
int lib_find(const char *name) { for (int i = 0; i < 6; i++) if (!strcmp(names[i], name)) return i; return -1; }
void lib_call(int i, uint8_t *const *a, const uint64_t *n) {
  static const mldsa_io io = {0, reveal, reply};
  static uint64_t x = 1; uint8_t *b[4], *room = 0; uint64_t m[4];
  mldsa_work *w = malloc(MLDSA_WORK_BYTES);
  if (getenv("ODD")) {
    room = malloc(MLDSA_WORK_BYTES + 64);
    for (uint64_t k = 0; k < MLDSA_WORK_BYTES + 64; k++) { x = x * 6364136223846793005u + 1; room[k] = (uint8_t)(x >> 56); }
    for (int j = 0; j < 4; j++) { int unread = i == 5 ? j == 3 : i ? j == 0 : j < 3; b[j] = unread ? room : a[j]; m[j] = unread ? 1 + (x >> 32) % 32 : n[j]; }
#ifdef MLDSA_IO
    uint64_t step = 1;
#else
    uint64_t step = 8;
#endif
    free(w); w = (mldsa_work *)(room + 32 + (x >> 40) % 32 / step * step); a = b; n = m; }
  S.replies = S.rn = S.on = S.sn = 0;
  if (i == 5) mldsa_verify(&io, w, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3]);
  else (i == 0 ? mldsa_keygen : i == 1 ? mldsa_sign : i == 2 ? mldsa_sign_mu : i == 3 ? mldsa_quick : mldsa_quick_mu)
    (&io, w, a[0], n[0], a[1], n[1], a[2], n[2], a[3]);
  free(room ? (void *)room : w); }
void lib_got(uint64_t *o) { o[0] = S.replies; o[1] = (uint64_t)S.out; o[2] = S.on; o[3] = (uint64_t)S.sec; o[4] = S.sn; o[5] = (uint64_t)S.rev; o[6] = S.rn; }
