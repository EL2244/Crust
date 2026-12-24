// The close's first pass, for close.py: digests, the commitment, the challenge and fingerprints.
#include "interface.h"
#include "programs.h"
#include "formats.h"
#include "native.h"
static F b[1 << 16];
void n_init(void) { f_init(); }
void n_dig(const u8 *w, long n, u32 tag, u8 *o) {
  memcpy(b, w, 16 * n);
  g_dig(b, n, tag, o);
}
void n_commit(u8 *st, const u8 *cd, const u8 *s) {
  memcpy(b, st, 16 * B_WORDS);
  memcpy(b + 16, cd, 32);
  memcpy(b + 32, s, 16 * SALT_WORDS);
  commit_top(b, b + 16, b + 32);
  memcpy(st, b, 16 * B_WORDS);
}
void n_coins(u8 *o, long n, const u8 *x, long z) { b3(o, n, x, z); }
void n_statement(u8 *st, const u8 *l, long n) {
  challenge(st + 16 * B_CM, l, n, b);
  fingerprint(b, l, n, b + 2);
  memcpy(st, b, 64);
}
