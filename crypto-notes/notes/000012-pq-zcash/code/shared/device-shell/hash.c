// The tagged hashes, and Merkle roots over lists that are read on demand.
#include "shell.h"
#include "sha2.h"
#include <stdarg.h>
const word ZERO = {0}, CHAINID = {CHAIN_WORDS};
void tag_block(u32 *m, u32 tag) { copy(m, ((const word){0x682d7170, 0x00687361, 0, 0, tag, 0, NETWORK}), 32); copy(m + 8, CHAINID, 32); }
void H(word out, u32 tag, u32 n, ...) { u32 m[16], cv[8], f = B3_START, len = 64; const u32 *k = B3_IV; va_list v; va_start(v, n); tag_block(m, tag);
  for (; n; f = 0, k = cv) { b3_short(cv, k, m, 0, B3_LF(64, f)); copy(m, va_arg(v, const u32 *), 32);
    if (--n) copy(m + 8, va_arg(v, const u32 *), 32), n--; else wipe(m + 8, 32), len = 32; }
  b3_short(out, k, m, 0, B3_LF(len, f | B3_END | B3_ROOT)); va_end(v); }
void H_begin(b3_state *s, u32 tag) { u32 m[16]; tag_block(m, tag); b3_init(s, 0, 0); b3_update(s, m, 64); }
void H_long(word out, u32 tag, const void *p, u32 n) { b3_state s; H_begin(&s, tag); b3_update(&s, p, n); b3_final(&s, out, 32); }
void root(word out, u32 tag, u32 depth, u32 first, u32 count, leaf_fn *leaf, u32 arg) {
  if (!count) { wipe(out, 32); return; }
  if (!depth) { leaf(out, first, arg); return; }
  word r; u32 h = 1 << (depth - 1), n = count < h ? count : h;
  root(out, tag, depth - 1, first, n, leaf, arg); root(r, tag, depth - 1, first + h, count - n, leaf, arg); H(out, tag, 2, out, r); }
void tree(word out, u32 tag, u32 count, leaf_fn *leaf, u32 arg) { u32 d = 0; while (1u << d < count) d++; root(out, tag, d, 0, count, leaf, arg); }

static void sha_block(sha_state *s) { for (u32 i = 0; i < 16; i++) s->m[i] = __builtin_bswap32(s->m[i]); sha256_block(s->h, s->h, s->m); }
void L_bytes(sha_state *s, const void *p, u32 n) { for (const u8 *q = p; n;) { u32 o = s->n & 63, k = 64 - o < n ? 64 - o : n;
  copy((u8 *)s->m + o, q, k); q += k; n -= k; s->n += k; if (!(s->n & 63)) sha_block(s); } }
void L_begin(sha_state *s, u32 tag) { copy(s->h, B3_IV, 32); s->n = 0; L_bytes(s, NUM(216 + tag), 32); L_bytes(s, NUM(NETWORK), 32); }   // BLAKE3 took its IV from SHA-256
void L_end(sha_state *s, word out) { u32 tail[2] = {0, __builtin_bswap32(8 * s->n)}; u8 b = 128; L_bytes(s, &b, 1);   // inputs are whole words
  L_bytes(s, ZERO, 23); if ((s->n & 63) != 56) L_bytes(s, ZERO, 32);
  L_bytes(s, tail, 8); for (u32 i = 0; i < 8; i++) out[i] = __builtin_bswap32(s->h[i]); }
void L(word out, u32 tag, u32 n, ...) { sha_state s; va_list v; va_start(v, n); L_begin(&s, tag); while (n--) L_bytes(&s, va_arg(v, const u32 *), 32); L_end(&s, out); va_end(v); }
