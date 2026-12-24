// The same prover as a library for the host: the port writes to memory, and BLAKE3 is plain C.
#include <string.h>
#include "signer.h"
extern const u8 *row_id;
static u8 *to; static u32 sent;
void copy(void *d, const void *s, u32 n) { memmove(d, s, n); }
void wipe(void *d, u32 n) { memset(d, 0, n); }
u32 differ(const void *a, const void *b, u32 n) { return memcmp(a, b, n) != 0; }
void port_send(const void *p, u32 n) { memcpy(to + sent, p, n); sent += n; }
void b3_compress(u32 *out, const u32 cv[8], const u32 m[16], u32 lo, u32 hi, u32 lf) {
  static const u8 P[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8}; u32 v[16] = {[8] = 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, lo, hi, lf & 255, lf >> 8 & 255}, w[16], t[16], c[8];
  memcpy(c, cv, 32); memcpy(v, cv, 32); memcpy(w, m, 64);
#define R(x, n) ((x) >> n | (x) << (32 - n))
  for (int r = 0; r < 7; r++) { for (int g = 0; g < 8; g++) { u32 *a = v + g % 4, *b = v + 4 + (g + g / 4) % 4, *e = v + 8 + (g + g / 4 * 2) % 4, *d = v + 12 + (g + g / 4 * 3) % 4;
      *a += *b + w[2 * g]; *d = R(*d ^ *a, 16); *e += *d; *b = R(*b ^ *e, 12); *a += *b + w[2 * g + 1]; *d = R(*d ^ *a, 8); *e += *d; *b = R(*b ^ *e, 7); }
    for (int i = 0; i < 16; i++) t[i] = w[P[i]];
    memcpy(w, t, 64); }
  for (int i = 0; i < 8; i++) { out[i] = v[i] ^ v[i + 8]; if (lf >> 31) out[8 + i] = v[i + 8] ^ c[i]; } }
void b3_short(u32 *out, const u32 cv[8], const u32 m[16], u32 lo, u32 lf) { b3_compress(out, cv, m, lo, 0, lf); }
// words: seed, message, noise, image digest. Returns the length of the reply, or 0 for a refusal.
u32 row_sign(u8 *reply, const u32 *words, const u8 *id, const u8 *aux, u32 n) { struct sign_in in = {words, words + 8, words + 16, words + 24, aux, n}; to = reply; sent = 0; row_id = id; return signer_sign(&in) ? 0 : sent; }
void row_key(u8 *key, const u32 *seed, const u8 *id) { row_id = id; signer_key(seed, key); }
