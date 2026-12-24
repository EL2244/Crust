// The signer and verifier of key proofs, for the host (row_api.h).
#include "row.h"
#include "blake3.h"
#include "row_api.h"
static Row R;

void row_open(const char *file) {
  static u8 f[1 << 16] __attribute__((aligned(64))); FILE *p = fopen(file, "rb"); if (!p) perror(file), exit(2);
  row_load(&R, f, fread(f, 1, sizeof f, p)); fclose(p);
}
void row_first_nonce(int c) { row_first = c; }
int row_bytes(void) { return R.bytes; }
const uint64_t *row_format(void) { return (const u64 *)R.cid; }
void compress(const uint64_t *cv, const uint64_t *a, const uint64_t *b, int len, int flags, uint64_t *out) {
  u32 m[16], o[16]; memcpy(m, a, 32); memcpy(m + 8, b, 32); b3c((const u32 *)cv, m, 0, len, flags, o); memcpy(out, o, 32);
}
static void absorb136(u64 *s, const u8 *p, int n) { for (; n; n -= 136, p += 136) { for (int i = 0; i < 17; i++) { u64 w; memcpy(&w, p + 8 * i, 8); s[i] ^= w; } kp(s, 24); } }
void sha3_128_bytes(const uint64_t *in, uint64_t *out) { u64 s[25] = {0}; memcpy(s, in, 128); s[16] = 0x8000000000000006; kp(s, 24); memcpy(out, s, 32); }
// 64 bytes of KMAC256 with the customization string "pq eo"
static void kmac(const u64 *key, const void *data, int n, u64 *out) {
  u64 s[25] = {0}; u8 b[408] = {1, 136, 1, 32, 'K', 'M', 'A', 'C', 1, 40, 'p', 'q', ' ', 'e', 'o'}; absorb136(s, b, 136);
  memset(b, 0, 136); memcpy(b, "\1\210\2\1\0", 5); memcpy(b + 5, key, 32); absorb136(s, b, 136);
  memset(b, 0, sizeof b); memcpy(b, data, n); memcpy(b + n, "\2\0\2\4", 4); n = (n + 4 + 135) / 136 * 136; b[n - 1] ^= 0x80; absorb136(s, b, n); memcpy(out, s, 64);
}
static void secret(const u64 *seed, const u64 *id, u64 *a) { u64 m[11] = {0}; memcpy(m + 1, id, 80); kmac(seed, m, 88, a); }
void row_key(const uint64_t *key_cv, const uint64_t *seed, const uint64_t *id, uint64_t *y) { u64 a[8]; secret(seed, id, a); compress(key_cv, a, a + 4, 64, 10, y); }
int row_sign(const uint64_t *key_cv, const uint64_t *seed, const uint64_t *id, const uint64_t *d, const uint64_t *o, const Request *q, uint8_t *reply) {
  u64 a[8], ay[8], head[16], in[16], m[47] = {1}, key[20]; secret(seed, id, a); memcpy(ay, q->alpha, 32); compress(key_cv, a, a + 4, 64, 10, ay + 4);
  memcpy(head, q->s, 32); memcpy(head + 4, q->v, 32); compress(q->v, ay, ay + 4, 64, 0, head + 8); memcpy(head + 12, q->psi, 32);
  const void *part[] = {R.cid, d, o, q->v, head + 8, q->alpha, q->omega, q->s, q->psi}; memcpy(m + 1, id, 80);
  for (int i = 0; i < 9; i++) memcpy(m + 11 + 4 * i, part[i], 32);
  kmac(seed, m, sizeof m, key);
  memcpy(key + 8, q->omega, 32); memcpy(key + 12, o, 32); memcpy(key + 16, d, 32);
  for (int i = 0; i < 16; i++) in[i] = ((u32 *)a)[i] | (u64)((u32 *)ay)[i] << 32;
  memcpy(reply, head + 8, 32); return row_prove(&R, (u8 *)head, in, (u8 *)key, reply + 32);
}
int row_check(const uint64_t *s, const uint64_t *v, const uint64_t *next, const uint64_t *psi, const uint8_t *proof, int least) {
  u64 head[16]; memcpy(head, s, 32); memcpy(head + 4, v, 32); memcpy(head + 8, next, 32); memcpy(head + 12, psi, 32);
  return row_verify(&R, (u8 *)head, proof, R.bytes, least);
}
