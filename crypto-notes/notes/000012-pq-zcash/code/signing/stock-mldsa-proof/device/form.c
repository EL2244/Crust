// The signer of forms X and Y under signer.h. The seed is the device's, and the key is the leaf word lw (0 if a test fails).
//   FORM   'X' or 'Y'
//   CHECK  1: verify, repeat the accepted attempt and compare   2: sign twice from the seed and compare   3: sign twice and verify
//   KAT    0 leaves out the known-answer test
#include "signer.h"
#include "sha2.h"
#include "account.h"
#include "../../../shared/mldsa-signer/mldsa.h"
#include "../../../shared/mldsa-signer/expanded.h"
enum { TAG_SALT = 201, TAG_KX = 1090, TAG_KY, TAG_KZ, CHILD_SE = 307, CHILD_SM, ALG = FORM == 'X' ? 2 : 3 };
static const u8 context[6] = {'p', 'q', '-', 'm', 'l', 4};
u32 signer_work[(sizeof(mldsa) + 3) / 4]; const u32 signer_work_len = sizeof signer_work, signer_key_len = 32, signer_leaf_word = 1;
struct account signer_account;
static u32 shown[16];   // tr of the key whose leaf was checked
#define X ((mldsa *)signer_work)
#define A signer_account

NI void child(u32 *o, u32 tag, const u32 *seed) {   // SHA-256 of the words tag, network, seed
  u32 w[16] = {0}; w[0] = __builtin_bswap32(tag); w[8] = __builtin_bswap32(A.prefix[6]); w[9] = __builtin_bswap32(A.prefix[7]);
  sha256_block(o, SHA256_IV, w); wipe(w, 64);
  for (int i = 0; i < 8; i++) w[i] = __builtin_bswap32(seed[i]);
  w[8] = 0x80000000; w[15] = 768; sha256_block(o, o, w); wipe(w, 64);
  for (int i = 0; i < 8; i++) o[i] = __builtin_bswap32(o[i]);
}
NI void derive(void *o, u32 n, const u32 *seed, u32 tag, const char *custom, u32 use) {   // KMAC256 on use, chainid, kind, alg, label
  u32 k[8], num[4] = {use, 0}; sponge *h = &X->h;
  child(k, tag, seed); kmac256_init(h, (u8 *)k, 32, custom); wipe(k, 32);
  sp_absorb(h, num, 8); sp_absorb(h, A.prefix + 8, 32); num[0] = A.kind; num[2] = ALG; sp_absorb(h, num, 16); sp_absorb(h, A.label, 32);
  kmac256_end(h, o, n);
}
NI b3_state *tagged(void *room, u32 tag) { b3_state *s = room; b3_init(s, 0, 0); A.prefix[4] = tag; b3_update(s, A.prefix, 64); A.prefix[4] = 0; return s; }
NI void salt(u32 *o, const u32 *seed) {
  u32 ask[16]; derive(ask, 64, seed, CHILD_SE, "pq eo", 0);
  b3_state *s = tagged(X->p, TAG_SALT); b3_update(s, ask, 64); b3_final(s, o, 32); wipe(ask, 64);
}
NI void key(const u32 *seed, int whole) { u32 xi[8]; derive(xi, 32, seed, CHILD_SM, "pq ml", 0); if (whole) ml_keygen(X, xi); else ml_seeds(X, xi); wipe(xi, 32); }
NI void leaf_word(u32 *lw, const u32 *seed) {   // after key
  u32 in[16]; b3_state *s = tagged(X->w, FORM == 'X' ? TAG_KX : TAG_KY); b3_update(s, X->tr, 64);
  if (FORM == 'Y') hash_expanded(X, s);
  b3_final(s, in + 8, 32); salt(in, seed);
  s = tagged(X->w, TAG_KZ); b3_update(s, in, 64); b3_final(s, lw, 32); wipe(in, 64);
}
NI void begin(const struct sign_in *in) {   // mu and the signer's randomness
  u32 k[8]; sponge *h = &X->h;
  derive(k, 32, in->seed, CHILD_SM, "pq ml", 1); kmac256_init(h, (u8 *)k, 32, "pq ml r");
  sp_absorb(h, in->msg, 32); sp_absorb(h, in->image, 32); sp_absorb(h, in->noise, 32); kmac256_end(h, k, 32);
  ml_message(X, context, 6, in->msg, 32); ml_hedge(X, k); wipe(k, 32);
}
NI void digest(u32 *d) {   // of the key and the signature
  b3_state *s = (b3_state *)X->p; b3_init(s, 0, 0); b3_update(s, X->tr, 64); b3_update(s, X->w, SIG_BYTES); b3_final(s, d, 32);
}
void signer_key(const u32 *seed, u8 *out) {
  static const u32 zero[8]; u32 *lw = (u32 *)out, bad = 0;
  key(seed, 1); copy(shown, X->tr, 64); leaf_word(lw, seed);
  if (A.test) {
    struct sign_in in = {seed, zero, zero, zero}; u32 again[8];
    wipe(X, sizeof *X); key(seed, 1); leaf_word(again, seed); begin(&in);
    bad = differ(again, lw, 32) || !ml_sign(X) || ml_verify(X);
  }
  wipe(X, sizeof *X); if (bad) wipe(lw, 32);
}
u32 signer_sign(const struct sign_in *in) {
  u32 a[8], b[8], n;
  key(in->seed, 1); if (differ(shown, X->tr, 64)) return 1;
  begin(in); MARK(11); n = ml_sign(X); MARK(12); if (!n) return 2;
  digest(a);
  if (CHECK != 2 && ml_verify(X)) return 3;
  MARK(13);
  if (CHECK == 1) { key(in->seed, 0); begin(in); n = ml_attempt(X, (n - 1) * L); }
  else { wipe(X, sizeof *X); key(in->seed, 1); begin(in); n = ml_sign(X); }
  MARK(14); digest(b);
  if (!n || differ(a, b, 32)) return 4;
  MARK(15); salt(a, in->seed);
#if KEEP_T
  wipe(X->p, 1024); wipe(X->t0, sizeof X->t0); wipe(&X->g, X->rho - (u8 *)&X->g); wipe(X->rhos, 96); wipe(X->rhoy, 64);   // nothing secret stays beside what is sent
#endif
  port_send(a, 32); port_send(X->rho, 32);
  for (int i = 0; i < K; i++) port_send(t1_row(X, i), 320);
  port_send(X->w, SIG_BYTES); wipe(X, sizeof *X); return 0;
}
#include "../../../shared/mldsa-signer/kat.h"
u32 signer_kat(void) { return KAT ? ml_kat(X) : 0; }
