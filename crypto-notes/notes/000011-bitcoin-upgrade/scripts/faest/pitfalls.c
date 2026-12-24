// A signer and an observer for pitfalls.py, which builds this file as a library.
static int skip;  // how many valid counters the signer passes over; see the patches in pitfalls.py
int prefix;       // 16 more bytes before the witness: 0 none, 1 random, 2 equal to the start of the pad
unsigned char last_prefix[16];
#include "voleith.h"

static relation base, reordered;
static scheme *signer, *observer;
static int first;  // Signer and verifier both swap the witness's first 16 bytes with those at this offset.

static void swap(void *a, void *b, int n) { u8 t[n]; memcpy(t, a, n), memmove(a, b, n), memcpy(b, t, n); }
static void check_reordered(int em, checker *c, const u8 *key) {
  if (prefix) c->next += 128;
  swap((block *)c->next, (block *)c->next + 8 * first, 128 * sizeof(block)), base.check(em, c, key);
}
// Selects a scheme, writes out the rows of its matrix F, and returns their number.
int setup(const char *name, int tau, int grind, int t_open, int offset, u8 *f) {
  if (signer) scheme_free(signer), scheme_free(observer);
  else primitives_init(), relations_init();
  base.name = NULL;
  FOR(i, RELATION_COUNT) if (!strcmp(RELATIONS[i].name, name)) base = reordered = RELATIONS[i];
  assert(base.name && (offset == 0 || (offset >= 16 && offset + 16 <= base.witness_len)));
  if ((first = offset) || prefix) reordered.check = check_reordered, reordered.witness_len += 16 * !!prefix;
  signer = scheme_new(&reordered, tau, grind, t_open), observer = scheme_new(&reordered, tau, grind, t_open);
  FOR(e, signer->gates) store(f + 16 * e, signer->gate[e].f);
  return signer->gates;
}
void multiply(u8 *out, const u8 *a, const u8 *b) { store(out, mul(load(a), load(b))); }

// ---- The signer ----

// Makes the n-th test wallet. Its secret is k, J and the salt, 16 bytes each.
void make_wallet(int n, u8 secret[48], u8 X[16]) {
  u8 key[96];
  witness w;
  test_key(&base, n, secret, key, &w), w.len = 0;
  if (base.run == run_variant) run_f(0, &w, secret, secret + 32, X);
  else run_f(base.em, &w, secret, X0, X);
}
// Completes the public key from its random part, and signs.
void make_signature(u8 *sig, const u8 secret[48], u8 key[96], const u8 msg[32], const u8 rho[16], int skipped) {
  u8 keyed[16];
  witness w = {0};
  base.run(base.em, &w, secret, key), swap(w.w, w.w + first, 16);
  HASH(keyed, 16, 104, {secret, 16}, {rho, 16});  // so that the seeds depend on k in every order
  if (prefix) memmove(w.w + 16, w.w, w.len), memset(w.w, 0, 16), w.len += 16;
  if (prefix == 1) HASH(w.w, 16, 105, {keyed, 16});
  skip = skipped, sign(signer, sig, &w, key, (span){msg, 32}, first || prefix ? keyed : rho, 0);
  memcpy(last_prefix, w.w, 16);
}
int signature_size(void) { return signer->size; }

// ---- The observer, who uses nothing of the signer's but what is passed in ----

// Verifies a signature, and returns values that any verifier sees. Q has one element per witness bit.
int observe(const u8 *sig, const u8 *key, const u8 msg[32], u8 chall1[136], u8 u_hash[64], u8 *d, u8 *Q) {
  scheme *s = observer;
  span m = {msg, 32};
  u8 mu[32], com[32];
  opening o;
  opening_size(s, sig + s->chall_at, &o), list_nodes(s, &o);
  hash_message(s, mu, key, m), vole_commit(s, ZERO, sig, mu, &o, com);
  HASH(chall1, 136, H2 + 1, {mu, 32}, {com, 32}, {sig, s->u_at}, {sig + s->iv_at, 16});
  if (!verify(s, sig, key, m)) return 0;
  memcpy(u_hash, sig + s->u_at, 64), memcpy(d, sig + s->d_at, reordered.witness_len), memcpy(Q, s->rows, 128 * reordered.witness_len);
  return 1;
}
// After observe: bit m of out[e] is that of c_mult[., e] + H5(iv, e, L'_e) + H5(iv, e, L'_e + offset).
void open_gates(const u8 *sig, const u8 offset[16], u32 out[MAX_GATES]) {
  scheme *s = observer;
  u32 other[MAX_GATES];
  hash_gates(s, ZERO, out), hash_gates(s, load(offset), other);
  FOR(e, s->gates) FOR(m, MASKS) out[e] ^= (other[e] & 1 << m) ^ bit(sig + s->gates_at + m * s->gate_bytes, e) << m;
}
// The witness in its usual order, as far as X and J determine it. The rest is zero.
void viewer_witness(u8 *out, u8 X[16], u8 J[16], const u8 *key, int x_at) {
  u8 rJ[176], in[16], y[16];
  witness w = {.len = 16};
  int two_calls = base.run == run_naest2, em = base.em && base.run == run_variant;
  if (!two_calls) record(&w, J, 16), run_schedule(em ? NULL : &w, J, rJ);
  w.len = x_at, record(&w, X, 16);
  if (two_calls) run_f(base.em, &w, X, key, y);
  else FOR(b, 2) {
    FOR(i, 16) in[i] = base.run == run_variant ? key[16 * b + i] : X[i] ^ b * OFFSET[i];
    if (em) run_f(1, &w, J, in, y);
    else run_aes(&w, rJ, in, y);
  }
  memcpy(out, w.w, base.witness_len);
}
