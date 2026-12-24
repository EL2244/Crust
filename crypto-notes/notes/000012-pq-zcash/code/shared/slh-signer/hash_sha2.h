// The functions of Section 11.2 of FIPS 205. Values are held as big-endian words.
#include "sha2.h"
#include "sha256_pre.h"
#if N == 16
#define BIG 16   // words in a block of the hash for H, T and the message
#define big_block sha256_block
#define BIG_IV SHA256_IV
#define PRE SHA256_PRE16
#define EARLY SHA256_EARLY16
#define LATE SHA256_LATE16
#define steps sha256_chain16
#else
#define BIG 32
#define big_block sha512_block
#define BIG_IV SHA512_IV
#define PRE SHA256_PRE24
#define EARLY SHA256_EARLY24
#define LATE SHA256_LATE24
#define steps sha256_chain24
#endif
typedef struct { u32 w[5], mid[8], pre[PRE]; } fixed;       // an address, the state after four rounds, and what the chain kernel reads
typedef struct { u32 cv[BIG / 2], w[BIG], at, carry, bytes; } stream;
static struct hashes { u32 small[8], big[BIG / 2]; fixed f, p; stream list; } *FIXED h;
static void to_bytes(u32 *o, const u32 *v) { for (int i = 0; i < W; i++) o[i] = __builtin_bswap32(v[i]); }
static void from_bytes(u32 *o, const u8 *b) { copy(o, b, N); to_bytes(o, o); }
static void address(u32 *w, u32 type, u32 pair, u32 a, u32 b) {   // the first 20 of the 22 bytes
  w[0] = x->layer << 24 | x->tree[0] >> 8; w[1] = x->tree[0] << 24 | x->tree[1] >> 8; w[2] = x->tree[1] << 24 | type << 16 | pair >> 16;
  w[3] = pair << 16 | a >> 16; w[4] = a << 16 | b >> 16;
}
NI void hashes_begin(void) {
  u32 *w = h->list.w; wipe(w, 4 * BIG); from_bytes(w, x->seeds + 2 * N); sha256_block(h->small, SHA256_IV, w); big_block(h->big, BIG_IV, w);
}
#ifdef PLAIN_C
static void early(fixed *c, u32 type) { address(c->w, type, x->pair, 0, 0); }
static void late(fixed *c, u32 a) { c->w[4] = a << 16; }
NI void run(u32 *v, fixed *c, u32 from, u32 n) {
  u32 w[16] = {0}, o[8]; copy(w, c->w, 20); w[15] = 8 * (86 + N);
  for (; n; n--, from++) {
    w[5] = from << 16 | v[0] >> 16;
    for (int i = 0; i < W; i++) w[6 + i] = v[i] << 16 | (i < W - 1 ? v[i + 1] >> 16 : 0x8000);
    sha256_block(o, h->small, w); for (int i = 0; i < W; i++) v[i] = o[i];
  }
}
#else
static inline u32 ror(u32 v, int n) { return v >> n | v << (32 - n); }
#define s0(v) (ror(v, 7) ^ ror(v, 18) ^ (v) >> 3)
#define s1(v) (ror(v, 17) ^ ror(v, 19) ^ (v) >> 10)
#define STEP(a, b, c, d, e, f, g, k, kw) { u32 u = k + (ror(e, 6) ^ ror(e, 11) ^ ror(e, 25)) + (g ^ (e & (f ^ g))) + (kw); \
  d += u; k = u + (ror(a, 2) ^ ror(a, 13) ^ ror(a, 22)) + ((a & b) | (c & (a | b))); }
NI void two(u32 *o, const u32 *s, u32 kw0, u32 kw1) {   // two rounds
  u32 a = s[0], b = s[1], c = s[2], d = s[3], e = s[4], f = s[5], g = s[6], k = s[7];
  STEP(a, b, c, d, e, f, g, k, kw0) STEP(k, a, b, c, d, e, f, g, kw1)
  o[0] = g; o[1] = k; o[2] = a; o[3] = b; o[4] = c; o[5] = d; o[6] = e; o[7] = f;
}
NI void early(fixed *c, u32 type) {
  u32 *w = c->w, *pre = c->pre; address(w, type, x->pair, 0, 0);
  two(c->mid, h->small, 0x428a2f98 + w[0], 0x71374491 + w[1]); two(c->mid, c->mid, 0xb5c0fbcf + w[2], 0xe9b5dba5 + w[3]);
  copy(pre + 8, h->small, 32); EARLY(pre, w[0], w[1], w[2], w[3])
}
static inline void late(fixed *c, u32 a) { u32 *pre = c->pre, w3 = c->w[3], w4 = a << 16; two(pre, c->mid, 0x3956c25b + w4, 0x59f111f1); LATE(pre, w3, w4) }
static inline void run(u32 *v, fixed *c, u32 from, u32 n) { steps(v, c->pre, from << 16, n); }
#endif
static void chains_begin(void) { early(&h->f, WOTS_HASH); early(&h->p, WOTS_PRF); }
static void chain_begin(u32 *v, u32 i) { late(&h->p, i); late(&h->f, i); for (int j = 0; j < W; j++) v[j] = x->sk[j]; run(v, &h->p, 0, 1); }
static void chain(u32 *v, u32 from, u32 to) { if (to > from) run(v, &h->f, from, to - from); }
static void fors_begin(void) { early(&h->f, FORS_TREE); early(&h->p, FORS_PRF); late(&h->f, 0); late(&h->p, 0); }
static void fors_leaf(u32 *v, u32 i, u32 *secret) {
  for (int j = 0; j < W; j++) v[j] = x->sk[j];
  run(v, &h->p, i, 1); if (secret) copy(secret, v, N); run(v, &h->f, i, 1);
}
NI void parent(u32 *o, const u32 *two_nodes, u32 type, u32 height, u32 index) {
  u32 w[BIG], c = index << 16, r[BIG / 2]; address(w, type, type == TREE ? 0 : x->pair, height, index);
  for (int i = 0; i < 2 * W; i++) { w[5 + i] = c | two_nodes[i] >> 16; c = two_nodes[i] << 16; }
  w[5 + 2 * W] = c | 0x8000; for (int i = 6 + 2 * W; i < BIG - 1; i++) w[i] = 0;
  w[BIG - 1] = 8 * (4 * BIG + 22 + 2 * N); big_block(r, h->big, w); for (int i = 0; i < W; i++) o[i] = r[i];
}
// T: whole words arrive half a word out of step, after the 22 bytes of the address.
static void put(stream *s, u32 v) { s->w[s->at++] = v; if (s->at == BIG) { big_block(s->cv, s->cv, s->w); s->at = 0; } }
NI void finish(stream *s, u32 last) { put(s, last); while (s->at != BIG - BIG / 8) put(s, 0); while (s->at != BIG - 1) put(s, 0); put(s, 8 * s->bytes); }
NI void list_begin(u32 type) { stream *s = &h->list; copy(s->cv, h->big, 2 * BIG); address(s->w, type, x->pair, 0, 0); s->at = 5; s->carry = 0; s->bytes = 4 * BIG + 22; }
NI void list_add(const u32 *v) { stream *s = &h->list; for (int i = 0; i < W; i++) { put(s, s->carry | v[i] >> 16); s->carry = v[i] << 16; } s->bytes += N; }
NI void list_end(u32 *o) { finish(&h->list, h->list.carry | 0x8000); copy(o, h->list.cv, N); }
// The message's two functions, on bytes.
static void start(stream *s) { copy(s->cv, BIG_IV, 2 * BIG); s->at = s->carry = s->bytes = 0; }
NI void feed(stream *s, const void *p, u32 n, u32 mask) { for (const u8 *b = p; n--;) { s->carry = s->carry << 8 | (*b++ ^ mask); if (!(++s->bytes & 3)) put(s, s->carry); } }
NI void end(stream *s, u32 *o) { u32 r = s->bytes & 3; finish(s, (r ? s->carry << (32 - 8 * r) : 0) | 0x80000000 >> 8 * r); for (int i = 0; i < BIG / 2; i++) o[i] = __builtin_bswap32(s->cv[i]); }
NI void message(const struct job *q, const u8 *opt) {   // R into piece[0], the digest into digest
  static const u8 zero[4 * BIG - N]; stream *s = &h->list; u32 d[BIG / 2], r[BIG / 2]; const u8 *prf = x->seeds + N, *pub = prf + N;
  start(s); feed(s, prf, N, 0x36); feed(s, zero, sizeof zero, 0x36); feed(s, opt, N, 0); feed(s, q->pre, q->pre_len, 0); feed(s, q->msg, 32, 0); end(s, d);
  start(s); feed(s, prf, N, 0x5c); feed(s, zero, sizeof zero, 0x5c); feed(s, d, 2 * BIG, 0); end(s, r); from_bytes(x->piece[0], (u8 *)r);
  start(s); feed(s, r, N, 0); feed(s, pub, N, 0); feed(s, q->root, N, 0); feed(s, q->pre, q->pre_len, 0); feed(s, q->msg, 32, 0); end(s, d);
  for (u32 c = 0; c < 32 / BIG; c++) {
    u8 n[4] = {0, 0, 0, c}; start(s); feed(s, r, N, 0); feed(s, pub, N, 0); feed(s, d, 2 * BIG, 0); feed(s, n, 4, 0); end(s, (u32 *)x->digest + 8 * c);
  }
}
