// The functions of Section 11.1 of FIPS 205, for n = 16. Values stay bit-interleaved from one call to the next.
#include "shake.c"
static struct hashes { u32 f[50], p[50]; sponge list; } *FIXED h;
static void to_bytes(u32 *o, const u32 *v) { ul(o, v, W / 2); }
static void from_bytes(u32 *o, const u8 *b) { copy(o, b, N); is(o, o, W / 2); }
static void lane(u32 *s, u32 a, u32 b) { u32 t[2] = {__builtin_bswap32(a), __builtin_bswap32(b)}; is(s, t, 1); }
NI void address(u32 *s, u32 type, u32 pair, u32 values) {   // PK.seed, the first 24 bytes of the address, and the padding after that many values
  static const u32 pad[4] = {0x1f, 0, 0, 0x80000000};
  wipe(s, 200); from_bytes(s, x->seeds + 2 * N); lane(s + W, x->layer, 0); lane(s + W + 2, x->tree[0], x->tree[1]); lane(s + W + 4, type, pair);
  if (values) { is(s + W + 8 + values * W, pad, 1); is(s + 32, pad + 2, 1); }
}
static void hashes_begin(void) {}
NI void call(u32 *o, u32 *s, const u32 *v, u32 n, u32 a, u32 b) { u32 t[8]; lane(s + W + 6, a, b); for (u32 i = 0; i < n; i++) s[W + 8 + i] = v[i]; kfo(t, s, 4); for (int i = 0; i < W; i++) o[i] = t[i]; }
static u32 chain_now;
static void chains_begin(void) { address(h->f, WOTS_HASH, x->pair, 1); address(h->p, WOTS_PRF, x->pair, 1); }
static void chain_begin(u32 *v, u32 i) { chain_now = i; call(v, h->p, x->sk, W, i, 0); }
static void chain(u32 *v, u32 from, u32 to) { for (; from < to; from++) call(v, h->f, v, W, chain_now, from); }
static void fors_begin(void) { address(h->f, FORS_TREE, x->pair, 1); address(h->p, FORS_PRF, x->pair, 1); }
static void fors_leaf(u32 *v, u32 i, u32 *secret) { call(v, h->p, x->sk, W, 0, i); if (secret) copy(secret, v, N); call(v, h->f, v, W, 0, i); }
NI void parent(u32 *o, const u32 *two, u32 type, u32 height, u32 index) { u32 s[50]; address(s, type, type == TREE ? 0 : x->pair, 2); call(o, s, two, 2 * W, height, index); }
NI void list_begin(u32 type) { sp_init(&h->list, SHAKE256); address(h->list.s, type, x->pair, 0); h->list.pos = N + 32; }
NI void list_add(const u32 *v) {
  sponge *s = &h->list;
  for (int i = 0; i < W; i += 2) { s->s[s->pos / 4] ^= v[i]; s->s[s->pos / 4 + 1] ^= v[i + 1]; if ((s->pos += 8) == SHAKE256) { kfa(s->s); s->pos = 0; } }
}
NI void list_end(u32 *o) { sp_end(&h->list, PAD_SHAKE); kfa(h->list.s); copy(o, h->list.s, N); }
NI void message(const struct job *q, const u8 *opt) {
  sponge *s = &h->list; node r; const u8 *prf = x->seeds + N, *pub = prf + N;
  sp_init(s, SHAKE256); sp_absorb(s, prf, N); sp_absorb(s, opt, N); sp_absorb(s, q->pre, q->pre_len); sp_absorb(s, q->msg, 32); sp_end(s, PAD_SHAKE); sp_squeeze(s, r, N); from_bytes(x->piece[0], (u8 *)r);
  sp_init(s, SHAKE256); sp_absorb(s, r, N); sp_absorb(s, pub, N); sp_absorb(s, q->root, N); sp_absorb(s, q->pre, q->pre_len); sp_absorb(s, q->msg, 32); sp_end(s, PAD_SHAKE); sp_squeeze(s, x->digest, 64);
}
