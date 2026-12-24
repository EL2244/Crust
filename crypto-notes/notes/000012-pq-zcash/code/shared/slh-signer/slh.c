// SLH-DSA (FIPS 205) in pure mode. Under signer.h it is deterministic, with an empty context.
//   N, FULL, LAYERS, A, TREES   the standard's n, h, d, a and k     SHAKE  1 for the SHAKE sets
//   PASSES  2: pass A keeps a tag of each piece of the signature, and pass B sends a piece once its tag is the same
//           1, for comparison only: it sends as it goes, and tests the root last
//   PLAIN_C the SHA-2 sets without assembly
//   LANE    in place of signer.h, the two calls of lane.h, which take a key, a context and opt_rand and work on the stack,
//           or in signer_work from byte LANE_AT on
// The three seeds are the first 3n bytes of BLAKE3 of the seed. The host supplies PK.root in aux, and pass A tests it before anything is sent.
#include "signer.h"
#ifdef LANE
#define FIXED
#else
#define FIXED const
#endif
#define NI static __attribute__((noinline))
#define W (N / 4)
#define LEN (2 * N + 3)
#define HT (FULL / LAYERS)
#define MD ((TREES * A + 7) / 8)
#define TB ((FULL - HT + 7) / 8)
#define LB ((HT + 7) / 8)
#define MAXH (A > HT ? A : HT)
enum { WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF };
typedef u32 node[W];   // in the form that the hash works on
static struct work {
  u8 seeds[3 * N]; node sk, root; u32 layer, tree[2], pair;
  node piece[LEN + HT], stack[MAXH + 1]; u8 digit[LEN], digest[64];
  u32 tags[TREES + LAYERS + 1][2], count, pass, bad;
} *FIXED x;
struct job { const u8 *seed, *root, *opt, *pre; u32 pre_len; const u32 *msg; };   // pre: the bytes 0 and |ctx|, then ctx
#if SHAKE
#include "hash_shake.h"
#else
#include "hash_sha2.h"
#endif
struct all { struct work w; struct hashes h; };
#ifndef LANE
u32 signer_work[(sizeof(struct all) + 3) / 4]; const u32 signer_work_len = sizeof signer_work, signer_key_len = 2 * N;
static struct work *const x = &((struct all *)signer_work)->w; static struct hashes *const h = &((struct all *)signer_work)->h;
#endif
static void clear(void) { wipe(x, sizeof(struct all)); }

// A piece of n values is done, and it leads to the value top.
NI void emit(u32 n, const u32 *top) {
  if (PASSES == 2) {
    u32 cv[8], *t = x->tags[x->count++]; copy(cv, B3_IV, 32); copy(cv, top, N);
    for (u32 i = 0; i < n * W; i += 16) { u32 m[16] = {0}; copy(m, x->piece[0] + i, n * W - i < 16 ? 4 * (n * W - i) : 64); b3_short(cv, cv, m, i, B3_LF(64, 0)); }
    if (!x->pass) { copy(t, cv, 8); return; }
    x->bad |= differ(t, cv, 8);
  }
  if (x->bad) return;
  for (u32 i = 0; i < n; i++) to_bytes(x->piece[i], x->piece[i]);
  port_send(x->piece, n * N);
}
NI void wots_leaf(u32 *out, u32 leaf, u32 signing) {
  x->pair = leaf; chains_begin(); list_begin(WOTS_PK);
  for (u32 i = 0; i < LEN; i++) {
    node v; chain_begin(v, i);
    if (signing) { u32 d = x->digit[i]; chain(v, 0, d); copy(x->piece[i], v, N); chain(v, d, 15); } else chain(v, 0, 15);
    list_add(v);
  }
  list_end(out);
}
// The root of a tree, with the path of leaf at in path. FORS trees are numbered on from base.
NI void tree(u32 *out, u32 height, u32 fors, u32 base, u32 at, node *path) {
  u32 top = 0;
  for (u32 i = 0; i < 1u << height; i++) {
    u32 *v = x->stack[top], z = 0;
    if (fors) fors_leaf(v, base + i, i == at ? x->piece[0] : 0); else wots_leaf(v, i, i == at);
    for (u32 j = i;; j >>= 1) {
      if ((j ^ 1) == at >> z) copy(path[z], x->stack[top], N);
      if (!(j & 1)) break;
      top--; z++; parent(x->stack[top], x->stack[top], fors ? FORS_TREE : TREE, z, (base + i) >> z);
    }
    top++;
  }
  copy(out, x->stack[0], N);
}
NI void digits(const u32 *v) {
  node t; u8 *b = (u8 *)t; u32 sum = 0; to_bytes(t, v);
  for (int i = 0; i < 2 * N; i++) { u32 d = b[i / 2] >> (i & 1 ? 0 : 4) & 15; x->digit[i] = d; sum += 15 - d; }
  for (int i = 0; i < 3; i++) x->digit[2 * N + i] = sum >> (8 - 4 * i) & 15;
}
NI void load(const u8 *seed) {
#ifdef LANE
  copy(x->seeds, seed, 3 * N);
#else
  b3_state *s = (b3_state *)x->piece; b3_init(s, 0, 0); b3_update(s, seed, 32); b3_final(s, x->seeds, 3 * N);
#endif
  from_bytes(x->sk, x->seeds); hashes_begin();
}
NI void public_key(const u8 *seed, u8 *key) {
  node r; clear(); load(seed); x->layer = LAYERS - 1; tree(r, HT, 0, 0, -1, 0);
  to_bytes(r, r); copy(key, x->seeds + 2 * N, N); copy(key + N, r, N); clear();
}
NI void pass(const struct job *q) {
  node v; u8 *g = x->digest; u64 t = 0; u32 leaf = 0, bits = 0, have = 0;
  load(q->seed); x->count = 0;
  message(q, q->opt ? q->opt : x->seeds + 2 * N); emit(1, x->piece[0]);
  for (int i = 0; i < TB; i++) t = t << 8 | g[MD + i];
  for (int i = 0; i < LB; i++) leaf = leaf << 8 | g[MD + TB + i];
  t &= ~0ull >> (64 - FULL + HT); leaf &= (1 << HT) - 1;
  x->layer = 0; x->tree[0] = t >> 32; x->tree[1] = t; x->pair = leaf; fors_begin(); list_begin(FORS_ROOTS);
  for (u32 i = 0; i < TREES; i++) {
    while (have < A) { bits = bits << 8 | *g++; have += 8; }
    have -= A; tree(v, A, 1, i << A, bits >> have & ((1 << A) - 1), x->piece + 1); list_add(v); emit(A + 1, v);
  }
  list_end(v);
  for (u32 l = 0; l < LAYERS; l++) {
    x->layer = l; x->tree[0] = t >> 32; x->tree[1] = t; digits(v); tree(v, HT, 0, 0, leaf, x->piece + LEN);
    if (l == LAYERS - 1) { from_bytes(x->root, q->root); x->bad |= differ(x->root, v, N); }
    emit(LEN + HT, v); leaf = t & ((1 << HT) - 1); t >>= HT;
  }
}
NI u32 sign(const struct job *q) {
  clear(); pass(q);
  if (PASSES == 2) { if (x->bad) return clear(), 2; MARK(11); wipe(x, (u8 *)x->tags - (u8 *)x); wipe(h, sizeof *h); x->pass = 1; pass(q); }
  u32 bad = x->bad; clear(); return bad ? 3 : 0;
}
#ifdef LANE
#include "lane.h"
#ifdef LANE_AT
#define ROOM struct all *a = (struct all *)(signer_work + LANE_AT / 4)
#else
#define ROOM struct all room, *a = &room
#endif
void lane_key(u8 *pk, const u8 *sk_seed, const u8 *pk_seed) {
  ROOM; u8 s[3 * N] = {0}; x = &a->w; h = &a->h; copy(s, sk_seed, N); copy(s + 2 * N, pk_seed, N); public_key(s, pk); wipe(s, N);
}
u32 lane_sign(const u8 *sk, const u8 *ctx, const u8 *msg, const u8 *rnd) {
  ROOM; u8 pre[10] = {0, 8}; struct job q = {sk, sk + 3 * N, rnd, pre, 10, (const u32 *)msg};
  x = &a->w; h = &a->h; copy(pre + 2, ctx, 8); return sign(&q);
}
#else
static const u32 zero[8];
void signer_key(const u32 *seed, u8 *key) { public_key((const u8 *)seed, key); }
u32 signer_sign(const struct sign_in *in) {
  u8 root[N]; struct job q = {(const u8 *)in->seed, root, 0, (const u8 *)zero, 2, in->msg};
  if (in->aux_len != N) return 1;
  copy(root, in->aux, N); return sign(&q);   // read once, so that the root in the digest is the root that is tested
}
#include "kat_answers.h"
// Known-answer test: the top tree for the zero seed, a message digest and one FORS tree.
u32 signer_kat(void) {
  static const u32 want[W] = KAT_ANSWER; u32 k[2 * W]; node v; struct job q = {0, (u8 *)(k + W), 0, (const u8 *)zero, 2, zero};
  signer_key(zero, (u8 *)k); load((const u8 *)zero); message(&q, (u8 *)k); fors_begin(); tree(v, A, 1, 0, -1, 0); to_bytes(v, v);
  for (int i = 0; i < W; i++) v[i] ^= k[W + i] ^ ((u32 *)x->digest)[i];
  clear(); return differ(v, want, N);
}
#endif
