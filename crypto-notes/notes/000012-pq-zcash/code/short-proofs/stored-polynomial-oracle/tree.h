// The oracles H and G from keyed BLAKE3 compressions, and the page tree (Section B).
#include "gf256.h"

typedef struct { u32 w[8]; } D;   // a digest
enum { LEAF = 1, NODE, CAP, PUB, HD, HDP, CAN, INIT, ABS, WIT, G_PIN, G_CAN, G_POS, G_ID, G_COIN };
enum { ROWS, PATHS, CAPS, HANDLE, PINS, POSITIONS, ABSORB, BASE, NCOUNT };
static long calls[NCOUNT]; static int counter = BASE;   // compressions, by what they are for
AI int deq(D a, D b) { return !memcmp(&a, &b, 32); }

typedef struct { int lk, lm, h, c, la, t, s; } Shape;   // k = 2^lk, m = 2^lm, n = 2^h, cap depth c, a = k 2^la
AI u32 code_id(const Shape *p) { return p->lk | p->lm << 5 | p->h << 10 | p->c << 15; }
AI u32 page_id(const Shape *p) { return p->t | p->s << 8 | p->la << 20; }

// One call. The key words hold the chaining value. The other 128 bits hold the position and a second number, the tag and step, and the code shape.
static void call(const u32 *cv, const void *block, u32 pos, u32 id2, u32 tag, u32 id, u32 *out) {
  u32 m[16]; memcpy(m, block, 64); calls[counter]++;
  b3c(cv, m, pos | (u64)id2 << 32, tag, id, out);
}
// A long input is hashed as a chain of 64-byte blocks, the last padded with zeros. The tag and the shape fix its length.
static D chain(u32 tag, u32 id, u32 id2, const void *in, size_t len) {
  D d; u32 o[16]; u8 last[64] = {0}; memcpy(d.w, B3IV, 32);
  for (size_t e = 0; 64 * e < len; e++) {
    const u8 *b = (const u8 *)in + 64 * e;
    if (len - 64 * e < 64) memcpy(last, b, len - 64 * e), b = last;
    call(d.w, b, e, id2, tag, id, o); memcpy(d.w, o, 32);
  }
  return d;
}
static D leaf(const Shape *p, u32 i, const E *row) {
  D d; u32 o[16]; memcpy(d.w, B3IV, 32);
  for (u32 e = 0; e < 1u << (p->lm - 1); e++) call(d.w, row + 2 * e, i, 0, LEAF | e << 8, code_id(p), o), memcpy(d.w, o, 32);
  return d;
}
static D node(const Shape *p, u32 depth, u32 i, D l, D r) {
  D in[2] = {l, r}, d; u32 o[16]; call(B3IV, in, i, 0, NODE | depth << 8, code_id(p), o); memcpy(d.w, o, 32); return d;
}
// The next transcript state, after one digest or up to 64 bytes of data.
static D absorb(D st, u32 tag, u32 step, const void *in, size_t len) {
  u8 b[64] = {0}; u32 o[16]; memcpy(b, in, len); call(st.w, b, step, 0, tag, 0, o); memcpy(st.w, o, 32); return st;
}
// G(label, seed): len bytes, 64 to a call.
static void squeeze(u32 label, u32 sub, D seed, void *out, size_t len) {
  u8 z[64] = {0}; u32 o[16];
  for (size_t e = 0; 64 * e < len; e++) call(seed.w, z, e, sub, label, 0, o), memcpy((u8 *)out + 64 * e, o, len - 64 * e < 64 ? len - 64 * e : 64);
}

// Labels at depth e are kept in groups of 16, word by word, so that 16 nodes are hashed at once. The cap depth is at least 4.
typedef struct { Shape p; E *rows; V *lab[24]; D root; } Tree;
static Tree tree_alloc(Shape p) {
  Tree t = {p}; t.rows = big((size_t)32 << (p.h + p.lm));
  for (int e = p.c; e <= p.h; e++) t.lab[e] = big((size_t)32 << e);
  return t;
}
static D label(const Tree *t, int e, u32 i) { D d; for (int j = 0; j < 8; j++) d.w[j] = ((u32 *)(t->lab[e] + 8 * (i >> 4) + j))[i & 15]; return d; }
static void hash_leaves(Tree *t, u32 from, u32 to) {
  size_t st = (size_t)32 << t->p.lm;
  for (u32 i = from; i < to; i += 16) {
    V m[16], *cv = t->lab[t->p.h] + i / 2, pos = _mm512_add_epi32(IOTA16, _mm512_set1_epi32(i));
    for (int j = 0; j < 8; j++) cv[j] = _mm512_set1_epi32(B3IV[j]);
    for (u32 e = 0; e < 1u << (t->p.lm - 1); e++) b3t16((u8 *)t->rows + i * st + 64 * e, st, m), b3c16(cv, m, pos, LEAF | e << 8, code_id(&t->p), cv, 0);
  }
}
static void hash_nodes(Tree *t) {
  V iv[8], ev = _mm512_add_epi32(IOTA16, IOTA16), od = _mm512_add_epi32(ev, _mm512_set1_epi32(1));
  for (int j = 0; j < 8; j++) iv[j] = _mm512_set1_epi32(B3IV[j]);
  for (int e = t->p.h - 1; e >= t->p.c; e--)
    for (u32 i = 0; i < 1u << e; i += 16) {
      V m[16], *ch = t->lab[e + 1] + i;
      for (int j = 0; j < 8; j++) m[j] = _mm512_permutex2var_epi32(ch[j], ev, ch[8 + j]), m[8 + j] = _mm512_permutex2var_epi32(ch[j], od, ch[8 + j]);
      b3c16(iv, m, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(i)), NODE | e << 8, code_id(&t->p), t->lab[e] + i / 2, 0);
    }
  D *cap = malloc(32 << t->p.c);
  for (u32 i = 0; i < 1u << t->p.c; i++) cap[i] = label(t, t->p.c, i);
  t->root = chain(CAP, code_id(&t->p), 0, cap, 32 << t->p.c); free(cap);
}
static void tree_hash(Tree *t) { hash_leaves(t, 0, 1u << t->p.h); hash_nodes(t); }   // for rows filled in any way
// Com(w): encode one coset of k points at a time, and hash its rows while they are in cache.
static void tree_build(Tree *t, const E *w) {
  u32 k = 1u << t->p.lk; size_t K = (size_t)k << t->p.lm;
  for (u32 b = 0; b < 1u << t->p.h; b += k) {
    E *a = t->rows + ((size_t)b << t->p.lm);
    memcpy(a, w, 32 * K); ntt(a->w, t->p.lk, 4u << t->p.lm, b); hash_leaves(t, b, b + k);
  }
  hash_nodes(t);
}
static D pub(const E *v, size_t K) { return chain(PUB, K, 0, v, 32 * K); }
