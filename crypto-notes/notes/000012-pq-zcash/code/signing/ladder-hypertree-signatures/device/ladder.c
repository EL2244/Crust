// The signer of reference/src/guarded.rs on the device, for the main set (-DSHARE: with shared roots).
// aux holds the level at which to stop plus one (0: key generation), the path, the public key and the token. The noise keys the gate.
// -DVECTOR, -DTRIES and -DCALLS are the firmware's constants. With -DPAR (eight words) the fingerprint is stored, and passes are not padded.
#include "signer.h"
#include "kernels.h"
#ifndef SHARE
#define SHARE 0
#endif
enum { NODE = 8, MSG, PRF, KDF = 12, TAG, LAYERS = 13, G0 = 8, CHUNK = 512, MAX_TAGS = 76 };
typedef u32 dg[8], label[4], blk[16];
typedef u32 __attribute__((aligned(1), may_alias)) u32u;
static const blk C = {0xf3bcc908, 0x6a09e667, 0x84caa73b, 0xbb67ae85, 0xfe94f82b, 0x3c6ef372, 0x5f1d36f1, 0xa54ff53a, 0xade682d1, 0x510e527f, 0x2b3e6c1f, 0x9b05688c, 0xfb41bd6b, 0x1f83d9ab, 0x137e2179, 0x5be0cd19};
static const dg Z;
#define APART __attribute__((noinline))   // keeps stack frames short
struct set { u8 d, walk, h[11]; };
static const struct set MAIN = {11, 75, {10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5}}, SHORT = {3, 8, {2, 3, 2}};
struct request { u32 stop; dg path, ak, tau, m; };
struct gate { dg key, state; struct request m0; u32 mode, fill, pairs, ok; label tags[MAX_TAGS]; u32 buf[CHUNK / 4]; };
enum { KEEP, SEND, FOLD };
struct stream { u32 pre[STREAM_WORDS], buf[21], at, n; };
struct work {
  struct gate g; struct request q; const struct set *s; u32 calls, left, pid[3];
  dg top, kr, km, ks[12], lk[11], fold; label four[4]; u16 pattern[LAYERS + 1]; struct stream x;
  union { label walk[256]; struct { u64 l[32], e[16][8]; blk st[5]; }; };
};
u32 signer_work[(sizeof(struct work) + 7) / 8 * 2] __attribute__((aligned(8)));
const u32 signer_work_len = sizeof signer_work, signer_key_len = 32;
#define w ((struct work *)signer_work)
static inline void move(u32 *d, const u32 *s, u32 n) { while (n--) *d++ = *s++; }
static inline void put(u32 *d, const u32 *s) { d[0] = s[0]; d[1] = s[1]; d[2] = s[2]; d[3] = s[3]; }

static void h(u32 *o, u32 tag, u32 row, u32 addr, const u32 *k, const u32 *m) { u32 t[2] = {addr, tag << 22 | row << 12}; w->calls++; b3_digest(o, k, m, t); }
static APART void h3(u32 *o, u32 tag, u32 row, const u32 *k, const u32 *a, const u32 *b) { blk m; move(m, a, 8); move(m + 8, b, 8); h(o, tag, row, 0, k, m); }
static APART void two(u32 *a, u32 *b, u32 row, const u32 *k, const u32 *m) { blk o; w->calls++; b3_compress(o, k, m, 0, KDF << 22 | row << 12, B3_LF(64, 27 | B3_WIDE)); if (a) move(a, o, 8); if (b) move(b, o + 8, 8); wipe(o, 64); }
static u32 bits(const u32 *d, u32 at, u32 n) { u64 x = d[at / 32] | (at < 224 ? (u64)d[at / 32 + 1] << 32 : 0); return x >> at % 32 & ((1u << n) - 1); }

// The gate
static void context(const u32 *a, const u32 *b) { h3(w->g.state, KDF, 9, w->g.state, a, b); }
static APART void fold(u32 n) { blk x; move(x, C, 16); move(x, w->four[0], 4 * n); h(w->fold, KDF, 10, (w->g.pairs - 1) / 4, w->fold, x); }   // the fingerprint hashes its tags
static void end(void) {
  struct gate *g = &w->g; u32 n = g->fill, j = g->pairs++; dg st; blk b;
  wipe((u8 *)g->buf + n, CHUNK - n); move(st, g->state, 8); g->fill = 0;
  for (u32 i = 0; 64 * i < n; i++) { for (u32 q = 0; q < 16; q++) b[q] = C[q] ^ g->buf[16 * i + q]; h(st, TAG, j, n << 8 | i, st, b); }
  if (g->mode == FOLD) { put(w->four[j % 4], st); if (j % 4 == 3) fold(4); return; }
  if (j >= MAX_TAGS) { g->ok = 0; return; }
  if (g->mode == KEEP) { put(g->tags[j], st); return; }
  if (differ(g->tags[j], st, 16)) g->ok = 0;
  if (g->ok) port_send(g->buf, n);
}
static u8 *room(u32 n) { if (w->g.fill + n > CHUNK) end(); u8 *p = (u8 *)w->g.buf + w->g.fill; w->g.fill += n; return p; }
static u8 *bytes(u8 *p, const u32 *x, u32 words) { while (words--) *(u32u *)p = *x++, p += 4; return p; }
static u8 *off(u8 *p, const u32 *b, u32 n, u32 c) { for (u32 q = 0; q < n; q++) if (q != c) p = bytes(p, b + 4 * q, 4); return p; }

// Rows. A key holds the secret or counter, the low part of the index and the key's identifier.
static inline void index(u32 *k, u64 i) { k[4] = (u32)i << 8; k[5] = (u32)i >> 24 | w->pid[2] << 8; k[6] = w->pid[0]; k[7] = w->pid[1]; }
#define UP(k, n) (NODE << 22 | (k) << 17 | (n) << 8)
#define BOTTOM(j, v) (NODE << 22 | 1 << 21 | (j) << 14 | (v) << 6)
static APART void public_row(u32 *o, u32 hi, u32 counter, u64 i, const u32 *b, u32 full) {
  dg k = {counter}; u32 t[2] = {i >> 32, hi}; index(k, i); w->calls++; if (full) b3_digest(o, k, b, t); else b3_label(o, k, b, t);
}
static void name(u32 *m, u32 l, u64 i) { move(m, C, 16); move(m, w->pid, 2); m[2] = w->pid[2] | l << 24; m[3] = 0; m[4] = i; m[5] = i >> 32; m[6] = m[7] = m[8] = m[9] = 0; }
static APART void split(u32 *a, u32 *b, const u32 *k, u32 l, u64 at) { blk m; name(m, l, at); two(a, b, 3, k, m); }
static void open_stream(const u32 *k, u32 l, u64 at) { blk m; name(m, l, at); stream_pre(w->x.pre, k, m, 64, 27); w->x.at = 80; w->x.n = 0; }
static inline void next(u32 *k) {   // 17 bytes
  struct stream *x = &w->x;
  if (x->at > 63) { put(x->buf, x->buf + 16); w->calls++; b3_stream(x->buf + 4, x->pre, x->n++); x->at -= 64; }
  const u8 *s = (u8 *)x->buf + x->at; x->at += 17;
  for (u32 j = 0; j < 4; j++) k[j] = ((const u32u *)s)[j];
  k[4] = (k[4] & ~255) | s[16];
}
static u8 *secret(u8 *p, const u32 *k) { p = bytes(p, k, 4); *p = k[4]; return p + 1; }

// The code: the blocks of a layer from the labels of the layer below. s(z)/s(2) is 1, 6, 28, 120 at z = 2, 4, 8, 16.
static inline __attribute__((always_inline)) u64 times(u64 a, const u32 c) { u64 r = c & 1 ? a : 0; u32 t = 0;
#pragma unroll
  for (int n = 1; n < 8; n++) if (c >> n & 1) r ^= a << n, t ^= a >> (64 - n);
  return r ^ (t ^ t << 1 ^ t << 3 ^ t << 4); }
static APART void encode2(u64 (*e)[8], const u64 *l) { for (int i = 0; i < 8; i++) { u64 d = l[i] ^ l[8 + i], b = l[i] ^ times(d, 16); e[0][i] = b; e[1][i] = b ^ d; b ^= times(d, 2); e[2][i] = b; e[3][i] = b ^ d; } }
#define PAIR(t) b = a ^ times(c, 16 + 2 * t); e[2 * t][i] = b; e[2 * t + 1][i] = b ^ c;
static APART void encode4(u64 (*e)[8], const u64 *l) {
  for (int i = 0; i < 8; i++) {
    u64 c = l[i] ^ l[8 + i], c3 = l[24 + i] ^ l[16 + i] ^ c, c2 = l[16 + i] ^ l[i] ^ times(c ^ c3, 2), a = l[i] ^ times(c2, 120), b, p = times(c2, 6), q = times(c3, 6);
    c ^= times(c3, 120);
    PAIR(0) a ^= c2; c ^= c3; PAIR(1) a ^= p; c ^= q; PAIR(3) a ^= c2; c ^= c3; PAIR(2) a ^= times(c2, 28); c ^= times(c3, 28);
    PAIR(6) a ^= c2; c ^= c3; PAIR(7) a ^= p; c ^= q; PAIR(5) a ^= c2; c ^= c3; PAIR(4)
  } }

static u32 shared(u32 k) { return SHARE && k && w->s->h[k] >= 3 && w->s->h[k] & 1; }
static u32 below(u32 k) { u32 n = 0; while (k < w->s->d) n += w->s->h[k++]; return n; }
static u32 width(u32 j) { return j < 3 ? 4 : j == 3 ? 8 : 16; }
// The nodes that digest y opens, as a mask for each layer; 0 if y is not valid
static u32 pattern(u32 k, u64 at, const u32 *y) {
  if (y[0] & (shared(k) ? 7 : 3)) return 0;
  for (u32 j = 1, a = 2; j <= LAYERS; j++) {
    u32 n = j < 3 ? 2 : j == 3 ? 3 : 4, m = 0;
    for (u32 i = j < 3 ? j : 4; i--; a += n) { u32 b = 1 << bits(y, a, n); if (m & b) return 0; m |= b; }
    w->pattern[j] = m;
  }
  if (shared(k)) w->pattern[1] = 1 << (2 * (at & 1) | w->pattern[1] >> 2);
  return 1;
}
// XORs the block of the ladder's root into root. On the path, each secret node gives one item.
static void ladder(u32 *root, u32 k, const u32 *key, u64 at, u32 path) {
  dg x; u32 t[2] = {at >> 32}, *l = (u32 *)w->l; open_stream(key, k, at); index(x, at);
  for (u32 j = LAYERS; j; j--) {
    if (j == 1) move((u32 *)w->e[0], l, 16); else if (j == 2) encode2(w->e, w->l); else if (j < LAYERS) encode4(w->e, w->l);
    for (u32 i = 0; i < width(j); i++) {
      if (j == 1 && shared(k) && i >> 1 != (at & 1)) continue;
      next(x); t[1] = UP(k, j << 4 | i); w->calls++; b3_label(l + 4 * i, x, j == LAYERS ? C : (u32 *)w->e[j > 1 ? i : 0], t);
      if (path) { if (w->pattern[j] >> i & 1) secret(room(17), x); else bytes(room(16), l + 4 * i, 4); }
      if (j == 1) for (u32 q = 4 * i; q < 4 * i + 4; q++) root[q] ^= l[q];
    }
  }
  wipe(x, 32);
}
// Slot taken at selector depth j, the address of that node, and its number of children
static u32 step(u32 k, u64 at, u32 j, u32 n, u64 *a, u32 *arity) {
  u32 lo = 2 * (n - 1 - j) + shared(k), hi = lo + 2 < w->s->h[k] ? lo + 2 : w->s->h[k];
  *a = at >> hi << hi; *arity = 1 << (hi - lo); return (at & ((1 << hi) - 1)) >> lo;
}
// Leaves the block of the segment's topmost node in st[0]. Returns its slot on the path and its number of children.
static u32 tree(u32 k, u64 pre, u32 path, u64 target) {
  u32 sh = shared(k), hk = w->s->h[k], n = (hk - sh + 1) / 2, top = 0;
  for (u32 j = 0; j < n; j++) move(w->st[j], C, 16);
  for (u32 i = 0; i < 1u << (hk - sh); i++) {
    u64 a0 = pre << hk | i << sh, a, ta; blk b = {0}; label l; u32 here = 0, ar;
    for (u64 at = a0; at <= a0 + sh; at++) {
      dg key; u32 on = path && at == target; here |= on;
      if (!on) split(key, 0, w->ks[k], k, at);
      ladder(b, k, on ? w->lk[k] : key, at, on); wipe(key, 32);
    }
    if (here && sh) bytes(room(32), b + 8 * (1 - (target & 1)), 8);
    public_row(l, UP(k, 0), 0, a0, b, 0);
    if (!path) bytes(room(16), l, 4);
    for (u32 j = n; j--;) {
      u32 c = step(k, a0, j, n, &a, &ar); put(w->st[j] + 4 * c, l);
      if (c + 1 < ar) break;
      if (path) { u32 tc = step(k, target, j, n, &ta, &ar); if (ta == a) { if (j) off(room(16 * (ar - 1)), w->st[j], ar, tc); else top = tc | ar << 8; } }
      if (j) public_row(l, UP(k, 256 + j), 0, a, w->st[j], 0);
    }
  }
  return top;
}
// The walk, one layer overwriting the one below it. Leaves the block of its head in b.
static u32 digit(const u32 *d, u32 j) { return bits(d, G0 + below(0) + 2 * (j - 1), 2); }
static APART void bottom(u32 *b, u64 idx, const u32 *d) {
  dg x; u32 t[2] = {idx >> 32}, n = w->s->walk; open_stream(w->ks[w->s->d], w->s->d, idx); index(x, idx); move(b, C, 16);
  for (u32 i = n;; i--) {
    u32 sh = 2 * (i % 4), want = 0, m = i < 4 ? i : 4;
    for (u32 k = 0; k < m; k++) want |= digit(d, i - k) << 2 * k;
    for (u32 q = 0; q < 1u << 2 * m; q++) {
      u32 v = i < 4 ? q : q >> 2 | (q & 3) << 6, at = 0;
      for (u32 k = 0; k < m; k++) at |= (v >> 2 * k & 3) << 2 * ((i - k - 1) % 4);
      if (i < n && (i < 4 || !(q & 3))) for (u32 c = 0; c < 4; c++) put(b + 4 * c, w->walk[(at & ~(3 << sh)) | c << sh]);
      if (!i) { wipe(x, 32); return; }
      next(x);
      if (v == want) { u8 *p = room(i < n ? 65 : 17); secret(i < n ? off(p, b, 4, digit(d, i + 1)) : p, x); }
      t[1] = BOTTOM(i, v); w->calls++; b3_label(w->walk[at], x, b, t);
    }
  }
}

static APART void keys(const u32 *seed, const u32 *path, const u32 *id) {
  dg sk, p; move(p, path, 6); p[6] = 1; p[7] = 0; h3(sk, KDF, 7, seed, id, p);
  two(w->top, w->kr, 1, sk, C); two(w->km, p, 2, sk, C); move(w->pid, p, 2); w->pid[2] = p[2] & 0xffffff; wipe(sk, 32);
}
static APART void set_id(u32 *id) {
  blk t = {0x6c2d7170, 0x65646461, 0x72, 0, 47 | 176 << 8 | 2 << 16 | 4 << 24, 75 | G0 << 8 | 11 << 16 | LAYERS << 24, 0, 0, 0, 0, 0, 0, 0x04040201, 0x04040404, 0x04040404, 4};
  copy(t + 8, MAIN.h, 11); h(id, KDF, 0, 0, C, t); h(id, KDF, 0, 1, id, C);
}
static APART void generate(void) {
  dg ak, id; move(w->ks[0], w->top, 8); tree(0, 0, 0, 0); public_row(ak, UP(0, 256), 0, 0, w->st[0], 0);
  set_id(id); if (SHARE) h3(id, KDF, 11, id, Z, Z);
  move(ak + 4, w->pid, 2); ak[6] = w->pid[2] | 1 << 24; ak[7] = id[0];
  bytes(room(32), ak, 8); h3(id, KDF, 5, w->km, ak, ak); bytes(room(32), id, 8); end();
}
static inline u32 more(void) { return --w->left; }
static void sign(const u32 *ak, const u32 *m, u32 stop) {
  dg r, d, y; blk b; u32 depth = w->s->d;
  move(b, ak, 8); move(b + 8, m, 8); h(r, KDF, 6, 0, w->kr, b);
  for (r[6] = 0;; r[6]++) { h(d, MSG, 0, 0, r, b); if (!more()) return; if (!(d[0] & ((1 << G0) - 1))) break; }
  context(d, r); bytes(room(32), r, 8);
  u32 all = below(0); u64 idx = bits(d, G0, all < 30 ? all : 30) | (all > 30 ? (u64)bits(d, G0 + 30, all - 30) << 30 : 0);
  move(w->ks[0], w->top, 8);
  for (u32 k = 0; k < depth; k++) split(w->lk[k], w->ks[k + 1], w->ks[k], k, idx >> below(k + 1));
  for (u32 k = depth; k > stop; k--) {
    u64 pre = idx >> below(k); u32 top, c, *head = k == depth ? b : w->st[0];
    if (k == depth) bottom(b, idx, d), top = digit(d, 1) | 4 << 8; else top = tree(k, pre, 1, idx >> below(k + 1));
    for (c = 0;; c++) {
      public_row(y, k == depth ? BOTTOM(0, 0) : UP(k, 256), c, k == depth ? pre : pre << w->s->h[k], head, 1);
      if (!more()) return;
      if (pattern(k - 1, pre, y)) break;
    }
    dg z = {c}; context(y, z); bytes(off(room(16 * (top >> 8) - 12), head, top >> 8, top & 255), z, 1);
  }
  u64 at = idx >> below(stop + 1); ladder(b, stop, w->lk[stop], at, 1);
  if (shared(stop)) { wipe(b, 64); split(y, 0, w->ks[stop], stop, at ^ 1); ladder(b, stop, y, at ^ 1, 0); bytes(room(32), b + 8 * (~at & 1), 8); wipe(y, 32); }
  end();
}
// The builder's output on a public seed, with short trees
static void fingerprint(u32 *par) {
#ifdef PAR
  move(par, (const dg){PAR}, 8);
#else
  struct gate *g = &w->g; u32 mode = g->mode; dg id, seed = {VECTOR}, ak = {VECTOR, 0, VECTOR};
  static const blk structure = {NODE, 0, MSG, 0, PRF, 0, KDF, 0, 27, 0, 16, 0, SHARE ? 0x7fe : 0};
  set_id(id); h(id, KDF, 12, 0, id, structure);
  w->s = &SHORT; w->left = -1; keys(seed, Z, id); move(ak + 4, w->pid, 3); h3(w->fold, KDF, 5, w->km, ak, ak);
  move(g->state, id, 8); g->mode = FOLD; g->fill = g->pairs = 0; sign(ak, Z, 0);
  if (g->pairs % 4) fold(g->pairs % 4);
  g->mode = mode; move(par, w->fold, 8);
#endif
}
static void pass(const struct sign_in *in, u32 mode) {
  struct gate *g = &w->g; struct request *q = &w->q; dg par, t;
  w->calls = 0; g->mode = mode; fingerprint(par);
  w->s = &MAIN; w->left = TRIES; keys(in->seed, q->path, par);
  if (q->stop) move(q->m, in->msg, 8);
  move(g->state, g->key, 8); g->fill = g->pairs = 0;
  if (mode == SEND && differ(q, &g->m0, sizeof *q)) g->ok = 0;
  context(q->path, q->ak); context(q->tau, q->m); wipe(t, 32); move(t, w->pid, 3); t[4] = q->stop; context(par, t);
  if (!q->stop) return generate();
  h3(t, KDF, 5, w->km, q->ak, q->ak);
  if (q->stop <= MAIN.d && !differ(t, q->tau, 32)) sign(q->ak, q->m, q->stop - 1); else w->left = 0;   // no tries left: refused
#ifndef PAR
  while (w->calls < CALLS) h(t, 0, 0, 0, Z, C);
#endif
}
u32 signer_sign(const struct sign_in *in) {
  if (in->aux_len != 100) return 1;
  wipe(w, sizeof *w); copy(&w->q, in->aux, 100);
  if (w->q.stop) move(w->q.m, in->msg, 8);
  copy(&w->g.m0, &w->q, sizeof w->q); move(w->g.key, in->noise, 8); w->g.ok = 1;
  pass(in, KEEP); pass(in, SEND); COUNT(w->calls);
  u32 r = !w->g.ok || !w->left; wipe(w, sizeof *w); return r;
}
void signer_key(const u32 *seed, u8 *key) { wipe(key, 32); }   // keys come from a request with level 0
u32 signer_kat(void) { return 0; }                             // the fingerprint takes its place
