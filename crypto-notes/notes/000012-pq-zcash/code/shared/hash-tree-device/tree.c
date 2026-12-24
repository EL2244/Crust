// The two hash-tree signers on the device: -DSET=128 is the 17 kB signer, -DSET=192 the default one. -DPASSES=2 or 3.
// Each pass derives everything from the seed. The first keeps a digest of each chunk of the signature, the others compare, and the last sends.
#include "signer.h"
#if SET == 128
#include <kernels128.h>
#define TEST_ANSWER {0x8df71d69, 0xd1ae780a, 0xfbcf0006, 0xa82aeec7, 0x47049abd, 0xff7e381a, 0x94c01a20, 0x7e83e132}
enum { N = 4, V = 64, D = 71, K = 23, SPLIT = 59, STRIDE = 512, GROUP = 23, TOP = 4, BYTES = 16736 };
static const u8 HEIGHT[12] = {4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5};
#else
#include <kernels192.h>
#define TEST_ANSWER {0x850d317d, 0x4f17cb1f, 0xd968ccb9, 0xff9372e5, 0xce5bf803, 0x5f0dd2ba, 0xb11b5037, 0x5b5ef810}
enum { N = 6, V = 77, D = 84, K = 26, SPLIT = 39, STRIDE = 1024, GROUP = 13, TOP = 5, BYTES = 29436 };
static const u8 HEIGHT[12] = {5, 5, 6, 5, 5, 6, 5, 5, 6, 5, 5, 6};
#endif
#ifndef LEDGER_ID
#define LEDGER_ID TEST_ID   // another identifier needs its own KNOWN_ANSWER, which -DSHOW_ANSWER sends
#define KNOWN_ANSWER TEST_ANSWER
#endif
#ifdef STAGES   // marks inside the signer, for fault runs
#define STAGE MARK
#else
#define STAGE(x)
#endif
#define PAIRS (SET == 192)   // trees end in the pair below the root
#define AD(s, l, r) ((s) + 16 * (l) + ((r) << 14))
#define SHAPE(bytes, flags) (((bytes) + 63) / 64 << 16 | (flags) << 8 | (((bytes) - 1) % 64 + 1))
enum { LAST = B3_END | B3_ROOT, CHUNK = 64, CHUNKS = (BYTES + 4 * CHUNK - 1) / (4 * CHUNK), STARTS = (V * N + 15) / 16, BATCH = 32 };
enum { KEEP, COMPARE, SEND, QUIET };
static const u32 id[8] = LEDGER_ID;

struct work {
  u32 k[16], cv[8];                    // K1, K2; the state after P | id
  u32 ends[4 + 16 * STARTS + 16];      // a one-time key's chains, after room for an address
  u32 stack[9 * N], path[8 * N], below[2 * N], y[8], block[16];
  u32 chain[3 * CHAIN0_WORDS], pre[SEARCH_WORDS > STREAM_WORDS ? SEARCH_WORDS : STREAM_WORDS], node[NODE_WORDS], secret[SECRET_WORDS];
#if !PAIRS
  u32 top[N << TOP], vk[8];            // the leaves of layer 0
#endif
  u32 chunk[CHUNK], fill, at, mode, failed, running[8], kept[4 * CHUNKS];
};
u32 signer_work[sizeof(struct work) / 4];
const u32 signer_work_len = sizeof signer_work, signer_key_len = 32;
#define w ((struct work *)signer_work)

static inline void move(u32 *d, const u32 *s, u32 n) { while (n--) *d++ = *s++; }
static inline void value(u32 *d, const u32 *s) { for (u32 i = 0; i < N; i++) d[i] = s[i]; }

// Output
static void flush(void) {
  u32 *kept = w->kept + 4 * w->at++, bytes = 4 * w->fill;
  wipe(w->chunk + w->fill, 4 * CHUNK - bytes); w->fill = 0;
  b3_absorb(w->running, w->running, w->chunk, SHAPE(4 * CHUNK, 0));
  if (w->mode == KEEP) { move(kept, w->running, 4); return; }
  w->failed |= differ(kept, w->running, 16);
  if (w->mode != SEND || w->failed) return;
  w->failed |= differ(w->running, kept, 16);
  if (!w->failed) port_send(w->chunk, bytes);
}
static void emit(const u32 *p, u32 n) {
  if (w->mode == QUIET) { while (n--) w->running[w->fill++ & 7] ^= *p++; return; }
  u32 f = w->fill;
  while (n--) { w->chunk[f++] = *p++; if (f == CHUNK) { w->fill = f; flush(); f = 0; } }
  w->fill = f;
}

// Lambda(key; w->block): stream_open, then b3_stream on w->pre
static void stream_open(const u32 *key) {
  u32 cv[8]; b3_absorb(cv, key, w->block, SHAPE(64, B3_KEYED | B3_START)); stream_pre(w->pre, cv, 0, 8, B3_KEYED | LAST); wipe(cv, 32);
}
static void secrets_open(u64 first, u32 ad) { wipe(w->block, 64); w->block[0] = first; w->block[1] = first >> 32; w->block[2] = ad; stream_open(w->k); }
static void derive(const u32 *seed, u32 *P) {   // P gets 16 words, of which 8 count
  wipe(w->block, 32); move(w->block + 8, id, 8);
  w->block[2] = AD(11, 0, 0); stream_open(seed); b3_stream(w->k, w->pre, 0, 1);
  w->block[2] = AD(11, 0, 1); stream_open(seed); b3_stream(P, w->pre, 0, 1);
  move(w->block, P, 8); b3_absorb(w->cv, B3_IV, w->block, SHAPE(64, B3_START));
}
// H on a long input at p, whose first four words take the address. The rest of the last block must be zero.
static void hash(u32 *out, u32 *p, u64 first, u32 ad, u32 words) {
  p[0] = first; p[1] = first >> 32; p[2] = ad; p[3] = 0; b3_absorb(w->y, w->cv, p, SHAPE(16 + 4 * words, LAST)); value(out, w->y);
}

// One step of a tree walk from left to right: leaf j is on top of the stack. Stops below height h, and keeps the siblings of leaf pos.
static u32 *climb(u32 *top, u32 j, u32 pos, u32 h, u64 first, u32 l, u32 fors) {
  for (u32 i = 0;; i++) {
    if ((j >> i ^ 1) == pos >> i) value(w->path + N * i, top);
    if (!(j >> i & 1) || i + 1 == h) return top + N;
    top -= N;
    if (fors) b3_node(top, w->node, AD(6, i + 1, fors + (j >> (i + 1))) - (1 << 14), top);
    else { u64 a = (first + j) >> (i + 1); u32 m[2] = {a, a >> 32}; node_pre(w->node, w->cv, m, 16 + 8 * N, LAST); b3_node(top, w->node, AD(3, l, i + 1), top); }
  }
}

// FORS trees from to to - 1 of index I. Leaves their roots or pairs at acc.
static void fors(u64 I, const u8 *J, u32 from, u32 to, u32 *acc) {
  u32 m[2] = {I, I >> 32}, *x = w->ends;
  secret_pre(w->secret, w->cv, m, 16 + 4 * N, LAST); node_pre(w->node, w->cv, m, 16 + 8 * N, LAST);
  for (u32 i = from; i < to; i++) {
    u32 *top = w->stack; secrets_open(I, AD(10, 0, STRIDE * i));
    for (u32 j = 0; j < 256; j++) {
      if (j % BATCH == 0) b3_stream(x, w->pre, j * N / 16, BATCH * N / 16);
      if (j == J[i]) emit(x + j % BATCH * N, N);
      b3_secret(top, w->secret, AD(5, 0, STRIDE * i + j), x + j % BATCH * N);
      top = climb(top, j, J[i], 8, 0, 0, STRIDE * i + 1);
    }
    emit(w->path, 8 * N);
    if (PAIRS) { move(acc, w->stack, 2 * N); acc += 2 * N; }
    else { b3_node(acc, w->node, AD(6, 8, STRIDE * i), w->stack); acc += N; }
  }
}

static inline u32 weight(u32 x, u32 y) {   // bits set in x and y
  x -= x >> 1 & 0x55555555; y -= y >> 1 & 0x55555555;
  x = (x & 0x33333333) + (x >> 2 & 0x33333333) + (y & 0x33333333) + (y >> 2 & 0x33333333);
  return ((x & 0x0f0f0f0f) + (x >> 4 & 0x0f0f0f0f)) * 0x01010101 >> 24;
}
static u32 digit(const u32 *y, u32 i) {   // for the wide set, y[5] holds the slack digit
  return i < 64 ? (y[i / 32] >> i % 32 & 1) + 2 * (y[2 + i / 32] >> i % 32 & 1) : i < 76 ? (y[4] >> (i - 64) & 1) + 2 * (y[4] >> (i - 52) & 1) : y[5];
}
static u32 windowed(const u32 *y) {
  for (u32 i = 0, s = 0; i < V; i++) {
    u32 a = digit(y, i); if (!a) continue;
    s += a; i32 b = V * (2 * s - 1) / (2 * D) - 7; b = b < 0 ? 0 : b > V - 15 ? V - 15 : b;
    if (i - b > 14) return 0;
  }
  return 1;
}
// The least counter whose digest has the right sum and fits the windows. The digest goes to y.
static u32 search(u64 alpha, u32 l, u32 *y) {
  u32 *m = w->block; m[0] = alpha; m[1] = alpha >> 32; m[2] = AD(4, l, 0); move(m + 4, w->below, PAIRS ? 2 * N : N);
  search_pre(w->pre, w->cv, m, PAIRS ? 64 : 40, LAST);
  for (u32 c = 0; c < 1 << 24; c++) {
    b3_search(y, w->pre, c);
    u32 s = weight(y[0], y[1]) + 2 * weight(y[2], y[3]);
    if (PAIRS) { s += weight(y[4] & 0xffffff, y[4] & 0xfff000); y[5] = D - s; if (D - s > 3) continue; } else if (s != D) continue;
    if (windowed(y)) return c;
  }
  w->failed = 1; return 0;
}

static inline void chain(u32 *x, const u32 *pre, u32 steps, u32 i) {
#if PAIRS
  if (i >= 64) b3_chain2(x, pre, steps, 1u << (i - 64)); else
#endif
  if (i >= 32) b3_chain1(x, pre, steps, 1u << (i - 32)); else b3_chain0(x, pre, steps, 1u << i);
}
// The leaf of one-time key (l, alpha). With y, it also emits the signature of that digest.
static void leaf(u32 *out, u64 alpha, u32 l, const u32 *y) {
  u32 m[3] = {alpha, alpha >> 32}, *x = w->ends + 4;
  secrets_open(alpha, AD(9, l, 0)); b3_stream(x, w->pre, 0, STARTS);
  for (u32 p = 0; p < 3; p++) { m[2] = AD(1, l, 2 - p); chain0_pre(w->chain + CHAIN0_WORDS * p, w->cv, m, PAIRS ? 56 : 40, LAST); }
  for (u32 i = 0; i < V; i++, x += N) {
    if (!y) { chain(x, w->chain, 3, i); continue; }
    u32 a = digit(y, i);
    if (a < 3) chain(x, w->chain, 3 - a, i);
    emit(x, N);
    if (a) chain(x, w->chain + CHAIN0_WORDS * (3 - a), a, i);
  }
  wipe(x, 64); x = w->ends + 4 + SPLIT * N;
  u32 pad = (16 - (4 + SPLIT * N) % 16) % 16, save[2]; move(save, x, pad); wipe(x, 4 * pad);
  hash(x - N, w->ends, alpha, AD(2, l, 0), SPLIT * N); move(x, save, pad);
  hash(out, x - N - 4, alpha, AD(2, l, 1), (1 + V - SPLIT) * N);
}
// The tree of height h in layer l that holds key alpha. Leaves the pair below its root on the stack.
static void tree(u64 alpha, u32 l, u32 h, const u32 *y) {
  u32 pos = alpha & ((1 << h) - 1), *top = w->stack;
  for (u32 j = 0; j < 1u << h; j++) {
#if !PAIRS
    if (!l && y && j != pos) value(top, w->top + N * j); else
#endif
    leaf(top, alpha - pos + j, l, j == pos ? y : 0);
#if !PAIRS
    if (!l) value(w->top + N * j, top);
#endif
    top = climb(top, j, pos, h, alpha - pos, l, 0);
  }
}
static void public_key(u32 *vk) {
  tree(0, 0, TOP, 0); wipe(w->block, 64); move(w->block + 4, w->stack, 2 * N); hash(w->below, w->block, 0, AD(3, 0, TOP), 2 * N); move(vk, w->y, 8);
}
static void layer(u64 alpha, u32 l, u32 h) {
  u32 y[6], c = search(alpha, l, y); emit(&c, 1);
  tree(alpha, l, h, y); emit(w->path, h * N);
  if (PAIRS) move(w->below, w->stack, 2 * N);
  else { u32 m[2] = {alpha >> h, alpha >> h >> 32}; node_pre(w->node, w->cv, m, 16 + 8 * N, LAST); b3_node(w->below, w->node, AD(3, l, h), w->stack); }
}

// Emits the randomizer, and writes the message digest
static void message_digest(const u32 *msg, u32 *delta) {
  u32 *m = w->ends;
  wipe(w->block, 32); w->block[2] = 12; move(w->block + 8, msg, 8); stream_open(w->k + 8);
#if PAIRS
  u32 *r = m + 16, *pre = m + 32, t = 0;
  for (;; t++) {
    if (t >> 24) { w->failed = 1; return; }
    if (t % 256 == 0) { b3_stream(r, w->pre, t / 256, 1); move(m, r, 2); m[2] = 8; move(m + 4, r + 2, 4); move(m + 8, msg, 8); search_pre(pre, w->cv, m, 64, LAST); }
    b3_search(w->y, pre, t % 256); delta[8] = w->y[5] ^ w->cv[0];
    if (!(delta[8] >> 16 & 0x7ff)) break;
  }
  m[3] = r[6] = t % 256; emit(r, 7); b3_absorb(delta, w->cv, m, SHAPE(64, LAST));
#else
  b3_stream(m + 4, w->pre, 0, 1); emit(m + 4, 8); move(m + 12, w->vk, 8); move(m + 20, msg, 8); wipe(m + 28, 16);
  hash(delta, m, 0, 8, 24); move(delta, w->y, 8);
#endif
}

static void pass(const u32 *seed, const u32 *msg, u32 mode) {
  u32 delta[9], *acc = w->ends + BATCH * N;
  w->mode = mode; w->fill = w->at = 0; move(w->running, B3_IV, 8);
  derive(seed, w->ends); emit(w->ends, 8);
#if !PAIRS
  public_key(w->vk);
#endif
  message_digest(msg, delta);
  u64 I = delta[0] | (u64)delta[1] << 32;
  for (u32 r = 0; r < K / GROUP && !w->failed; r++) {
    u32 n = (PAIRS ? 2 : 1) * GROUP * N;
    fors(I, (u8 *)(delta + 2), GROUP * r, GROUP * (r + 1), acc + 4); wipe(acc + 4 + n, 64); hash(w->below + N * r, acc, I, AD(7, 0, r), n);
  }
  for (u32 l = 12; l-- && !w->failed; I >>= HEIGHT[l]) { STAGE(10 + l); layer(I, l, HEIGHT[l]); }
  if (w->fill) flush();
}

void signer_key(const u32 *seed, u8 *key) { u32 vk[8]; derive(seed, w->ends); public_key(vk); copy(key, vk, 32); wipe(w, sizeof *w); }
u32 signer_sign(const struct sign_in *in) {
  wipe(w, sizeof *w);
  for (u32 p = 1; p <= PASSES && !w->failed; p++) { STAGE(p); pass(in->seed, in->msg, p == 1 ? KEEP : p == PASSES ? SEND : COMPARE); }
  u32 r = w->failed || w->at != CHUNKS; wipe(w, sizeof *w); return r;
}
// Runs every routine once under a fixed seed: the message digest, one FORS tree, and a layer of two keys.
u32 signer_kat(void) {
  static const u32 expect[8] = KNOWN_ANSWER; u32 delta[9];
  wipe(w, sizeof *w); w->mode = QUIET; derive(id, w->ends); message_digest(id, delta);
  fors(delta[0], (u8 *)(delta + 2), 0, 1, w->below); layer(delta[1], 1, 1); emit(w->below, 2 * N);
#ifdef SHOW_ANSWER
  port_send(w->running, 32);
#endif
  u32 r = differ(w->running, expect, 32); wipe(w, sizeof *w); return r;
}
