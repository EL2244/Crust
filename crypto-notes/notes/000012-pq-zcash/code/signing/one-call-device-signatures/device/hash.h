// The hash calls of the two modes: tweaks and data in the key (default), or BLAKE3's public interface under fixed keys (STANDARD).
#pragma once
typedef u32 digest[8];
static const digest P = {0xf3bcc908, 0x6a09e667, 0x84caa73b, 0xbb67ae85, 0xfe94f82b, 0x3c6ef372, 0x5f1d36f1, 0xa54ff53a};
#define ONE_BLOCK B3_LF(64, 27)
#ifndef NONCE
#define NONCE(i) (i)   // the public order in which nonces are tried
#endif
static u32 st[8], block[16], fill, steps;   // the chain
extern const u32 etx[];
#ifndef IMAGE   // the range that the firmware digest covers: all code and constants
#define IMAGE ((const u32 *)0x08000000)
#define IMAGE_END etx
#endif
#ifdef FIXED   // for tests: the chain ignores what it absorbs, so that all inputs meet the same challenges
#define BLIND pad(0)
#else
#define BLIND
#endif
static void pad(u32 from) { while (from < 16) block[from++] = 0; }
#if !STANDARD
enum { G_TAU = 9, G_ROUND = 3, G_THETA = 5, G_SWITCH = 3, G_LAST = 10, M0 = 0x8B35, M0_LEN = 64, CELL = 8, CAP = 1, SIBLINGS = 4 };
#define TWEAK(class, level, step) (11 << 22 | 44 << 12 | (level) << 10 | (step) << 8 | (class) << 6 | (T - 20) << 3 | 1)
#define H(o, k, m, tw, i) b3_compress(o, k, m, i, tw, ONE_BLOCK)
static const u8 LANE[25] = {4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27, 12, 13, 0, 1, 2, 3, 14, 15, 16};   // lanes in the order of the leaf calls
static const u8 PLACE[8] = {0, 1, 3, 4, 2, 5, 6, 7};   // the triples (0,1,4), (2,3,5), (6,7,P)
static void derive(u32 *ask_cs, const u32 *seed, const u32 *path) { copy(block, path, 32); copy(block + 8, P, 32); b3_compress(ask_cs, seed, block, 0, TWEAK(0, 2, 0) & ~56, ONE_BLOCK | B3_WIDE); }
static void firmware(u32 *beta) { u32 n = 0; copy(beta, P, 32); for (const u32 *p = IMAGE; p < IMAGE_END; p += 16) H(beta, beta, p, TWEAK(0, 3, 0), n++); block[0] = 64 * n; pad(1); H(beta, beta, block, TWEAK(0, 3, 1), 0); }
static void mask_key(u32 *kc, const u32 *cs, const u32 *ak_beta) { H(kc, cs, ak_beta, TWEAK(0, 1, 0), 0); }
static void mask_cell(u64 *o, const u32 *kc, const u32 *m_rnd, u32 c, u32 j) { b3_compress((u32 *)o, kc, m_rnd, 4 * c + j, TWEAK(0, 0, 0), ONE_BLOCK | B3_WIDE); }
static void trace_hash(u32 *o, const u32 *x) { copy(o, P, 32); for (u32 i = 0; i < 16; i++) H(o, o, x + 16 * i, TWEAK(0, 3, 2), i); }
static void gate_key(u32 *tag, const u32 *kc, const u32 *m_rnd) { copy(tag, kc, 32); }
static void gate_tag(u32 *tag, const u32 *chunk, u32 number, u32 blocks) { for (u32 i = 0; i < blocks; i++) H(tag, tag, chunk + 16 * i, TWEAK(0, 3, 3), 8 * number + i); }
static void leaf(u32 *d, u64 *lane, u32 y) { const u32 *v = (u32 *)lane; H(d, v, v + 8, TWEAK(2, 0, 0), y); H(d, d, v + 24, TWEAK(2, 0, 1), y); H(d, d, v + 40, TWEAK(2, 0, 2), y); }
// Eight values, held by PLACE with P in the ninth place, to one
static void group(u32 *o, digest *g, u32 level, u32 i) { digest n[3]; for (u32 h = 0; h < 3; h++) H(n[h], g[3 * h], g[3 * h + 1], TWEAK(3, level, h), i); H(o, n[0], n[1], TWEAK(3, level, 3), i); }
static void siblings(digest *o, digest *g, u32 i, u32 p) { u32 k = PLACE[p], f = k / 3;
  for (u32 j = 3 * f; j < 3 * f + 3; j++) if (j != k) copy(o++, g[j], 32);
  for (u32 h = 0; h < 3; h++) if (h != f) H(*o++, g[3 * h], g[3 * h + 1], TWEAK(3, 0, h), i); }
static void cap(digest *o, digest *g, u32 s) { group(*o, g, 1, s); }
static void chain_start(void) { copy(st, P, 32); st[0] = 0x5041 << 16 | 6; st[1] = T; fill = steps = 0; }
static void absorb(const u32 *w, u32 n) { while (n--) { block[fill++] = *w++; if (fill == 16) { BLIND; H(st, st, block, TWEAK(1, 0, 0), steps++); fill = 0; } } }
static void absorb_end(void) { if (fill) { pad(fill); BLIND; H(st, st, block, TWEAK(1, 0, 0), steps++); fill = 0; } }
static void try_nonce(u32 *o, u32 nonce) { pad(fill); BLIND; block[fill] = nonce; H(o, st, block, TWEAK(1, 0, 0), steps); }
static void squeeze(u32 *o, u32 which) { copy(block, P, 32); copy(block + 8, P, 32); H(o, st, block, TWEAK(1, 0, 1), steps - 1); }
#else
#include "shake.h"
enum { G_TAU = 10, G_ROUND = 5, G_THETA = 7, G_SWITCH = 4, G_LAST = T == 23 ? 12 : 8, M0 = 0x4B35, M0_LEN = 60, CELL = 4, CAP = 2, SIBLINGS = 3 };
#define H(o, k, m, len, flags, i) b3_short(o, k, m, i, B3_LF(len, B3_KEYED | (flags)))
enum { FIRST = B3_START, LAST = B3_END | B3_ROOT, ONLY = FIRST | LAST };
static const u8 LANE[25] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24}, PLACE[8] = {0, 1, 2, 3, 4, 5, 6, 7};
static u32 cv[8], room;
static void keyed(u32 *o, const u32 *k, const u32 *m, u32 blocks) { for (u32 i = 0; i < blocks; i++, k = o) H(o, k, m + 16 * i, 64, (i ? 0 : FIRST) | (i + 1 < blocks ? 0 : LAST), 0); }
// The keys come from the account's seed by SHAKE256, as in shared/cell-prototype
static void derive(u32 *ask_cs, const u32 *seed, const u32 *path) { sponge *h = (sponge *)signer_work;
  for (u32 i = 0; i < 2; i++) { sp_init(h, SHAKE256); sp_absorb(h, i ? "\5ap.cn" : "\6ap.ask", 7 - i); sp_absorb(h, seed, 32); sp_end(h, PAD_SHAKE); sp_squeeze(h, ask_cs + 8 * i, 32); }
  wipe(h, sizeof *h); }
static void firmware(u32 *beta) { b3_state *s = (b3_state *)signer_work; b3_init(s, KEY_OWN[1], B3_KEYED); b3_update(s, IMAGE, 4 * (IMAGE_END - IMAGE)); b3_final(s, beta, 32); }
static void mask_key(u32 *kc, const u32 *cs, const u32 *ak_beta) { H(kc, cs, ak_beta, 64, FIRST, 0); copy(block, KEY_OWN[3], 32); pad(8); H(kc, kc, block, 32, LAST, 0); }
static void mask_cell(u64 *o, const u32 *kc, const u32 *m_rnd, u32 c, u32 j) { H((u32 *)o, kc, m_rnd, 64, ONLY, 8 * c + j); }
static void trace_hash(u32 *o, const u32 *x) { keyed(o, KEY_OWN[2], x, 16); }
static void gate_key(u32 *tag, const u32 *kc, const u32 *m_rnd) { mask_cell((u64 *)tag, kc, m_rnd, 0, 7); }
static void gate_tag(u32 *tag, const u32 *chunk, u32 number, u32 blocks) { keyed(tag, tag, chunk, blocks); }
static void leaf(u32 *d, u64 *lane, u32 y) { const u32 *v = (u32 *)lane; lane[25] = y; H(d, KEY_OWN[0], v, 64, FIRST, 0); H(d, d, v + 16, 64, 0, 0); H(d, d, v + 32, 64, 0, 0); H(d, d, v + 48, 16, LAST, 0); lane[25] = 0; }
static void up(digest *g, u32 n, u32 level, u32 skip) { for (u32 i = 0; i < n; i++) if (i != skip) H(g[i], KEY_NODE[level], g[2 * i], 64, ONLY, 0); }
static void group(u32 *o, digest *g, u32 level, u32 i) { up(g, 4, 0, 8); up(g, 2, 1, 8); H(o, KEY_NODE[2], g[0], 64, ONLY, 0); }
static void siblings(digest *o, digest *g, u32 i, u32 p) { copy(o[0], g[p ^ 1], 32); up(g, 4, 0, p >> 1); copy(o[1], g[p >> 1 ^ 1], 32); H(o[2], KEY_NODE[1], g[~p >> 1 & 2], 64, ONLY, 0); }
static void cap(digest *o, digest *g, u32 s) { up(g, 4, 3, 8); up(g, 2, 4, 8); copy(o, g, 64); }
// A step of the chain is one chunk of at most 1,024 bytes that begins with the state; the nonce is the number of its output block.
static void chain_start(void) { fill = steps = room = 0; }
static void try_nonce(u32 *o, u32 nonce) { pad(fill); BLIND; H(o, cv, block, 4 * fill, LAST | (room + fill == 256 ? FIRST : 0), nonce); }
static void absorb_end(void) { try_nonce(st, 0); steps++; fill = room = 0; }
static void absorb(const u32 *w, u32 n) { while (n--) {
  if (!room && fill) absorb_end();
  if (!room) { copy(cv, KEY_STEP[steps], 32); room = 256; if (steps) { copy(block, st, 32); fill = 8; room -= 8; } }
  if (fill == 16) { BLIND; H(cv, cv, block, 64, room == 240 ? FIRST : 0, 0); fill = 0; }
  block[fill++] = *w++; room--; } }
static void squeeze(u32 *o, u32 which) { copy(block, st, 32); pad(8); H(o, KEY_MORE[which], block, 32, ONLY, 0); }
#endif
