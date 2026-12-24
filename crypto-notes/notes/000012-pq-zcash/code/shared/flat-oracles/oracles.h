// oracles.h: the flat ledger's oracles G, G' and G''. Plain C with GCC vector types; also compiles as C++.
// By default G and G'' are keyed BLAKE3 and a long call of G' is BLAKE2b-256 on the whole input.
// With -DBLAKE2B_CHAIN all three are chains of one-block BLAKE2b calls. A short call of G' is the same in both builds.
#ifndef FLAT_ORACLES_H
#define FLAT_ORACLES_H
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#define FO static inline __attribute__((unused))
#define FO_UN _Pragma("GCC unroll 16")
#ifdef __AVX512F__
#define FO_W 8
#else
#define FO_W 4
#endif
typedef uint64_t fo_v64 __attribute__((vector_size(8 * FO_W)));   // FO_W lanes of BLAKE2b
typedef uint32_t fo_v32 __attribute__((vector_size(8 * FO_W)));   // 2 FO_W lanes of BLAKE3
typedef uint8_t fo_v8 __attribute__((vector_size(8 * FO_W)));

// ---- BLAKE2b
static const uint64_t FO_IV2[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                                   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
#define FO_ROUND(G, a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q) \
  G(0, 4, 8, 12, a, b) G(1, 5, 9, 13, c, d) G(2, 6, 10, 14, e, f) G(3, 7, 11, 15, g, h) \
  G(0, 5, 10, 15, i, j) G(1, 6, 11, 12, k, l) G(2, 7, 8, 13, n, o) G(3, 4, 9, 14, p, q)
#define FO_G2(a, b, c, d, x, y) \
  v[a] += v[b] + m[x]; v[d] = FO_ROR(v[d] ^ v[a], 32); v[c] += v[d]; v[b] = FO_ROR(v[b] ^ v[c], 24); \
  v[a] += v[b] + m[y]; v[d] = FO_ROR(v[d] ^ v[a], 16); v[c] += v[d]; v[b] = FO_ROR(v[b] ^ v[c], 63);
#define FO_R01 \
  FO_ROUND(FO_G2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15) FO_ROUND(FO_G2, 14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3)
#define FO_B2_ROUNDS FO_R01 \
  FO_ROUND(FO_G2, 11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4) FO_ROUND(FO_G2, 7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8) \
  FO_ROUND(FO_G2, 9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13) FO_ROUND(FO_G2, 2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9) \
  FO_ROUND(FO_G2, 12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11) FO_ROUND(FO_G2, 13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10) \
  FO_ROUND(FO_G2, 6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5) FO_ROUND(FO_G2, 10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0) FO_R01

// One compression: h is updated with block m; t counts the bytes so far, last flags the final block.
#define FO_ROR(x, k) ((x) >> (k) | (x) << (64 - (k)))
static __attribute__((unused, noinline, optimize("no-tree-vectorize"))) void fo_b2(uint64_t *h, const uint64_t *m, uint64_t t, int last) {
  uint64_t v[16];
  FO_UN for (int i = 0; i < 8; i++) v[i] = h[i], v[8 + i] = FO_IV2[i];
  v[12] ^= t; v[14] ^= -(uint64_t)last;
  FO_B2_ROUNDS
  FO_UN for (int i = 0; i < 8; i++) h[i] ^= v[i] ^ v[8 + i];
}
#if FO_W == 4 && defined(__AVX2__)   // rotations by whole bytes are byte shuffles
#define FO_S(k, o) o + k % 8, o + (k + 1) % 8, o + (k + 2) % 8, o + (k + 3) % 8, o + (k + 4) % 8, o + (k + 5) % 8, o + (k + 6) % 8, o + (k + 7) % 8
#define FO_BYTES(x, k) (fo_v64)__builtin_shufflevector((fo_v8)x, (fo_v8)x, FO_S(k, 0), FO_S(k, 8), FO_S(k, 16), FO_S(k, 24))
static inline __attribute__((always_inline)) fo_v64 fo_ror(fo_v64 x, int k) {
  return k == 63 ? x >> 63 | (x + x) : k == 16 ? FO_BYTES(x, 2) : k == 24 ? FO_BYTES(x, 3) : FO_BYTES(x, 4);
}
#undef FO_ROR
#define FO_ROR(x, k) fo_ror(x, k)
#endif
static inline __attribute__((always_inline)) void fo_b2v(fo_v64 *h, const fo_v64 *m, uint64_t t, int last) {
  fo_v64 v[16], z = {0};
  FO_UN for (int i = 0; i < 8; i++) v[i] = h[i], v[8 + i] = z + FO_IV2[i];
  v[12] ^= t; v[14] ^= -(uint64_t)last;
  FO_B2_ROUNDS
  FO_UN for (int i = 0; i < 8; i++) h[i] ^= v[i] ^ v[8 + i];
}
// The starting state for nout bytes of output, no key or salt, and a personalization string of 16 bytes (0: none).
FO void fo_b2_init(uint64_t *h, int nout, const char *person) {
  uint64_t p[8] = {0x01010000u | (uint64_t)nout};
  if (person) memcpy(p + 6, person, 16);
  for (int i = 0; i < 8; i++) h[i] = FO_IV2[i] ^ p[i];
}
// BLAKE2b on a whole input.
FO void fo_blake2b(const char *person, const void *in, size_t n, void *out, int nout) {
  const uint8_t *p = (const uint8_t *)in; uint64_t h[8], m[16]; size_t t = 0;
  fo_b2_init(h, nout, person);
  for (; n - t > 128; t += 128) memcpy(m, p + t, 128), fo_b2(h, m, t + 128, 0);
  memset(m, 0, 128); memcpy(m, p + t, n - t); fo_b2(h, m, n, 1); memcpy(out, h, nout);
}
// FO_W rows of FO_W words are transposed in place.
static inline __attribute__((always_inline)) void fo_transpose(fo_v64 *r) {
  fo_v64 a[FO_W];
#if FO_W == 8
  fo_v64 b[8];
  FO_UN for (int i = 0; i < 8; i += 2) a[i] = __builtin_shufflevector(r[i], r[i + 1], 0, 8, 2, 10, 4, 12, 6, 14), a[i + 1] = __builtin_shufflevector(r[i], r[i + 1], 1, 9, 3, 11, 5, 13, 7, 15);
  FO_UN for (int i = 0; i < 8; i++) if (!(i & 2)) b[i] = __builtin_shufflevector(a[i], a[i + 2], 0, 1, 8, 9, 4, 5, 12, 13), b[i + 2] = __builtin_shufflevector(a[i], a[i + 2], 2, 3, 10, 11, 6, 7, 14, 15);
  FO_UN for (int i = 0; i < 4; i++) r[i] = __builtin_shufflevector(b[i], b[i + 4], 0, 1, 2, 3, 8, 9, 10, 11), r[i + 4] = __builtin_shufflevector(b[i], b[i + 4], 4, 5, 6, 7, 12, 13, 14, 15);
#else
  FO_UN for (int i = 0; i < 4; i += 2) a[i] = __builtin_shufflevector(r[i], r[i + 1], 0, 4, 2, 6), a[i + 1] = __builtin_shufflevector(r[i], r[i + 1], 1, 5, 3, 7);
  FO_UN for (int i = 0; i < 2; i++) r[i] = __builtin_shufflevector(a[i], a[i + 2], 0, 1, 4, 5), r[i + 2] = __builtin_shufflevector(a[i], a[i + 2], 2, 3, 6, 7);
#endif
}
// Word i of lane l is read at p[l] + off + 8 i, for i < n, with n at least FO_W.
static inline __attribute__((always_inline)) void fo_gather(fo_v64 *m, const uint8_t *const *p, size_t off, int n) {
  FO_UN for (int g = 0; g < n; g += FO_W) {
    int s = g + FO_W > n ? n - FO_W : g; fo_v64 r[FO_W];
    FO_UN for (int l = 0; l < FO_W; l++) memcpy(r + l, p[l] + off + 8 * s, sizeof *r);
    fo_transpose(r);
    FO_UN for (int l = 0; l < FO_W; l++) m[s + l] = r[l];
  }
}
// The eight words of lane l are written at o + 64 l.
static inline __attribute__((always_inline)) void fo_scatter(fo_v64 *h, uint8_t *o) {
  FO_UN for (int g = 0; g < 8; g += FO_W) { fo_transpose(h + g); FO_UN for (int l = 0; l < FO_W; l++) memcpy(o + 64 * l + 8 * g, h + g + l, sizeof *h); }
}

// ---- the BLAKE2b chain: a call is header (8 bytes), slot (40) and data (80). m holds the last call, with block number 0.
typedef struct { uint64_t m[16]; } fo_chain;
#define FO_HEAD(a, flags, r, num) ((uint64_t)(a) | (uint64_t)(flags) << 8 | (uint64_t)(r) << 16 | (uint64_t)(num) << 32)
FO void fo_call(const uint64_t *m, uint64_t *out) { fo_b2_init(out, 64, 0); fo_b2(out, m, 128, 1); }
FO void fo_chain_in(int a, const char *label /* 40 bytes */, const void *in, size_t n, fo_chain *x) {
  const uint8_t *p = (const uint8_t *)in; size_t k = n ? (n - 1) / 80 : 0, r = n - 80 * k; uint64_t o[8];
  memset(x->m, 0, 128); memcpy(x->m + 1, label, 40); memcpy(x->m + 6, p, r); x->m[0] = FO_HEAD(a, 1, r, 0); p += r;
  for (size_t i = 1; i <= k; i++, p += 80) {
    fo_call(x->m, o); memcpy(x->m + 1, o, 40); memcpy(x->m + 6, p, 80); x->m[0] = FO_HEAD(a, 0, 0, i < k ? i : 0);
  }
  x->m[0] |= 2 << 8;
}
FO void fo_chain_block(const fo_chain *x, uint32_t j, void *out) {
  uint64_t m[16], o[8]; memcpy(m, x->m, 128); m[0] |= (uint64_t)j << 32; fo_call(m, o); memcpy(out, o, 64);
}
FO void fo_chain_blocks(const fo_chain *x, uint32_t j, size_t n, void *out) {
  uint8_t *o = (uint8_t *)out; uint64_t s[8]; fo_v64 m[16], h[8], z = {0}, num; fo_b2_init(s, 64, 0);
  for (int i = 0; i < 16; i++) m[i] = z + x->m[i];
  for (int l = 0; l < FO_W; l++) num[l] = (uint64_t)l << 32;
  for (; n >= FO_W; n -= FO_W, j += FO_W, o += 64 * FO_W) {
    m[0] = num + (x->m[0] + ((uint64_t)j << 32));
    FO_UN for (int i = 0; i < 8; i++) h[i] = z + s[i];
    fo_b2v(h, m, 128, 1);
    fo_scatter(h, o);
  }
  for (; n; n--, j++, o += 64) fo_chain_block(x, j, o);
}
// Grinding: eight inputs that differ from x's only in their last 64 bytes, e[i][l] being word i of lane l. The input has over 80 bytes.
// Bit l of the result is set if the first word of block 0 of lane l has zeros under mask.
FO unsigned fo_chain_try8(const fo_chain *x, const uint64_t (*e)[8], uint64_t mask) {
  unsigned r = 0; uint64_t s[8]; fo_b2_init(s, 64, 0);
  FO_UN for (int g = 0; g < 8; g += FO_W) {
    fo_v64 m[16], h[8], z = {0};
    FO_UN for (int i = 0; i < 8; i++) m[i] = z + x->m[i], h[i] = z + s[i], memcpy(m + 8 + i, e[i] + g, sizeof z);
    fo_b2v(h, m, 128, 1);
    fo_v64 hit = (fo_v64)((h[0] & mask) == 0); uint64_t any = 0;
    FO_UN for (int l = 0; l < FO_W; l++) any |= hit[l] & (1u << l);
    r |= any << g;
  }
  return r;
}
// FO_W chains on inputs of one length; out[l] gets the first nout bytes of block 0.
FO void fo_chain_lanes(int a, const char *label, const uint8_t *const *in, size_t n, uint8_t *const *out, int nout) {
  size_t k = n ? (n - 1) / 80 : 0, r = n - 80 * k; uint64_t s[8], w[16]; fo_v64 m[16], h[8], z = {0}; fo_b2_init(s, 64, 0);
  for (int l = 0; l < FO_W; l++) {
    memset(w, 0, 128); memcpy(w + 1, label, 40); memcpy(w + 6, in[l], r); w[0] = FO_HEAD(a, k ? 1 : 3, r, 0);
    for (int i = 0; i < 16; i++) m[i][l] = w[i];
  }
  for (size_t i = 1;; i++) {
    FO_UN for (int j = 0; j < 8; j++) h[j] = z + s[j];
    fo_b2v(h, m, 128, 1);
    if (i > k) break;
    FO_UN for (int j = 0; j < 5; j++) m[1 + j] = h[j];
    fo_gather(m + 6, in, r + 80 * (i - 1), 10); m[0] = z + (i < k ? FO_HEAD(a, 0, 0, i) : FO_HEAD(a, 2, 0, 0));
  }
  for (int l = 0; l < FO_W; l++) { for (int i = 0; i < 8; i++) w[i] = h[i][l]; memcpy(out[l], w, nout); }
}

// ---- keyed BLAKE3. The structure holds the root node.
typedef struct { uint32_t h[8], m[16], n, flags; } fo_tree;
static const uint32_t FO_IV3[4] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A};
#define FO_R32(x, k) ((x) >> (k) | (x) << (32 - (k)))
#define FO_G3(a, b, c, d, x, y) \
  v[a] += v[b] + m[x]; v[d] ^= v[a]; v[d] = FO_R32(v[d], 16); v[c] += v[d]; v[b] ^= v[c]; v[b] = FO_R32(v[b], 12); \
  v[a] += v[b] + m[y]; v[d] ^= v[a]; v[d] = FO_R32(v[d], 8); v[c] += v[d]; v[b] ^= v[c]; v[b] = FO_R32(v[b], 7);
#define FO_B3(T) T v[16], z = {0}; \
  FO_UN for (int i = 0; i < 8; i++) v[i] = z + h[i]; FO_UN for (int i = 0; i < 4; i++) v[8 + i] = z + FO_IV3[i]; \
  v[12] = t; v[13] = z; v[14] = z + n; v[15] = z + flags; \
  FO_ROUND(FO_G3, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15) FO_ROUND(FO_G3, 2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8) \
  FO_ROUND(FO_G3, 3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1) FO_ROUND(FO_G3, 10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6) \
  FO_ROUND(FO_G3, 12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4) FO_ROUND(FO_G3, 9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7) \
  FO_ROUND(FO_G3, 11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13) \
  FO_UN for (int i = 0; i < 8; i++) v[i] ^= v[8 + i], v[8 + i] ^= h[i];
FO void fo_b3(const uint32_t *h, const uint32_t *m, uint32_t t, uint32_t n, uint32_t flags, void *out) { FO_B3(uint32_t) memcpy(out, v, 64); }
enum { FO_START = 1, FO_END = 2, FO_PARENT = 4, FO_ROOT = 8, FO_KEYED = 16 };
static __attribute__((unused)) void fo_tree_node(const uint32_t *key, const uint8_t *p, size_t n, uint32_t chunk, fo_tree *x) {
  uint32_t r[16];
  if (n > 1024) {
    size_t l = 1024; while (2 * l < n) l *= 2;
    for (int i = 0; i < 2; i++) {
      fo_tree a; uint32_t c = chunk + i * (l / 1024); fo_tree_node(key, p + i * l, i ? n - l : l, c, &a);
      fo_b3(a.h, a.m, a.flags & FO_PARENT ? 0 : c, a.n, a.flags, r); memcpy(x->m + 8 * i, r, 32);
    }
    memcpy(x->h, key, 32); x->n = 64; x->flags = FO_KEYED | FO_PARENT; return;
  }
  memcpy(x->h, key, 32); x->flags = FO_KEYED | FO_START;
  for (; n > 64; n -= 64, p += 64) { memcpy(x->m, p, 64); fo_b3(x->h, x->m, chunk, 64, x->flags, r); memcpy(x->h, r, 32); x->flags = FO_KEYED; }
  memset(x->m, 0, 64); memcpy(x->m, p, n); x->n = n; x->flags |= FO_END;
}
FO void fo_tree_block(const fo_tree *x, uint32_t j, void *out) { fo_b3(x->h, x->m, j, x->n, x->flags | FO_ROOT, out); }
FO void fo_tree_blocks(const fo_tree *x, uint32_t j, size_t nb, void *out) {
  uint8_t *o = (uint8_t *)out; const uint32_t *h = x->h, *m = x->m, n = x->n, flags = x->flags | FO_ROOT;
  for (; nb >= 2 * FO_W; nb -= 2 * FO_W, j += 2 * FO_W, o += 128 * FO_W) {
    fo_v32 t; for (int l = 0; l < 2 * FO_W; l++) t[l] = j + l / 2 + (l & 1) * FO_W;
    FO_B3(fo_v32)
    fo_v64 e[8], d[8];   // pairs of words, for the even and the odd lanes; lane l was given block j + l / 2 + (l & 1) FO_W
    FO_UN for (int i = 0; i < 8; i++) { fo_v64 a = (fo_v64)v[2 * i], b = (fo_v64)v[2 * i + 1]; e[i] = (a & 0xffffffff) | b << 32; d[i] = a >> 32 | (b & 0xffffffff00000000); }
    fo_scatter(e, o); fo_scatter(d, o + 64 * FO_W);
  }
  for (; nb; nb--, j++, o += 64) fo_tree_block(x, j, o);
}

// ---- the oracles. A label is its text filled with spaces to 40 bytes; BLAKE3's key is the first 32.
FO void fo_label(const char *head, const char *role, size_t n, char *label) {
  size_t a = strlen(head); memset(label, ' ', 40); memcpy(label, head, a); memcpy(label + a, role, n);
}
#ifdef BLAKE2B_CHAIN
#define FO_NAME "BLAKE2b chain"
typedef fo_chain fo_xof;
FO void fo_in(int a, const char *label, const void *p, size_t n, fo_xof *x) { fo_chain_in(a, label, p, n, x); }
#define fo_block fo_chain_block
#define fo_blocks fo_chain_blocks
#else
#define FO_NAME "keyed BLAKE3, whole BLAKE2b"
typedef fo_tree fo_xof;
FO void fo_in(int a, const char *label, const void *p, size_t n, fo_xof *x) { uint32_t k[8]; memcpy(k, label, 32); fo_tree_node(k, (const uint8_t *)p, n, 0, x); }
#define fo_block fo_tree_block
#define fo_blocks fo_tree_blocks
#endif
// G and G'' under a role of at most 18 characters. The answer is read in blocks of 64 bytes by fo_block(x, j, out) and fo_blocks(x, j, count, out).
FO void fo_g(const char *role, const void *p, size_t n, fo_xof *x) { char l[40]; fo_label("pq ledger G ", role, strlen(role), l); fo_in(1, l, p, n, x); }
FO void fo_gkey(const char *role, const void *p, size_t n, fo_xof *x) { char l[40]; fo_label("pq ledger G'' ", role, strlen(role), l); fo_in(3, l, p, n, x); }
// G' on a long input, 32 bytes out. The place has 16 bytes: the personalization string, or the label in the BLAKE2b chain.
FO void fo_long(const char *place, const void *p, size_t n, void *out) {
#ifdef BLAKE2B_CHAIN
  char l[40]; fo_chain x; uint8_t o[64]; fo_label("", place, 16, l); fo_chain_in(2, l, p, n, &x); fo_chain_block(&x, 0, o); memcpy(out, o, 32);
#else
  fo_blake2b(place, p, n, out, 32);
#endif
}
// The same for FO_W inputs of one length.
FO void fo_long_lanes(const char *place, const uint8_t *const *in, size_t n, uint8_t *const *out) {
#ifdef BLAKE2B_CHAIN
  char l[40]; fo_label("", place, 16, l); fo_chain_lanes(2, l, in, n, out, 32);
#else
  uint64_t s[8], w[16]; fo_v64 h[8], m[16], z = {0}; size_t t = 0; fo_b2_init(s, 32, place);
  for (int i = 0; i < 8; i++) h[i] = z + s[i];
  for (; n - t > 128; t += 128) fo_gather(m, in, t, 16), fo_b2v(h, m, t + 128, 0);
  for (int l = 0; l < FO_W; l++) { memset(w, 0, 128); memcpy(w, in[l] + t, n - t); for (int i = 0; i < 16; i++) m[i][l] = w[i]; }
  fo_b2v(h, m, n, 1);
  for (int l = 0; l < FO_W; l++) { for (int i = 0; i < 4; i++) w[i] = h[i][l]; memcpy(out[l], w, 32); }
#endif
}
// G' on a short input: BLAKE2b-512 on one block of 128 bytes under a personalization string of 16 bytes; 64 bytes out.
FO void fo_short(const char *person, const void *block, void *out) {
  uint64_t h[8], m[16]; fo_b2_init(h, 64, person); memcpy(m, block, 128); fo_b2(h, m, 128, 1); memcpy(out, h, 64);
}
// n such calls on consecutive blocks; each writes its first nout bytes, nout apart.
FO void fo_shorts(const char *person, const void *blocks, size_t n, void *out, int nout) {
  const uint8_t *p = (const uint8_t *)blocks; uint8_t *o = (uint8_t *)out; uint64_t s[8], w[8]; fo_b2_init(s, 64, person);
  for (; n >= FO_W; n -= FO_W, p += 128 * FO_W, o += nout * FO_W) {
    const uint8_t *q[FO_W]; fo_v64 h[8], m[16], z = {0};
    FO_UN for (int l = 0; l < FO_W; l++) q[l] = p + 128 * l;
    FO_UN for (int i = 0; i < 8; i++) h[i] = z + s[i];
    fo_gather(m, q, 0, 16); fo_b2v(h, m, 128, 1);
    uint8_t t[64 * FO_W]; fo_scatter(h, t);
    for (int l = 0; l < FO_W; l++) memcpy(o + nout * l, t + 64 * l, nout);
  }
  for (; n; n--, p += 128, o += nout) fo_short(person, p, w), memcpy(o, w, nout);
}
#endif
