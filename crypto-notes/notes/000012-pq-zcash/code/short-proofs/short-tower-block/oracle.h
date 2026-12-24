// The oracle G of the block proof: BLAKE2b-512 of exactly 128 bytes, tag (8) | chaining value (32) | data (88),
// under one personalization string. Include after interface.h.
#ifndef ORACLE_H
#define ORACLE_H
enum { G_SESSION = 0, G_ABSORB = 1, G_COIN = 2, G_COLUMN = 4, G_NODE = 5, G_LIST = 6, G_FILE = 7, G_DIGEST = 8, G_ROOT = 9 };

// kind, tree, height, squeeze number, ground bits, index
static inline u64 g_tag(u64 kind, u64 tree, u64 height, u64 j, u64 bits, u64 index) {
  return kind | tree << 4 | height << 8 | j << 16 | bits << 24 | index << 32;
}

static const u64 G_IV[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                            0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
// parameter block: 64-byte digest, no key, personalization "pq-proof-tower-G"
#define G_H(i) (G_IV[i] ^ ((i) == 0 ? 0x01010040 : (i) == 6 ? 0x666f6f72702d7170 : (i) == 7 ? 0x472d7265776f742d : 0))
// last block of a 128-byte message
#define G_V(i) ((i) == 4 ? G_IV[4] ^ 128 : (i) == 6 ? ~G_IV[6] : G_IV[i])

#define G_ROUND(a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q) \
  G_MIX(0, 4, 8, 12, a, b) G_MIX(1, 5, 9, 13, c, d) G_MIX(2, 6, 10, 14, e, f) G_MIX(3, 7, 11, 15, g, h) \
  G_MIX(0, 5, 10, 15, i, j) G_MIX(1, 6, 11, 12, k, l) G_MIX(2, 7, 8, 13, n, o) G_MIX(3, 4, 9, 14, p, q)
#define G_ROUNDS \
  G_ROUND(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15) \
  G_ROUND(14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3) \
  G_ROUND(11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4) \
  G_ROUND(7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8) \
  G_ROUND(9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13) \
  G_ROUND(2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9) \
  G_ROUND(12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11) \
  G_ROUND(13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10) \
  G_ROUND(6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5) \
  G_ROUND(10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0) \
  G_ROUND(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15) \
  G_ROUND(14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3)

// If set, every single call and every lane of a wide call that counts is reported (traces of transcripts).
extern void (*g_trace)(const u64 *in);

#define G_ROR(x, k) ((x) >> (k) | (x) << (64 - (k)))
#define G_MIX(a, b, c, d, x, y) \
  v[a] += v[b] + m[x]; \
  v[d] = G_ROR(v[d] ^ v[a], 32); \
  v[c] += v[d]; \
  v[b] = G_ROR(v[b] ^ v[c], 24); \
  v[a] += v[b] + m[y]; \
  v[d] = G_ROR(v[d] ^ v[a], 16); \
  v[c] += v[d]; \
  v[b] = G_ROR(v[b] ^ v[c], 63);
// one call: 16 words in, 8 words out
static inline void g_call(const u64 *m, u64 *out) {
  u64 v[16];
  for (int i = 0; i < 8; i++) v[i] = G_H(i), v[8 + i] = G_V(i);
  G_ROUNDS
  for (int i = 0; i < 8; i++) out[i] = G_H(i) ^ v[i] ^ v[8 + i];
}
#undef G_MIX

// one call on tag, chaining value (0 if null) and n <= 11 data words
static inline void g_hash(u64 tag, const void *cv, const void *data, int n, u64 *out) {
  u64 m[16] = {tag};
  if (cv) memcpy(m + 1, cv, 32);
  memcpy(m + 5, data, 8 * n);
  if (g_trace) g_trace(m);
  g_call(m, out);
}

#ifndef PORTABLE
#define G_MIX(a, b, c, d, x, y) \
  v[a] = _mm512_add_epi64(_mm512_add_epi64(v[a], m[x]), v[b]); \
  v[d] = _mm512_ror_epi64(vx(v[d], v[a]), 32); \
  v[c] = _mm512_add_epi64(v[c], v[d]); \
  v[b] = _mm512_ror_epi64(vx(v[b], v[c]), 24); \
  v[a] = _mm512_add_epi64(_mm512_add_epi64(v[a], m[y]), v[b]); \
  v[d] = _mm512_ror_epi64(vx(v[d], v[a]), 16); \
  v[c] = _mm512_add_epi64(v[c], v[d]); \
  v[b] = _mm512_ror_epi64(vx(v[b], v[c]), 63);
#define G_WIDE(name, first, count, zero) \
  static __attribute__((noinline, unused)) void name(const V *in, V *out) { \
    V v[16], m[16]; \
    _Pragma("GCC unroll 16") for (int i = 0; i < 16; i++) m[i] = (zero) >> i & 1 ? _mm512_setzero_si512() : in[i]; \
    _Pragma("GCC unroll 8") for (int i = 0; i < 8; i++) v[i] = _mm512_set1_epi64(G_H(i)), \
                                                        v[8 + i] = _mm512_set1_epi64(G_V(i)); \
    G_ROUNDS \
    _Pragma("GCC unroll 8") for (int i = first; i < first + count; i++) out[i - first] = \
        vx3(_mm512_set1_epi64(G_H(i)), v[i], v[8 + i]); \
  }
// eight calls at once, word i of call j in lane j of in[i]
G_WIDE(g_wide, 0, 4, 0)           // the digest
G_WIDE(g_wide_node, 0, 4, 0xe01e) // the digest of a node: no chaining value, eight data words
G_WIDE(g_wide_grind, 6, 1, 0xf000) // the word that holds the ground bits of a coin call
#undef G_MIX
#endif

// Root of a tree of G over n leaves of three digests (the last filled with zeros), as the list and the circuit file
// are hashed. A missing right child counts as zero.
void g_tree(int kind, const u8 *data, size_t bytes, u8 *root);
// the circuit digest: the root over the file, hashed with the file's length
void g_digest(const u8 *file, size_t bytes, u8 *digest);
// the session id of a statement: n items, then nt anchors, in list
void g_session(const u8 *digest, int format, const u8 *salt, const u8 *list, long n, long nt, u8 *sid);
// n nodes of one height: out[i] = G(tag(kind, tree, height, index[i]), 0, left[i] | right[i]); pairs of 64 bytes
void g_nodes(int kind, int tree, int height, long n, const u32 *index, const u8 *pairs, u8 *out);
// n columns of w words each (stride in words), chained from sid
void g_columns(int tree, const u8 *sid, long n, const u32 *index, const u64 *data, int w, long stride, u8 *out);
#endif
