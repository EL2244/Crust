// Reed-Solomon encoding by the additive FFT, for symbols of B (GFNI) and for words of F (carry-less products), and the trees over columns.
#include "seal.h"
#ifdef _OPENMP
#include <omp.h>
#else
#define omp_get_num_threads() 1
#define omp_get_thread_num() 0
#endif
static void *mem(size_t n) { size_t a = n >> 21 ? 1 << 21 : 64; void *p = aligned_alloc(a, n = (n + a - 1) & -a); if (!p) abort(); if (n >> 21) madvise(p, n, MADV_HUGEPAGE); return p; }
static void *zmem(size_t n) { return memset(mem(n), 0, n); }
static F OMH[65536];
AI F omega(u64 x) { return fx(WF[x & 65535], OMH[x >> 16]); }
// X_I(omega(x)) for I < n
static void novel(u64 x, size_t n, F *o) { o[0] = F1; for (int t = 0; (size_t)1 << t < n; t++) { F w = omega(x >> t); for (size_t i = 0, h = (size_t)1 << t; i < h && h + i < n; i++) o[h + i] = fm(o[i], w); } }
// ---- symbols. A quad is four vectors: byte e of 64 symbols. TW[i][b] holds the byte matrices of the product by t = omega(b << 8i):
// nine for Karatsuba's rule over GF(2^8), used twice, and then the four of a t in GF(2^16), the first of which serves a t in GF(2^8) ----
static u64 TW[4][256][16] __attribute__((aligned(64)));
static LM SYMV, SYMC;   // bit 32 d + c stands for x^d e_c: to a word, and from a word
static V COORD[32];     // SYMC for eight words at once, with output byte 4 e + d
static u64 byte_mat(F t, int e, int f) { u8 c[8]; for (int k = 0; k < 8; k++) c[k] = fu(lm_ap(&SYMC, fm(t, SYM[8 * f + k]))) >> 8 * e; return mat_cols(c); }   // byte f to byte e
static void encode_init(void) {
  if (TW[0][1][0]) return;
  F col[128], inv[128], out[128];
  for (int i = 1; i < 65536; i++) OMH[i] = fx(OMH[i & (i - 1)], CB[16 + __builtin_ctz(i)]);
  for (int i = 0; i < 128; i++) col[i] = fm(uf((u128)1 << i / 32), SYM[i % 32]);
  if (!lm_inv(col, inv)) abort();
  lm_make(&SYMV, col); lm_make(&SYMC, inv);
  for (int i = 0; i < 128; i++) for (int j = 0; j < 16; j++) ((u8 *)&out[i])[4 * (j % 4) + j / 4] = ((u8 *)&inv[i])[j];
  mk_ap(COORD, out);
  for (int i = 0; i < 64; i++) ((u8 *)&PM)[i] = i / 8 + 8 * (i % 8);
  for (int b = 0; b < 32; b++) {
    u32 t = fu(lm_ap(&SYMC, CB[b])), s[3] = {t & 65535, fu(lm_ap(&SYMC, fm(CB[15], lm_ap(&SYMV, uf(t >> 16))))), (t ^ t >> 16) & 65535}; u64 *m = TW[b / 8][1 << b % 8];
    for (int i = 0; i < 3; i++) { F lo = SYMV.t[0][s[i] & 255], hi = SYMV.t[0][s[i] >> 8]; m[3 * i] = byte_mat(lo, 0, 0); m[3 * i + 1] = byte_mat(fm(hi, CB[7]), 0, 0); m[3 * i + 2] = byte_mat(fx(lo, hi), 0, 0); }
    for (int i = 0; i < 4; i++) m[9 + i] = byte_mat(CB[b], i / 2, i % 2);
  }
  for (int i = 0; i < 4; i++) for (int b = 1; b < 256; b++) if (b & (b - 1)) for (int j = 0; j < 16; j++) TW[i][b][j] = TW[i][b & (b - 1)][j] ^ TW[i][b & -b][j];
}
AI void tw(u64 *m, u64 x) { U_ for (int j = 0; j < 16; j += 8) VS(m + j, vx(vx3(VL(TW[0][x & 255] + j), VL(TW[1][x >> 8 & 255] + j), VL(TW[2][x >> 16 & 255] + j)), VL(TW[3][x >> 24] + j))); }
AI int tw_class(u64 x) { return x < 256 ? 0 : x < 65536 ? 1 : 2; }
AI V afb(V x, const u64 *m) { V r; __asm__("vgf2p8affineqb $0, %2%{1to8%}, %1, %0" : "=v"(r) : "v"(x), "m"(*m)); return r; }   // the matrix is broadcast from memory
#define AB(x, i) afb(x, m + (i))
// a += t b, for t in GF(2^8), GF(2^16) or B
AI void qmac(V *a, const V *b, const u64 *m, int c) {
  if (c == 0) { U_ for (int e = 0; e < 4; e++) a[e] = vx(a[e], AB(b[e], 9)); }
  else if (c == 1) { U_ for (int e = 0; e < 4; e++) a[e] = vx3(a[e], AB(b[e & 2], 9 + 2 * (e & 1)), AB(b[e | 1], 10 + 2 * (e & 1))); }
  else {
    V s = vx(b[0], b[2]), t = vx(b[1], b[3]), p = AB(b[0], 0), p0 = AB(b[1], 1), p1 = AB(vx(b[0], b[1]), 2), q = AB(b[2], 3), r = AB(s, 6);
    a[0] = vx3(vx3(a[0], p, p0), q, AB(b[3], 4)); a[1] = vx3(vx3(a[1], p, p1), q, AB(vx(b[2], b[3]), 5));
    a[2] = vx3(vx3(a[2], p, p0), r, AB(t, 7)); a[3] = vx3(vx3(a[3], p, p1), r, AB(vx(s, t), 8));
  }
}
AI void qfly(V *a, V *b, const u64 *m, int c) { qmac(a, b, m, c); U_ for (int e = 0; e < 4; e++) b[e] = vx(b[e], a[e]); }
AI void q2(V *p, size_t n, const u64 *m, int c) {
  for (size_t i = 0; i < n; i += 4) { V a[4], b[4]; U_ for (int e = 0; e < 4; e++) a[e] = p[i + e], b[e] = p[n + i + e];
    qfly(a, b, m, c); U_ for (int e = 0; e < 4; e++) p[i + e] = a[e], p[n + i + e] = b[e]; }
}
AI void q4(V *p, size_t n, const u64 *m1, const u64 *m2, const u64 *m3, int c1, int c2) {
  for (size_t i = 0; i < n; i += 4) { V a[4][4]; U_ for (int j = 0; j < 4; j++) U_ for (int e = 0; e < 4; e++) a[j][e] = p[j * n + i + e];
    qfly(a[0], a[2], m1, c1); qfly(a[1], a[3], m1, c1); qfly(a[0], a[1], m2, c2); qfly(a[2], a[3], m3, c2);
    U_ for (int j = 0; j < 4; j++) U_ for (int e = 0; e < 4; e++) p[j * n + i + e] = a[j][e]; }
}
// four layers with twiddles in GF(2^8), on sixteen runs of len vectors, n apart; the first have vectors come from s, and the others are zero
AI void q16(V *p, const V *s, size_t have, size_t len, size_t n, u64 x) {
  for (size_t i = 0; i < len; i++) { V a[16]; U_ for (int j = 0; j < 16; j++) a[j] = j * n + i < have ? s[j * n + i] : ZE;
    U_ for (int l = 0; l < 4; l++) U_ for (int j = 0; j < 16; j++) if (!(j & 8 >> l)) { int k = j | 8 >> l; a[j] = vx(a[j], afb(a[k], &TW[0][(x << l) + (j >> (3 - l))][9])); a[k] = vx(a[k], a[j]); }
    U_ for (int j = 0; j < 16; j++) p[j * n + i] = a[j]; }
}
// three layers with twiddles in GF(2^16), on pairs of vectors
AI void q8(V *p, size_t n, u64 x) {
  u64 t[8][8] __attribute__((aligned(64)));
  U_ for (int l = 0; l < 3; l++) U_ for (int j = 0; j < 1 << l; j++) { u64 y = (x << l) + 2 * j; VS(t[(1 << l) + j], vx(VL(TW[0][y & 255] + 8), VL(TW[1][y >> 8] + 8))); }
  for (size_t i = 0; i < n; i += 2) { V a[8][2]; U_ for (int j = 0; j < 8; j++) a[j][0] = p[j * n + i], a[j][1] = p[j * n + i + 1];
    U_ for (int l = 0; l < 3; l++) U_ for (int j = 0; j < 8; j++) if (!(j & 4 >> l)) { int k = j | 4 >> l; const u64 *m = t[(1 << l) + (j >> (3 - l))];
      a[j][0] = vx3(a[j][0], AB(a[k][0], 1), AB(a[k][1], 2)); a[j][1] = vx3(a[j][1], AB(a[k][0], 3), AB(a[k][1], 4)); a[k][0] = vx(a[k][0], a[j][0]); a[k][1] = vx(a[k][1], a[j][1]); }
    U_ for (int j = 0; j < 8; j++) p[j * n + i] = a[j][0], p[j * n + i + 1] = a[j][1]; }
}
// The top layers of a transform of 2^m elements of w vectors, at the points from base on. Gives the number of layers left.
static int sym_pass(V *p, int m, u64 base, size_t w) {
  u64 m1[16] __attribute__((aligned(64))), m2[16] __attribute__((aligned(64))), m3[16] __attribute__((aligned(64))), x = base >> (m - 1);
  if (m >= 4 && x < 32) { q16(p, p, w << m, w << (m - 4), w << (m - 4), x); return m - 4; }
  if (m >= 3 && m != 4 && x < 16384) { q8(p, w << (m - 3), x); return m - 3; }
  int c = tw_class(x), d = tw_class(2 * x); tw(m1, x);
  if (m & 1 && m <= 5) { size_t n = w << (m - 1); if (c == 0) q2(p, n, m1, 0); else if (c == 1) q2(p, n, m1, 1); else q2(p, n, m1, 2); return m - 1; }
  size_t n = w << (m - 2); tw(m2, 2 * x); tw(m3, 2 * x + 2);
  if (d == 0) q4(p, n, m1, m2, m3, 0, 0); else if (c == 0) q4(p, n, m1, m2, m3, 0, 1); else if (d == 1) q4(p, n, m1, m2, m3, 1, 1);
  else if (c == 1) q4(p, n, m1, m2, m3, 1, 2); else q4(p, n, m1, m2, m3, 2, 2);
  return m - 2;
}
// values at the points base .. base + 2^m - 1 from 2^m coefficients
static void fft_sym(V *p, int m, u64 base, size_t w) {
  if (!m) return;
  int r = sym_pass(p, m, base, w);
  if (r) for (u64 j = 0; j < 1ull << (m - r); j++) fft_sym(p + (j * w << r), r, base + (j << r), w);
}
// ---- words, four to a vector. A constant t is held as (t, t x^64) ----
typedef struct { V t, s; } K;
AI K kof(F t) { return (K){_mm512_broadcast_i32x4(t), _mm512_broadcast_i32x4(fred(_mm_slli_si128(t, 8), _mm_srli_si128(t, 8)))}; }
AI V kmul(V a, K k) { V h = vx(CL(a, k.t, 0x10), CL(a, k.s, 0x11)); return vx(vx3(CL(a, k.t, 0), CL(a, k.s, 1), _mm512_bslli_epi128(h, 8)), CL(h, _mm512_set1_epi64(0x87), 1)); }
static void fft_word(V *p, int m, u64 base, size_t w) {
  if (m == 0) return;
  u64 x = base >> (m - 1); K k = kof(omega(x));
  if (m & 1 && m <= 5) {
    size_t n = w << (m - 1);
    for (size_t i = 0; i < n; i++) { V a = vx(p[i], kmul(p[n + i], k)); p[i] = a; p[n + i] = vx(p[n + i], a); }
    if (m > 1) fft_word(p, m - 1, base, w), fft_word(p + n, m - 1, base + (1ull << (m - 1)), w);
    return;
  }
  size_t n = w << (m - 2); K k2 = kof(omega(2 * x)), k3 = kof(omega(2 * x + 2));
  for (size_t i = 0; i < n; i++) {
    V a = p[i], b = p[n + i], c = p[2 * n + i], d = p[3 * n + i];
    a = vx(a, kmul(c, k)); c = vx(c, a); b = vx(b, kmul(d, k)); d = vx(d, b); a = vx(a, kmul(b, k2)); c = vx(c, kmul(d, k3));
    p[i] = a; p[n + i] = vx(a, b); p[2 * n + i] = c; p[3 * n + i] = vx(c, d);
  }
  if (m > 2) for (u64 j = 0; j < 4; j++) fft_word(p + j * n, m - 2, base + (j << (m - 2)), w);
}
// one row of 2^m >= 8 words; the two low layers run inside a vector
static void fft_row(V *p, int m, u64 base) {
  fft_word(p, m - 2, base >> 2, 1);
  const V b1 = _mm512_maskz_broadcast_i32x4(0xff00, CB[1]);
  for (size_t i = 0; i < (size_t)1 << (m - 2); i++) {
    u64 x = base + 4 * i; V a = p[i], t = _mm512_maskz_broadcast_i32x4(0x00ff, omega(x >> 1));
    a = vx(a, vm(_mm512_shuffle_i64x2(a, a, 0xee), t)); a = _mm512_mask_xor_epi64(a, 0xf0, a, _mm512_shuffle_i64x2(a, a, 0x44));
    t = _mm512_maskz_xor_epi64(0x33, _mm512_broadcast_i32x4(omega(x)), b1);
    a = vx(a, vm(_mm512_shuffle_i64x2(a, a, 0xf5), t)); p[i] = _mm512_mask_xor_epi64(a, 0xcc, a, _mm512_shuffle_i64x2(a, a, 0xa0));
  }
}

// ---- a committed table: k places of w vectors; pi only at level 0 ----
enum { WIRE, PLANES, WORDS };   // level 0 (bytes as sent, encoded in two quads), R = 4 (one quad), R = 5 (32 words)
typedef struct {
  int kind, tree, w, m, in, dp, bytes; u64 k, N;   // m = lg k, in = lg of the blocks that stay in cache
  const V *f; const F *pi; Dg sid;
  V *strips; size_t cw, sw; int run;              // the table again, in strips of width cw and size sw; four spare vectors follow each 2^run
  u64 *node[33][4];                               // lanes of the digests at heights 3 and up
} Code;
AI void fft_code(const Code *c, V *p, int m, u64 base, size_t w) { if (c->kind == WORDS) fft_word(p, m, base, w); else fft_sym(p, m, base, w); }
// the bytes as sent are cut into planes
AI void planes(const Code *c, V *p, const V *s, size_t n) {
  if (c->kind != WIRE) { if (p != s) memcpy(p, s, 64 * n); return; }
  for (size_t i = 0; i < n; i += 4) {
    const V x = _mm512_set_epi64(13, 9, 5, 1, 12, 8, 4, 0), y = _mm512_set_epi64(15, 11, 7, 3, 14, 10, 6, 2);
    V u = _mm512_permutex2var_epi64(s[i], x, s[i + 1]), v = _mm512_permutex2var_epi64(s[i], y, s[i + 1]), r = _mm512_permutex2var_epi64(s[i + 2], x, s[i + 3]), t = _mm512_permutex2var_epi64(s[i + 2], y, s[i + 3]);
    p[i] = _mm512_shuffle_i64x2(u, r, 0x44); p[i + 1] = _mm512_shuffle_i64x2(u, r, 0xee); p[i + 2] = _mm512_shuffle_i64x2(v, t, 0x44); p[i + 3] = _mm512_shuffle_i64x2(v, t, 0xee);
  }
}
// n vectors of the table from number q on
AI void load(const Code *c, V *p, size_t q, size_t n) {
  size_t end = c->k * c->w, a = q >= end ? 0 : end - q < n ? end - q : n;
  planes(c, p, c->f + q, a); memset(p + a, 0, 64 * (n - a));
}
AI size_t padded(size_t i, int run) { return i + (i >> run << 2); }   // against conflicts in the cache
#define LANE _mm512_set_epi64(7ull << 32, 6ull << 32, 5ull << 32, 4ull << 32, 3ull << 32, 2ull << 32, 1ull << 32, 0)
// Memory traffic that runs beside the hashing, one line of each stream a round: a finished strip goes out to the next coset's buffer,
// in runs of 2^cw lines that are gap apart, and the next strip of the table and the next block come into cache.
typedef struct { const V *from, *block, *table; V *to; size_t n, nb, nt, i, gap; int cw, run; } Side;
static const V zeros[4];
AI size_t strip_at(const Side *s, size_t i) { return (i >> s->cw) * s->gap + (i & ((1 << s->cw) - 1)); }
AI void side_next(Side *s, const V **p, V **o) {   // the next four lines of each stream
  if (s->i < s->n) p[0] = s->from + padded(s->i, s->run), *o = s->to + strip_at(s, s->i), s->i += 4; else p[0] = *o = 0;
  if (s->nb) p[1] = s->block, s->block += 4, s->nb -= 4; else p[1] = zeros;
  if (s->nt) p[2] = s->table, s->table += 4, s->nt -= 4; else p[2] = zeros;
}
static void side_flush(Side *s) {
  for (; s->i < s->n; s->i++) _mm512_stream_si512(s->to + strip_at(s, s->i), s->from[padded(s->i, s->run)]);
  _mm_sfence();
}
static void __attribute__((noinline)) G8side(const V in[16], V out[4], Side *s) {
  u64 h[8] = {H0, IV[1], IV[2], IV[3], IV[4], IV[5], H6, H7}; V v[16], *o[3]; const V *p[3][3]; int r = 0;
  U_ for (int i = 0; i < 3; i++) side_next(s, p[i], o + i);
  U_ for (int i = 0; i < 8; i++) v[i] = _mm512_set1_epi64(h[i]), v[8 + i] = _mm512_set1_epi64(i == 4 ? IV[4] ^ 128 : i == 6 ? ~IV[6] : IV[i]);
#define Q(a, b, c, d, x, y) QG(_mm512_add_epi64, vx, _mm512_ror_epi64, a, b, c, d, x, y)
#define SIDE_ROUND(...) if (o[r / 4]) _mm512_stream_si512(o[r / 4] + r % 4, p[r / 4][0][r % 4]); \
  _mm_prefetch(p[r / 4][1] + r % 4, _MM_HINT_T1); _mm_prefetch(p[r / 4][2] + r % 4, _MM_HINT_T1); r++; ROUND(__VA_ARGS__)
  ROUNDS(SIDE_ROUND)
#undef Q
  U_ for (int i = 0; i < 4; i++) out[i] = vx3(_mm512_set1_epi64(h[i]), v[i], v[8 + i]);
}
// digests of eight columns from their n lanes (padded with zeros to a multiple of 11); ix = their numbers, shifted into the tag
AI void hash_lanes(const V *lane, int n, int tree, V ix, Dg sid, V d[4], Side *s) {
  V in[16]; int h = (n - 1) / 11; U_ for (int i = 0; i < 4; i++) in[1 + i] = _mm512_set1_epi64(sid.w[i]);
  for (int j = 0; j <= h; j++) {
    in[0] = _mm512_or_si512(ix, _mm512_set1_epi64(tag(4, tree, h - j, !j, 0, 0)));
    U_ for (int i = 0; i < 11; i++) in[5 + i] = lane[11 * j + i];
    if (s) G8side(in, d, s); else G8d(in, d);
    U_ for (int i = 0; i < 4; i++) in[1 + i] = d[i];
  }
}
// lanes of eight encoded columns, in the order in which they are sent
AI void to_lanes(const Code *c, const V *p, const V *pi, V lane[66]) {
  for (int z = 0; z < c->w; z++) {
    V a[8]; U_ for (int j = 0; j < 8; j++) a[j] = p[j * c->w + z];
    t8(a); if (c->kind == WIRE) { U_ for (int j = 0; j < 8; j++) lane[32 * (z >> 2) + 4 * j + (z & 3)] = a[j]; } else { U_ for (int j = 0; j < 8; j++) lane[8 * z + j] = a[j]; }
  }
  if (pi) lane[64] = _mm512_permutex2var_epi64(pi[0], _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0), pi[1]), lane[65] = _mm512_permutex2var_epi64(pi[0], _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1), pi[1]);
  else lane[8 * c->w] = lane[8 * c->w + 1] = ZE;
}
// nodes i .. i + 7 at height h from sixteen children
static void hash_nodes(int tree, int h, u64 i, const V a[4], const V b[4], V d[4]) {
  V in[16]; in[0] = _mm512_add_epi64(_mm512_set1_epi64(tag(5, tree, h, 0, 0, i)), LANE);
  U_ for (int j = 0; j < 4; j++) in[1 + j] = ZE, in[5 + j] = _mm512_permutex2var_epi64(a[j], _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0), b[j]), in[9 + j] = _mm512_permutex2var_epi64(a[j], _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1), b[j]);
  in[13] = in[14] = in[15] = ZE; g8(in, d, 4);
}
// n encoded columns from number x on, down to the nodes of height 3
static void hash_block(const Code *c, const V *p, const V *pi, u64 x, size_t n, Side *s) {
  for (size_t i = 0; i < n; i += 64) {
    V d[8][4], lane[66];
    for (int j = 0; j < 8; j++) { to_lanes(c, p + (i + 8 * j) * c->w, pi ? pi + (i + 8 * j) / 4 : 0, lane);
      hash_lanes(lane, c->bytes / 8, c->tree, _mm512_add_epi64(_mm512_set1_epi64((x + i + 8 * j) << 32), LANE), c->sid, d[j], s); }
    for (int h = 1; h <= 3; h++) for (int j = 0; j < 8 >> h; j++) hash_nodes(c->tree, h, ((x + i) >> h) + 8 * j, d[2 * j], d[2 * j + 1], d[j]);
    for (int j = 0; j < 4; j++) VS(c->node[3][j] + (x + i) / 8, d[0][j]);
  }
}
// the last m layers of a block, hashed piece by piece while it is in cache
static void finish_block(const Code *c, V *p, int m, const V *pi, u64 x, Side *s) {
  if (x >= c->N) return;
  if (m <= 6 || c->kind == WORDS) { size_t n = m < 6 ? 64 : 1 << m; for (size_t i = 0; i < n; i += 1 << m) fft_code(c, p + i * c->w, m, x + i, c->w); hash_block(c, p, pi, x, x + n > c->N ? c->N - x : n, s); return; }
  int r = sym_pass(p, m, x, c->w);
  if (r < 6) { for (u64 j = 0; j < 1ull << m; j += 1 << r) fft_sym(p + j * c->w, r, x + j, c->w); hash_block(c, p, pi, x, x + (1 << m) > c->N ? c->N - x : 1 << m, s); }
  else for (u64 j = 0; j < 1ull << m; j += 1 << r) finish_block(c, p + j * c->w, r, pi ? pi + j / 4 : 0, x + j, s);
}
static void unpad(const Code *c, V *p, const V *s, size_t n) { for (size_t i = 0; i < n; i += 4) { size_t j = padded(i, c->run); if (j < c->sw) memcpy(p + i, s + j, 256); else memset(p + i, 0, 256); } }
static void row_coset(const Code *c, V *o, u64 base) { size_t n = (size_t)16 << c->m; memcpy(o, c->pi, 16 * c->k); memset((F *)o + c->k, 0, n - 16 * c->k); fft_row(o, c->m, base); }
static Dg code_commit(Code *c) {
  int m = c->m = lg(c->k), w = c->w = c->kind == PLANES ? 4 : 8; u64 N = c->N; c->dp = lg(N); c->bytes = 64 * w + (c->pi ? 16 : 0);
  int in = c->in = w << m <= 8192 ? m : m <= 20 && w == 8 ? 9 : 10, top = m - in;
  for (int h = 3; h <= c->dp; h++) for (int j = 0; j < 4; j++) c->node[h][j] = zmem(8 * ((N >> h) + 32));
  if (!top) {   // whole cosets in cache, at least 64 columns at a time
    size_t n = m < 6 ? 64 : 1 << m;
#pragma omp parallel
    { V *p = mem(64 * w * n);
#pragma omp for schedule(dynamic, 8)
      for (u64 x = 0; x < N; x += n) { for (size_t i = 0; i < n; i += 1 << m) load(c, p + i * w, 0, w << m); finish_block(c, p, m, 0, x, 0); }
      free(p); }
  } else {
    // A coset is 2^top blocks. Its top layers run on strips through the blocks, one coset ahead of the low layers and the hashing.
    size_t blk = (size_t)w << in, nb = (size_t)1 << top, cw = c->cw = blk >> top < 4 ? 4 : blk >> top, ns = blk / cw, per = nb / ns, gap = blk + 36;
    size_t ne = (c->k + (1 << in) - 1) >> in, sw, run = c->run = lg(cw) + top - (top >= 4 ? 4 : 0); sw = c->sw = padded(ne * cw, run);
    V *buf = mem(128 * gap << top), *pi = c->pi ? mem(32 << m) : 0; c->strips = mem(64 * sw * ns);
#pragma omp parallel
    { V *p = mem(64 * ((cw << top > blk ? cw << top : blk) + 64)); int nt = omp_get_num_threads(), me = omp_get_thread_num(); size_t s0 = ns * me / nt, s1 = ns * (me + 1) / nt;
#pragma omp for
      for (size_t i = 0; i < ne; i++) { load(c, p, i * blk, blk); for (size_t j = 0; j < blk; j++) _mm512_stream_si512(c->strips + j / cw * sw + padded(i * cw + j % cw, run), p[j]); _mm_sfence(); }
      for (u64 x = 0, odd = 0; x < N + (1ull << m); x += 1ull << m, odd ^= 1) {   // strips of the coset at x, blocks of the one before
        V *cur = buf + (gap << top) * !odd, *nxt = buf + (gap << top) * odd; Side sd = {.cw = lg(cw), .gap = gap, .run = run};
        if (pi && x < N && me == (x >> m) % nt) row_coset(c, pi + (odd << (m - 2)), x);
        for (size_t s = s0; s < s1; s++) {
          sd.table = c->strips + s * sw; sd.nt = x < N ? sw : 0;
          for (size_t i = s * per; x && i < (s + 1) * per; i++) { u64 y = x - (1ull << m) + (i << in); if (y >= N) break;
            sd.block = cur + (i + 1) * gap; sd.nb = i + 1 < s1 * per ? blk : 0;
            finish_block(c, cur + i * gap, in, pi ? pi + (!odd << (m - 2)) + (i << in) / 4 : 0, y, &sd); }
          side_flush(&sd); if (x >= N) continue;
          const V *src = c->strips + s * sw; u64 y = x >> in;
          if (c->kind != WORDS && top >= 4 && y >> (top - 1) < 32) { size_t n = (1 << run) + 4; q16(p, src, sw, 1 << run, n, y >> (top - 1)); for (u64 j = 0; j < 16; j++) fft_sym(p + j * n, top - 4, y + (j << (top - 4)), cw); sd.run = run; }
          else unpad(c, p, src, cw << top), fft_code(c, p, top, y, cw), sd.run = 63;
          sd.from = p; sd.to = nxt + s * cw; sd.i = 0; sd.n = cw << top;
        }
        side_flush(&sd);
#pragma omp barrier
      }
      free(p); }
    free(buf); free(pi);
  }
  for (int h = 4; h <= c->dp; h++) {
    u64 n = (N + (1ull << h) - 1) >> h;
#pragma omp parallel for if (n > 1024)
    for (u64 i = 0; i < n; i += 8) { V a[4], b[4], d[4]; for (int j = 0; j < 4; j++) a[j] = VL(c->node[h - 1][j] + 2 * i), b[j] = VL(c->node[h - 1][j] + 2 * i + 8);
      hash_nodes(c->tree, h, i, a, b, d); for (int j = 0; j < 4; j++) _mm512_mask_storeu_epi64(c->node[h][j] + i, n - i < 8 ? (1 << (n - i)) - 1 : 255, d[j]); }
  }
  return (Dg){{c->node[c->dp][0][0], c->node[c->dp][1][0], c->node[c->dp][2][0], c->node[c->dp][3][0]}};
}
static void code_free(Code *c) { for (int h = 3; h <= c->dp; h++) for (int j = 0; j < 4; j++) free(c->node[h][j]), c->node[h][j] = 0; c->dp = 0; free(c->strips); c->strips = 0; }

// Halve 2^m elements of w vectors toward each point of a sorted list x (points counted in elements), down to 2^stop elements, written to out.
static void descend(const Code *c, int words, const V *p, V *tmp, int m, int stop, size_t w, const u64 *x, int n, V *out, size_t stride) {
  if (m == stop) { for (int i = 0; i < n; i++) memcpy(out + i * stride, p, 64 * w << stop); return; }
  size_t h = w << (m - 1);
  for (int i = 0, j; i < n; i = j) {
    u64 u = x[i] >> (m - 1); for (j = i; j < n && x[j] >> (m - 1) == u;) j++;
    if (words) { K k = kof(omega(u)); for (size_t s = 0; s < h; s++) tmp[s] = vx(p[s], kmul(p[h + s], k)); }
    else { u64 m1[16] __attribute__((aligned(64))); tw(m1, u);
#define RUN(cl) for (size_t s = 0; s < h; s += 4) { V a[4]; U_ for (int e = 0; e < 4; e++) a[e] = p[s + e]; qmac(a, p + h + s, m1, cl); U_ for (int e = 0; e < 4; e++) tmp[s + e] = a[e]; }
      int cl = tw_class(u); if (cl == 0) RUN(0) else if (cl == 1) RUN(1) else RUN(2)
    }
    descend(c, words, tmp, tmp + h, m - 1, stop, w, x + i, j - i, out + i * stride, stride);
  }
}
// The same for one strip of symbols whose four top layers have their twiddles in GF(2^8): these run in registers, along the tree of the points' prefixes
// (t[l] = matrices at depth l, first[l] = the first child of each node). The other layers are one sum, with the matrices cf of its coefficients in GF(2^16).
typedef struct { int n[4], first[4][129]; u64 t[4][128], *cf; } Prefixes;
static void descend4(const Prefixes *T, const V *src, size_t have, size_t run, size_t cw, V *half, int n, const int *leaf, V *out, size_t stride) {
  for (size_t s = 0; s < run; s++) {
    V a[16], b[8], c[4], d[2]; U_ for (int i = 0; i < 16; i++) a[i] = i * (run + 4) + s < have ? src[i * (run + 4) + s] : ZE;
    for (int i = 0; i < T->n[0]; i++) { U_ for (int e = 0; e < 8; e++) b[e] = vx(a[e], afb(a[8 + e], T->t[0] + i));
      for (int j = T->first[0][i]; j < T->first[0][i + 1]; j++) { U_ for (int e = 0; e < 4; e++) c[e] = vx(b[e], afb(b[4 + e], T->t[1] + j));
        for (int k = T->first[1][j]; k < T->first[1][j + 1]; k++) { U_ for (int e = 0; e < 2; e++) d[e] = vx(c[e], afb(c[2 + e], T->t[2] + k));
          for (int l = T->first[2][k]; l < T->first[2][k + 1]; l++) half[l * (run + 4) + s] = vx(d[0], afb(d[1], T->t[3] + l)); } } }
  }
  for (int i = 0; i < n; i++) for (size_t q = 0; q < cw; q += 4) {
    V a[4] = {ZE, ZE, ZE, ZE}; const V *h = half + leaf[i] * (run + 4) + q; const u64 *m = T->cf + i * (run / cw) * 4 - 9;
    for (size_t j = 0; j < run / cw; j++) qmac(a, h + j * cw, m + 4 * j, 1);
    U_ for (int e = 0; e < 4; e++) _mm512_stream_si512(out + i * stride + q + e, a[e]);
  }
}
// the lanes of the eight columns of each group g[i] (sorted)
static void code_groups(const Code *c, const u64 *g, int n, V (*lane)[66]) {
  int m = c->m < 3 ? 3 : c->m, in = c->m > c->in ? c->in : m, top = m - in, w = c->w, words = c->kind == WORDS; size_t blk = (size_t)w << in, cw = top ? c->cw : blk;
  u64 x[128]; V *mid = mem(64 * blk * n), *pi = mem(128 * n);
  int quick = !words && top >= 4 && c->dp - c->m <= 4 && c->dp - in <= 16, leaf[128]; size_t run = cw << top >> 4; Prefixes T = {{0}};
  for (int i = 0; i < n; i++) x[i] = g[i] << 3 >> in;
  if (quick) {
    size_t nc = run / cw; T.cf = mem(32 * n * nc);
    for (int i = 0; i < n; i++) {
      for (int l = 0; l < 4; l++) if (!i || (x[i] ^ x[i - 1]) >> (top - 1 - l)) { T.first[l][T.n[l]] = l < 3 ? T.n[l + 1] : 0; T.t[l][T.n[l]++] = TW[0][x[i] >> (top - 1 - l)][9]; }
      leaf[i] = T.n[3] - 1; F *w = mem(16 * nc); novel(x[i], nc, w);
      for (size_t j = 0; j < nc; j++) for (int e = 0; e < 4; e++) T.cf[4 * (i * nc + j) + e] = byte_mat(w[j], e / 2, e % 2);
      free(w);
    }
    for (int l = 0; l < 3; l++) T.first[l][T.n[l]] = T.n[l + 1];
  }
#pragma omp parallel
  { V *p = mem(128 * (cw << top > blk ? cw << top : blk)), *half = mem(64 * (run + 4) * n);
#pragma omp for schedule(dynamic, 4)
    for (size_t s = 0; s < blk; s += cw) {
      if (!top) { load(c, p, 0, blk); descend(c, words, p, p, 0, 0, cw, x, n, mid, blk); continue; }
      const V *src = c->strips + s / cw * c->sw;
      if (quick) descend4(&T, src, c->sw, run, cw, half, n, leaf, mid + s, blk);
      else unpad(c, p, src, cw << top), descend(c, words, p, p + (cw << top), top, 0, cw, x, n, mid + s, blk);
    }
    _mm_sfence();
    if (c->pi) {
#pragma omp single
      { V *r = zmem(32 << m); u64 y[128]; memcpy(r, c->pi, 16 * c->k); for (int i = 0; i < n; i++) y[i] = 2 * g[i];
        descend(c, 1, r, r + (1 << (m - 2)), m - 2, 1, 1, y, n, pi, 2); free(r); }
    }
#pragma omp for
    for (int i = 0; i < n; i++) { V o[64]; u64 y = 8 * g[i];
      descend(c, words, mid + i * blk, p, in, 3, w, &y, 1, o, 0); fft_code(c, o, 3, y, w);
      if (c->pi) fft_row(pi + 2 * i, 3, y);
      to_lanes(c, o, c->pi ? pi + 2 * i : 0, lane[i]); }
    free(p); free(half); }
  free(mid); free(pi); free(T.cf);
}
