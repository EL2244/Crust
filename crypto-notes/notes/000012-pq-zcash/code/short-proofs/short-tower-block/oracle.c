// Trees, columns and the session id under G.
#include "interface.h"
#include "oracle.h"
void (*g_trace)(const u64 *in);

#ifndef PORTABLE
// word w of eight records that lie stride bytes apart; records from n on repeat the first
static inline V gather(const void *base, long stride, long n, int w) {
  V at = _mm512_mullo_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm512_set1_epi64(stride));
  at = _mm512_maskz_mov_epi64(n < 8 ? (1 << n) - 1 : 255, at);
  return _mm512_i64gather_epi64(at, (const u8 *)base + 8 * w, 1);
}
static inline void scatter(u8 *out, long n, const V *d) {
  u64 t[4][8];
  for (int w = 0; w < 4; w++) VS(t[w], d[w]);
  for (int j = 0; j < 8 && j < n; j++)
    for (int w = 0; w < 4; w++) memcpy(out + 32 * j + 8 * w, &t[w][j], 8);
}
static inline V tags(u64 tag, const u32 *index, long first, long n) {
  V i = index ? _mm512_cvtepu32_epi64(_mm256_maskz_loadu_epi32(n < 8 ? (1 << n) - 1 : 255, index + first))
              : _mm512_add_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm512_set1_epi64(first));
  return _mm512_or_si512(_mm512_set1_epi64(tag), _mm512_slli_epi64(i, 32));
}
static void trace(const V *m, long n) {
  for (int j = 0; j < 8 && j < n; j++) {
    u64 x[16];
    for (int w = 0; w < 16; w++) x[w] = ((const u64 *)(m + w))[j];
    g_trace(x);
  }
}
#endif

void g_nodes(int kind, int tree, int height, long n, const u32 *index, const u8 *pairs, u8 *out) {
  u64 tag = g_tag(kind, tree, height, 0, 0, 0);
#ifndef PORTABLE
  for (long i = 0; i < n; i += 8) {
    V m[16] = {tags(tag, index, i, n - i)}, d[4];
    for (int w = 0; w < 8; w++) m[5 + w] = gather(pairs + 64 * i, 64, n - i, w);
    if (g_trace) trace(m, n - i);
    g_wide_node(m, d);
    scatter(out + 32 * i, n - i, d);
  }
#else
  for (long i = 0; i < n; i++) {
    u64 d[8];
    g_hash(tag | (u64)(index ? index[i] : i) << 32, 0, pairs + 64 * i, 8, d);
    memcpy(out + 32 * i, d, 32);
  }
#endif
}

void g_columns(int tree, const u8 *sid, long n, const u32 *index, const u64 *data, int w, long stride, u8 *out) {
  int last = (w - 1) / 11;
#ifndef PORTABLE
  for (long i = 0; i < n; i += 8) {
    V m[16];
    for (int k = 0; k < 4; k++) m[1 + k] = _mm512_set1_epi64(((const u64 *)sid)[k]);
    for (int b = 0; b <= last; b++) {
      m[0] = tags(g_tag(G_COLUMN, tree, last - b, !b, 0, 0), index, i, n - i);
      for (int k = 0; k < 11; k++)
        m[5 + k] = 11 * b + k < w ? gather(data + stride * i, 8 * stride, n - i, 11 * b + k) : _mm512_setzero_si512();
      if (g_trace) trace(m, n - i);
      g_wide(m, m + 1);
    }
    scatter(out + 32 * i, n - i, m + 1);
  }
#else
  for (long i = 0; i < n; i++) {
    u64 d[8];
    memcpy(d, sid, 32);
    for (int b = 0; b <= last; b++)
      g_hash(g_tag(G_COLUMN, tree, last - b, !b, 0, index ? index[i] : i), d, data + stride * i + 11 * b,
             b < last ? 11 : w - 11 * b, d);
    memcpy(out + 32 * i, d, 32);
  }
#endif
}

void g_tree(int kind, const u8 *data, size_t bytes, u8 *root) {
  long n = (bytes + 95) / 96, full = bytes / 96;
  u8 *d = malloc(32 * n + 96);
  long i = 0;
#ifndef PORTABLE
  _Pragma("omp parallel for if(full > 1 << 16)")
  for (long k = 0; k < full / 8; k++) {
    V m[16] = {tags(kind, 0, 8 * k, 8)}, o[4];
    for (int w = 0; w < 12; w++) m[1 + w] = gather(data + 768 * k, 96, 8, w);
    if (g_trace) trace(m, 8);
    g_wide(m, o);
    scatter(d + 256 * k, 8, o);
  }
  i = full & -8;
#endif
  for (; i < n || !i; i++) {
    u64 leaf[12] = {0}, o[8];
    memcpy(leaf, data + 96 * i, i < full ? 96 : bytes - 96 * i);
    g_hash(g_tag(kind, 0, 0, 0, 0, i), leaf, leaf + 4, 8, o);
    memcpy(d + 32 * i, o, 32);
  }
  for (int h = 1; n > 1; h++) {
    memset(d + 32 * n, 0, 32);
    n = (n + 1) / 2;
    g_nodes(kind, 0, h, n, 0, d, d);
  }
  memcpy(root, d, 32);
  free(d);
}

void g_digest(const u8 *file, size_t bytes, u8 *digest) {
  u64 root[4], length = bytes, o[8];
  g_tree(G_FILE, file, bytes, (u8 *)root);
  g_hash(G_DIGEST, root, &length, 1, o);
  memcpy(digest, o, 32);
}

void g_session(const u8 *digest, int format, const u8 *salt, const u8 *list, long n, long nt, u8 *sid) {
  u64 data[9], o[8];
  g_tree(G_LIST, list, 32 * (n + nt), (u8 *)data);
  data[4] = n | (u64)(format % 256 + 256 * nt) << 32;
  memcpy(data + 5, salt, 32);
  g_hash(G_SESSION, digest, data, 9, o);
  memcpy(sid, o, 32);
}
