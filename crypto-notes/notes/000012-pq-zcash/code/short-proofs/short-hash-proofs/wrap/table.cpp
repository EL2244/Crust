// table.cpp: see table.h. Products in F are 4 x 4 blocks of 8 x 8 bit matrices, applied by GFNI to byte planes.
#include "table.h"

namespace wrap {
namespace {
typedef __m512i V;
struct alignas(64) Matrix {
  u64 m[16]; // m[4 o + i]: from input byte i to output byte o
};
const Matrix *matrices() { // of the points a, a 2^11 and a 2^22, for a < 2^11
  static vector<Matrix> t = [] {
    vector<Matrix> t(3 * 2048);
    for (int b = 0; b < 32; b++) {
      Matrix x = {};
      for (int u = 0; u < 32; u++) {
        u32 y = tower().coordinate(mul(tower().cantor[b], tower().cantor[u]));
        for (int o = 0; o < 32; o++) x.m[4 * (o / 8) + u / 8] |= u64(y >> o & 1) << (8 * (7 - o % 8) + u % 8);
      }
      Matrix *p = &t[2048 * (b / 11)];
      for (int i = 0, s = 1 << b % 11; i < s; i++)
        for (int j = 0; j < 16; j++) p[s + i].m[j] = p[i].m[j] ^ x.m[j];
    }
    return t;
  }();
  return t.data();
}
#define AFFINE(x, j) _mm512_gf2p8affine_epi64_epi8(x, _mm512_set1_epi64(t.m[j]), 0)
WRAP_INLINE void butterflies(const V *in, V *out, int span, const Matrix &t) { // span points of four planes
  for (int i = 0; i < 4 * span; i += 4) {
    const V *a = in + i, *b = a + 4 * span;
    V b0 = b[0], b1 = b[1], b2 = b[2], b3 = b[3];
    V y0 = xor3(xor3(a[0], AFFINE(b0, 0), AFFINE(b1, 1)), AFFINE(b2, 2), AFFINE(b3, 3));
    V y1 = xor3(xor3(a[1], AFFINE(b0, 4), AFFINE(b1, 5)), AFFINE(b2, 6), AFFINE(b3, 7));
    V y2 = xor3(xor3(a[2], AFFINE(b0, 8), AFFINE(b1, 9)), AFFINE(b2, 10), AFFINE(b3, 11));
    V y3 = xor3(xor3(a[3], AFFINE(b0, 12), AFFINE(b1, 13)), AFFINE(b2, 14), AFFINE(b3, 15));
    V *c = out + i, *d = c + 4 * span;
    c[0] = y0, c[1] = y1, c[2] = y2, c[3] = y3;
    d[0] = b0 ^ y0, d[1] = b1 ^ y1, d[2] = b2 ^ y2, d[3] = b3 ^ y3;
  }
}
WRAP_INLINE void transpose8(V *a) {
  V b[8];
  for (int i = 0; i < 4; i++)
    b[2 * i] = _mm512_unpacklo_epi64(a[2 * i], a[2 * i + 1]), b[2 * i + 1] = _mm512_unpackhi_epi64(a[2 * i], a[2 * i + 1]);
  for (int j = 0; j < 2; j++) {
    V p = _mm512_shuffle_i64x2(b[j], b[2 + j], 0x88), q = _mm512_shuffle_i64x2(b[j], b[2 + j], 0xdd);
    V r = _mm512_shuffle_i64x2(b[4 + j], b[6 + j], 0x88), s = _mm512_shuffle_i64x2(b[4 + j], b[6 + j], 0xdd);
    a[j] = _mm512_shuffle_i64x2(p, r, 0x88), a[2 + j] = _mm512_shuffle_i64x2(q, s, 0x88);
    a[4 + j] = _mm512_shuffle_i64x2(p, r, 0xdd), a[6 + j] = _mm512_shuffle_i64x2(q, s, 0xdd);
  }
}
} // namespace

Table::Table(int slice, const u32 *symbol, int rows, int k, int tops, int height, int arity)
    : slice(slice), rows(rows), k(k), tops(tops), height(height), arity(arity), m(std::max(7, ceil_log2(k))),
      low((m - 3) / arity * arity), level(height + 1) {
  int groups = (rows + 63) / 64;
  planes.reset(size_t(4 * groups) << m);
  for (int i = 0; i < rows; i++) // row 16 u + 4 s + j of a group sits at byte 16 s + 4 u + j, which unpacking undoes
    for (int e = 0; e < k; e++)
      for (int p = 0; p < 4; p++)
        ((u8 *)&planes[((size_t(i / 64) << m) + e) * 4 + p])[i / 4 % 4 * 16 + i / 16 % 4 * 4 + i % 4] = symbol[i * k + e] >> 8 * p;
  level[low].resize(size_t(tops) << (height - low));
  matrices();
#pragma omp parallel
  {
    Big<V> buffer((size_t(4 * groups + 3) << m) + 64);
#pragma omp for schedule(dynamic, 4)
    for (u32 b = 0; b < u32(tops) << (height - m); b++) block(b, &level[low][size_t(b) << (m - low)], nullptr, buffer.p);
  }
  for (int h = low + arity; h <= height; h += arity) {
    level[h].resize(size_t(tops) << (height - h));
    size_t n = level[h].size();
#pragma omp parallel for
    for (size_t i = 0; i < n; i += 8) {
      V s[25] = {}, at = _mm512_min_epu64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7) + long(i), _mm512_set1_epi64(n - 1));
      for (int j = 0; j < 4 << arity; j++)
        s[j] = _mm512_i64gather_epi64(_mm512_slli_epi64(at, 2 + arity), &level[h - arity][0][0] + j, 8);
      s[TAG] = at + long(tag(slice, NODE, h, 0)), keccak8_digest(s);
      for (int j = 0; j < 4; j++) _mm512_i64scatter_epi64(&level[h][0][0] + j, _mm512_slli_epi64(at, 2), s[j], 8);
    }
  }
}
// Encodes and hashes the points of block b. Vector lane s follows the s-th eighth of the block.
void Table::block(u32 b, Digest *top, vector<vector<Digest>> *all, V *buffer) const {
  int groups = (rows + 63) / 64, size = 1 << m, lanes = rows / 2, part = size / 8;
  Matrix *twiddle = (Matrix *)(buffer + (size_t(4 * groups) << m));
  V *node = (V *)(twiddle + size);
  const Matrix *t = matrices();
  for (int j = m; j--;) { // level j uses twiddle[(size >> (j + 1)) + s]
    u32 base = b << m >> j;
    const V *p = (const V *)&t[2048 + (base >> 11 & 2047)], *q = (const V *)&t[4096 + (base >> 22)];
    V hi0 = p[0] ^ q[0], hi1 = p[1] ^ q[1];
    for (int s = 0; s < size >> (j + 1); s++) {
      const V *r = (const V *)&t[(base & 2047) + 2 * s];
      V *o = (V *)&twiddle[(size >> (j + 1)) + s];
      o[0] = r[0] ^ hi0, o[1] = r[1] ^ hi1;
    }
  }
  for (int g = 0; g < groups; g++) {
    V *a = buffer + (size_t(4 * g) << m);
    butterflies(&planes[size_t(4 * g) << m], a, size / 2, twiddle[1]);
    for (int j = m - 2; j >= 6; j--)
      for (int s = 0; s < size >> (j + 1); s++) butterflies(a + (8 * s << j), a + (8 * s << j), 1 << j, twiddle[(size >> (j + 1)) + s]);
    for (int c = 0; c < size; c += 64)
      for (int j = 5; j >= 0; j--)
        for (int s = c >> (j + 1); s < (c + 64) >> (j + 1); s++)
          butterflies(a + (8 * s << j), a + (8 * s << j), 1 << j, twiddle[(size >> (j + 1)) + s]);
  }
  V index = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);
  for (int i = 0; i < part; i++) {
    V lane[32 * 8 + 20];
    for (int g = 0; g < groups; g++) {
      V *o = lane + 32 * g;
      for (int s = 0; s < 8; s++) {
        const V *p = buffer + (size_t(4 * g) << m) + 4 * (s * part + i);
        V a = _mm512_unpacklo_epi8(p[0], p[1]), c = _mm512_unpacklo_epi8(p[2], p[3]);
        V d = _mm512_unpackhi_epi8(p[0], p[1]), e = _mm512_unpackhi_epi8(p[2], p[3]);
        o[s] = _mm512_unpacklo_epi16(a, c), o[8 + s] = _mm512_unpackhi_epi16(a, c);
        o[16 + s] = _mm512_unpacklo_epi16(d, e), o[24 + s] = _mm512_unpackhi_epi16(d, e);
      }
      for (int u = 0; u < 4 && 32 * g + 8 * u < lanes; u++) transpose8(o + 8 * u);
    }
    V s[25], x = index * long(part) + long((u64(b) << m) + i);
    for (int j = 0, at = 0; j < leaf_calls(lanes); j++) {
      for (int u = j ? 4 : 0; u < 25; u++) s[u] = u < 20 && at < lanes ? lane[at++] : V{};
      s[TAG] = x + long(tag(slice, LEAF, j, 0)), keccak8_digest(s);
    }
    memcpy(node + 4 * i, s, 256);
  }
  for (int h = 0;; h += arity) {
    int n = part >> h;
    if (all || h == low) {
      if (all) (*all)[h].resize(8 * n);
      Digest *o = all ? (*all)[h].data() : top;
      for (int i = 0; i < 8 * n; i++)
        for (int j = 0; j < 4; j++) o[i][j] = node[4 * (i % n) + j][i / n];
    }
    if (h == low) break;
    for (int i = 0; i < n >> arity; i++) {
      V s[25] = {};
      memcpy(s, node + (4 * i << arity), 256 << arity);
      s[TAG] = index * long(n >> arity) + long(tag(slice, NODE, h + arity, (b << m >> (h + arity)) + i));
      keccak8_digest(s), memcpy(node + 4 * i, s, 256);
    }
  }
}
vector<Digest> Table::path(u32 x) const {
  vector<vector<Digest>> local(low + 1);
  Big<V> buffer((size_t(4 * ((rows + 63) / 64) + 3) << m) + 64);
  block(x >> m, nullptr, &local, buffer.p);
  vector<Digest> o;
  for (int h = 0; h < height; h += arity) {
    u32 first = x >> h >> arity << arity;
    const Digest *p = h < low ? &local[h][first & ((1 << (m - h)) - 1)] : &level[h][first];
    o.insert(o.end(), p, p + (1 << arity));
  }
  return o;
}
} // namespace wrap
