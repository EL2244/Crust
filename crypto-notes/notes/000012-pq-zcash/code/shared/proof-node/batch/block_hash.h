// Columns and trees of the block proof under G, eight at a time (include in commit.c)
#include "oracle.h"
#include "top.h"
void top_test(int, int);
static F row_value(long);
u32 pc_salt_key[8];
void (*pc_watch)(int, const F *, long); // tests
F *pc_weights, (*pc_samples)[40];
static V KL_[KEY_WORDS], KH_[KEY_WORDS], KM_[KEY_WORDS];
static void key_init(void) {
  for (int i = 0; i < KEY_WORDS; i++) KL_[i] = BQ(pc_key[i][0]), KH_[i] = BQ(pc_key[i][1]), KM_[i] = KL_[i] ^ KH_[i];
}
#define LANES _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7)
AI V tag8(u64 tag, V index) { return BQ(tag) | _mm512_slli_epi64(index, 32); }
static void trace8(const V *m) {
  for (int j = 0; j < 8; j++) {
    u64 x[16];
    for (int w = 0; w < 16; w++) x[w] = m[w][j];
    g_trace(x);
  }
}
AI void put_digests(const V *d, u8 *o, long n) {
  V a[8] = {d[0], d[1], d[2], d[3], ZV, ZV, ZV, ZV};
  t8(a);
  for (int j = 0; j < 8 && j < n; j++) _mm256_storeu_si256((void *)(o + 32 * j), _mm512_castsi512_si256(a[j]));
}
// The salts of the 64 columns from x on (a multiple of 64), 80 bytes each: BLAKE3's keyed output stream.
static void salts(long x, u8 *o) {
  V k[8], m[16], r[16];
  for (int i = 0; i < 8; i++) k[i] = _mm512_set1_epi32(pc_salt_key[i]);
  memset(m, 0, sizeof m);
  for (int i = 0; i < 5; i++) {
    b3c16(k, m, IX(x / 4 * 5 + 16 * i), 0, B3S | B3E | B3R | B3K, r, r + 8);
    b3t16((u8 *)r, 64, (V *)o + 16 * i);
  }
}
// c[0..65] += key * salt, for eight columns; lanes 2 j and 2 j + 1 are word j
AI void add_cosets(V *c, const V *s) {
  V m[5];
  UN for (int k = 0; k < 5; k++) m[k] = vx(s[2 * k], s[2 * k + 1]);
  for (int j = 0; j < 33; j++) {
    V y[2];
    UN for (int o = 0; o < 2; o++) {
      V l = ZV, h = ZV, e = ZV;
      UN for (int k = 0; k < 5; k++) {
        l = vx(l, o ? _mm512_clmulepi64_epi128(s[2 * k], KL_[j + k], 1) : _mm512_clmulepi64_epi128(s[2 * k], KL_[j + k], 0));
        h = vx(h, o ? _mm512_clmulepi64_epi128(s[2 * k + 1], KH_[j + k], 1)
                    : _mm512_clmulepi64_epi128(s[2 * k + 1], KH_[j + k], 0));
        e = vx(e, o ? _mm512_clmulepi64_epi128(m[k], KM_[j + k], 1) : _mm512_clmulepi64_epi128(m[k], KM_[j + k], 0));
      }
      e = vx3(e, l, h);
      y[o] = vred(vx(l, _mm512_bslli_epi128(e, 8)), vx(h, _mm512_bsrli_epi128(e, 8)));
    }
    c[2 * j] = vx(c[2 * j], _mm512_unpacklo_epi64(y[0], y[1]));
    c[2 * j + 1] = vx(c[2 * j + 1], _mm512_unpackhi_epi64(y[0], y[1]));
  }
}
AI void chain(int tree, V index, const V *c, int lanes, V *d) {
  V m[16];
  int last = (lanes - 1) / 11;
  UN for (int k = 0; k < 4; k++) m[1 + k] = BQ(((u64 *)g_sid)[k]);
  for (int b = 0; b <= last; b++) {
    m[0] = tag8(g_tag(G_COLUMN, tree, last - b, !b, 0, 0), index);
    UN for (int k = 0; k < 11; k++) m[5 + k] = c[11 * b + k];
    if (g_trace) trace8(m);
    g_wide(m, b < last ? m + 1 : d);
  }
}
AI void nodes8(int tree, int height, V index, const V *children, V *d) {
  V m[16] = {tag8(g_tag(G_NODE, tree, height, 0, 0, 0), index)};
  UN for (int k = 0; k < 8; k++) m[5 + k] = children[k];
  if (g_trace) trace8(m);
  g_wide_node(m, d);
}
// The 64 columns 8 (R + j) + sl and the three levels above them. e = slab 0 of these rows; cv takes 14 digests a row.
static void hash_rows(const V *e, long slab, u32 R, V *cv) {
  static __thread V salt[81];
  F p[64] __attribute__((aligned(64)));
  V c[77], o[4], row = LANES + BQ(R), at = _mm512_mullo_epi64(LANES, BQ(640));
  IF_MASK(salts(8L * R, (u8 *)salt);)
  IF_MASK(for (int i = 0; i < 64; i++) p[i % 8 * 8 + i / 8] = row_value(8L * R + i);)
  for (int sl = 0; sl < 8; sl++) {
    for (int s = 0; s < 8; s++) UN for (int v = 0; v < 8; v++) c[8 * s + v] = e[s * slab + 8 * sl + v];
    NOT_MASK(c[64] = c[65] = ZV; chain(0, _mm512_slli_epi64(row, 3) + BQ(sl), c, 64, cv + 4 * sl); continue;)
    V a = VL(p + 8 * sl), b = VL(p + 8 * sl + 4);
    c[64] = _mm512_permutex2var_epi64(a, _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), b);
    c[65] = _mm512_permutex2var_epi64(a, _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15), b);
    UN for (int k = 0; k < 10; k++) c[66 + k] = _mm512_i64gather_epi64(at, (u8 *)salt + 80 * sl + 8 * k, 1);
    c[76] = ZV;
    add_cosets(c, c + 66);
    chain(0, _mm512_slli_epi64(row, 3) + BQ(sl), c, 76, cv + 4 * sl);
  }
  for (int j = 0; j < 6; j++) nodes8(0, 1 + j / 4, _mm512_slli_epi64(row, 2 - j / 4) + BQ(j & 3), cv + 8 * j, cv + 32 + 4 * j);
  nodes8(0, 3, row, cv + 48, o);
  put_digests(o, NH[0] + 32L * R, 8);
}
// an opened column: its 32 words are in place; adds the value of P, the coset shift and the salt
static void seal_column(F *c, long x) {
  V s[81];
  if (pc_watch) pc_watch(2, c, 32);
  salts(x & -64, (u8 *)s);
  c[32] = row_value(x);
  memcpy(c + 33, (u8 *)s + 80 * (x & 63), 80);
  for (int j = 0; j < 33; j++)
    for (int k = 0; k < 5; k++) c[j] ^= fm(pc_key[j + k], c[33 + k]);
}
static void hash_upper(int l, int wv, const V *e, long i, long n) {
  V c[8 * 8 + 11], o[4];
  memset(c + 8 * wv, 0, 11 * 64);
  for (; i < n; i += 8) {
    for (int j = 0; j < wv; j++) {
      UN for (int k = 0; k < 8; k++) c[8 * j + k] = e[wv * (i + k) + j];
      t8(c + 8 * j);
    }
    chain(l, LANES + BQ(i), c, 8 * wv, o);
    put_digests(o, NH[l] + 32 * i, n - i);
  }
}
static void up(u8 *nh, long n, int lev, int lv) {
  int ht = lv ? 0 : 3;
  for (; lev > 0; lev--, nh += 32 * n, n /= 2) {
    u8 *d = nh + 32 * n;
    ht++;
    if (n < 16) {
      g_nodes(G_NODE, lv, ht, n / 2, 0, nh, d);
      continue;
    }
    _Pragma("omp parallel for if(n>4096)")
    for (long i = 0; i < n / 2; i += 8) {
      V w[8], o[4];
      UN for (int k = 0; k < 8; k++) w[k] = VL(nh + 64 * (i + k));
      t8(w);
      nodes8(lv, ht, LANES + BQ(i), w, o);
      put_digests(o, d + 32 * i, 8);
    }
  }
}
