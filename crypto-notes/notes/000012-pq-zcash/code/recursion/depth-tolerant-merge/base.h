// Parameters, oracles and digits shared by leaves and nodes.
#pragma once
#ifndef FAST
#define FAST
#endif
#include "../module-sis-forgetting-merge/arith.h"
#undef LO
#undef HI
#undef AD
#undef SB
#undef KH
#undef PD
#undef DP
#include "blake3.h"
#include <array>
#include <map>
#include <memory>
#include <string>
using std::array;
using std::vector;
typedef uint32_t u32;
typedef vector<i16> Col;  // a column: M rows of D cells

const int N = M * D;          // cells in a column
const int P = 28, NTAB = 28;  // columns and tables of a node
const int DG = 21, TG = 14;   // bytes in a digest and in a tag
const i64 S0 = 65000000, S1 = 60LL * N;
const u64 q2 = (1ULL << 32) - 99;             // the modulus q' of B_2 and B_3
const K TT[3] = {K(1), K(0, 1), K(0, 0, 1)};  // 1, t, t^2
const K MINUS1(q - 1);

static double now_ms() {
  using namespace std::chrono;
  return duration<double>(steady_clock::now().time_since_epoch()).count() * 1e3;
}
static u64 inv_small(int n) {  // 1 / n for n <= M, from a table
  static const FV table = [] {
    FV t(M + 1);
    for (int i = 1; i <= M; i++) t[i] = inv(i);
    return t;
  }();
  return table[n];
}
static K neg(const K& x) { return K() - x; }
#include "vector_k.h"
// sum_l p[l] * w[l] for small cells w
static K dot_small(const K* p, const i16* w, int n) {
  i64 s[3] = {0, 0, 0};  // n <= 128 and cells of size at most 128
  for (int l = 0; l < n; l++)
    for (int c = 0; c < 3; c++) s[c] += (i64)p[l].a[c] * w[l];
  return K(fq(s[0]), fq(s[1]), fq(s[2]));
}
// sum_l p[l] * x[l * stride] for field values x
static K dot_field(const K* p, const u64* x, int n, int stride = 1) {
  U s[3] = {0, 0, 0};
  for (int l = 0; l < n; l++)
    for (int c = 0; c < 3; c++) s[c] += (U)p[l].a[c] * x[(size_t)l * stride];
  return K(red(s[0]), red(s[1]), red(s[2]));
}

// ---- Oracles: keyed BLAKE3 with long output and a domain byte first. The keyed mode's flag
// separates them from h, which is the plain mode.
const u8 ORACLE_KEY[33] = "depth-tolerant merge: oracle key";
enum Domain {
  D_SETUP,
  D_LEAF1,
  D_LEAF2,
  D_LEAF_LINK,
  D_NODE1,
  D_NODE2,
  D_NODE3,
  D_NODE_LINK,
  D_PSI,
  D_X,
  D_C_LEAF,
  D_C_NODE,
  D_PRF_KEY,
  D_PRF,
  D_SEAL,
  D_TREE_LEAF,
  D_TREE_NODE,
  D_TEST
};
struct Oracle {
  blake3_hasher h;
  u8 buf[1024];
  size_t pos = 0, have = 0;
  u64 seek = 0;
  explicit Oracle(int domain) {
    blake3_hasher_init_keyed(&h, ORACLE_KEY);
    u8 d = domain;
    add(&d, 1);
  }
  Oracle& add(const void* p, size_t n) {
    blake3_hasher_update(&h, p, n);
    return *this;
  }
  Oracle& add(const K& x) {  // 18 bytes
    for (int c = 0; c < 3; c++) add(&x.a[c], 6);
    return *this;
  }
  void get(void* out, size_t n) {
    u8* o = (u8*)out;
    while (n) {
      if (pos == have) {
        if (n >= sizeof buf) {
          size_t big = n / 64 * 64;
          blake3_hasher_finalize_seek(&h, seek, o, big);
          seek += big, o += big, n -= big;
          continue;
        }
        have = seek ? sizeof buf : 192;
        blake3_hasher_finalize_seek(&h, seek, buf, have);
        seek += have, pos = 0;
      }
      size_t t = std::min(n, have - pos);
      memcpy(o, buf + pos, t);
      o += t, n -= t, pos += t;
    }
  }
  u8 byte() {
    if (pos < have) return buf[pos++];
    u8 b;
    get(&b, 1);
    return b;
  }
  u64 below(u64 bound, int bytes) {  // uniform in [0, bound), by rejection
    u64 lim = (bytes == 8 ? ~0ULL : (1ULL << 8 * bytes) - 1);
    u64 top = lim - (lim % bound + 1) % bound;
    for (;;) {
      u64 v = 0;
      get(&v, bytes);
      if (v <= top) return v % bound;
    }
  }
  u64 field() { return below(q, 6); }
  K ext() {
    u64 a = field(), b = field(), c = field();
    return K(a, b, c);
  }
};
static void hash_h(const u32* e, u8* d) {  // h: unkeyed BLAKE3 on 128 bytes, cut to 21
  blake3_hasher h;
  blake3_hasher_init(&h);
  blake3_hasher_update(&h, e, 128);
  blake3_hasher_finalize(&h, d, DG);
}

// ---- Digits: eight base-64 digits in [-32, 31] for every field value.
const u64 DIGIT_OFFSET = 32 * (((1ULL << 48) - 1) / 63);
static inline void put_digits(u64 x, i16* o) {
  u64 y = x + DIGIT_OFFSET;
  if (y >> 48) y -= q;
  for (int k = 0; k < 8; k++) o[k] = (int)(y >> 6 * k & 63) - 32;
}
// vals[i * 16 + a] -> column
static void digits16(const u64* vals, i16* w) {
  const __m512i off = _mm512_set1_epi64(DIGIT_OFFSET), vq = _mm512_set1_epi64(q);
  const __m512i sh = _mm512_set1_epi64(0x2A241E18120C0600LL);
  for (int i = 0; i < 2 * M; i++) {
    __m512i y = _mm512_add_epi64(_mm512_loadu_si512(vals + 8 * i), off);
    __mmask8 big = _mm512_test_epi64_mask(y, _mm512_set1_epi64(~0ULL << 48));
    y = _mm512_mask_sub_epi64(y, big, y, vq);
    y = _mm512_and_si512(_mm512_multishift_epi64_epi8(sh, y), _mm512_set1_epi8(63));
    y = _mm512_sub_epi8(y, _mm512_set1_epi8(32));
    _mm512_storeu_si512(w + 64 * i, _mm512_cvtepi8_epi16(_mm512_castsi512_si256(y)));
    _mm512_storeu_si512(w + 64 * i + 32, _mm512_cvtepi8_epi16(_mm512_extracti64x4_epi64(y, 1)));
  }
}
static inline u64 field_lane(const i16* w, int row, int lane) {
  i64 v = 0;
  for (int k = 7; k >= 0; k--) v = v * 64 + w[row * D + 8 * lane + k];
  return fq(v);
}
// coefficients cf[k * 16 + a] -> values on H of F_a = sum_k cf_k Y^{k+1} (Lemma 4(a) of the forgetting merge)
static void coefs_to_values(const u64* cf, u64* vals) {
  memcpy(vals + 16, cf, 8 * 16 * (M - 1));
  memcpy(vals, cf + 16 * (M - 1), 8 * 16);
  ntt(vals, M, 16, 1);
}
static i64 norm2(const i16* w, size_t n = N) {
  i64 s = 0;
  for (size_t i = 0; i < n; i++) s += w[i] * w[i];
  return s;
}
// np bit planes of v[l] + offset into rows r0.. of a bit column; false if out of range
static bool put_planes(i16* col, int r0, int np, const i64* v, i64 offset, int l0 = 0, int nl = D) {
  bool ok = true;
  for (int l = 0; l < nl; l++) {
    i64 x = v[l] + offset;
    if (x < 0 || x >> np) ok = false;
    for (int b = 0; b < np; b++) col[(r0 + b) * D + l0 + l] = x >> b & 1;
  }
  return ok;
}

#include "transforms.h"
