// code.h: the Reed-Solomon encoder of a level and its Merkle tree.
// A column of up to 16 words is four planes of 64 bytes. On the basis tf, F is GF(2^32)^4 and GF(2^32) is a tower over GF(256),
// so a product with a point is a few byte-wise linear maps (GFNI) of the planes.
#pragma once
#include <sys/mman.h>
#include <memory>
#include "levels_verify.h"
namespace seal {
using V = __m512i;
inline V xor2(V a, V b) { return _mm512_xor_si512(a, b); }
inline V xor3(V a, V b, V c) { return _mm512_ternarylogic_epi64(a, b, c, 0x96); }
inline V affine(V x, V m) { return _mm512_gf2p8affine_epi64_epi8(x, m, 0); }
inline V affine(V x, u64 m) { return affine(x, _mm512_set1_epi64(m)); }
/// The matrix of the map on bytes that sends bit k to c[k].
inline u64 byteMatrix(const u8* c) { u64 m = 0; for (int i = 0; i < 8; i++) for (int k = 0; k < 8; k++) m |= u64(c[k] >> i & 1) << (8 * (7 - i) + k); return m; }
/// An array of zeros.
template <class T> struct Big {
  static constexpr size_t SMALL = 1 << 17;
  T* p = nullptr; size_t n = 0, bytes = 0;
  explicit Big(size_t n) : n(n), bytes((n * sizeof(T) + 63) & ~size_t(63)) {
    if (!n) return;
    if (bytes < SMALL) { p = (T*)memset(aligned_alloc(64, bytes), 0, bytes); return; }
    p = (T*)mmap(0, bytes, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) throw std::bad_alloc();
    if (bytes >= 4 << 20) madvise(p, bytes, MADV_HUGEPAGE);
  }
  Big(Big&& o) : p(o.p), n(o.n), bytes(o.bytes) { o.p = nullptr; }
  Big& operator=(Big&& o) { std::swap(p, o.p); std::swap(n, o.n); std::swap(bytes, o.bytes); return *this; }
  ~Big() { if (p && bytes < SMALL) free(p); else if (p) munmap(p, bytes); }
  T& operator[](size_t i) const { return p[i]; }
  T* data() const { return p; }
  size_t size() const { return n; }
};
inline void transpose8(V* a) {
  V b[8];
  for (int i = 0; i < 4; i++) b[2 * i] = _mm512_unpacklo_epi64(a[2 * i], a[2 * i + 1]), b[2 * i + 1] = _mm512_unpackhi_epi64(a[2 * i], a[2 * i + 1]);
  for (int j = 0; j < 2; j++) {
    V p = _mm512_shuffle_i64x2(b[j], b[2 + j], 0x88), q = _mm512_shuffle_i64x2(b[j], b[2 + j], 0xdd);
    V r = _mm512_shuffle_i64x2(b[4 + j], b[6 + j], 0x88), s = _mm512_shuffle_i64x2(b[4 + j], b[6 + j], 0xdd);
    a[j] = _mm512_shuffle_i64x2(p, r, 0x88); a[2 + j] = _mm512_shuffle_i64x2(q, s, 0x88);
    a[4 + j] = _mm512_shuffle_i64x2(p, r, 0xdd); a[6 + j] = _mm512_shuffle_i64x2(q, s, 0xdd);
  }
}

struct alignas(64) Planes { V p[4]; };
/// A linear map on bytes is a matrix for GFNI, on 64 bytes at once, or without it two tables on half bytes, on 32 bytes at once.
#define SEAL_INLINE inline __attribute__((always_inline))
#ifdef __AVX512VBMI2__
using Unit = V; using ByteMap = u64;
inline ByteMap byteMap(const u8* c) { return byteMatrix(c); }
SEAL_INLINE Unit times(Unit x, const ByteMap& m) { return affine(x, m); }
SEAL_INLINE void streamTo(Unit* p, Unit x) { _mm512_stream_si512(p, x); }
#else
using Unit = __m256i; typedef long long ByteMap __attribute__((vector_size(32), may_alias));
inline ByteMap byteMap(const u8* c) { ByteMap m{}; for (int i = 0; i < 32; i++) for (int k = 0; k < 4; k++) if (i >> k & 1) ((u8*)&m)[i] ^= c[k + i / 16 * 4]; return m; }
SEAL_INLINE Unit times(Unit x, const ByteMap& m) {
  Unit f = _mm256_set1_epi8(15); const __m128i* t = (const __m128i*)&m;
  return _mm256_shuffle_epi8(_mm256_broadcastsi128_si256(t[0]), x & f) ^ _mm256_shuffle_epi8(_mm256_broadcastsi128_si256(t[1]), _mm256_srli_epi16(x, 4) & f);
}
SEAL_INLINE Unit xor2(Unit a, Unit b) { return a ^ b; }
SEAL_INLINE Unit xor3(Unit a, Unit b, Unit c) { return a ^ b ^ c; }
SEAL_INLINE void streamTo(Unit* p, Unit x) { *p = x; }
#endif
constexpr int UNITS = sizeof(V) / sizeof(Unit);
SEAL_INLINE Unit& unit(const Planes& c, int plane, int u) { return ((Unit*)&c)[UNITS * plane + u]; }
/// The nine maps of a product with om(q), by Karatsuba's method on two floors: for t = t0 + t1 Z with Z^2 = Z + c, those of t0, t1 c and t0 + t1.
struct alignas(64) Twiddle { ByteMap m[10]; };
struct TwiddleTables {
  Twiddle t[4][256];
  TwiddleTables() {
    auto mul = [](u32 a, u32 b) { return u32(tfInv(tf(F(u64(a))) * tf(F(u64(b)))).lo()); };
    ByteMap byByte[256];
    for (u32 a = 0; a < 256; a++) { u8 c[8]; for (int k = 0; k < 8; k++) c[k] = mul(a, 1 << k); byByte[a] = byteMap(c); }
    u32 cy = mul(256, 256) ^ 256, cz = mul(65536, 65536) ^ 65536;
    for (int b = 0; b < 4; b++) for (u32 i = 0; i < 256; i++) {
      u32 x = tfInv(om(i << 8 * b)).lo(), s[3] = {x & 65535, mul(x >> 16, cz), (x ^ x >> 16) & 65535};
      for (int j = 0; j < 3; j++) t[b][i].m[3 * j] = byByte[s[j] & 255], t[b][i].m[3 * j + 1] = byByte[mul(s[j] >> 8, cy)], t[b][i].m[3 * j + 2] = byByte[(s[j] ^ s[j] >> 8) & 255];
    }
  }
  SEAL_INLINE void at(u32 q, Twiddle& o) const {
    const Twiddle &a = t[0][q & 255], &b = t[1][q >> 8 & 255], &c = t[2][q >> 16 & 255], &d = t[3][q >> 24];
    if (UNITS == 1) *(Unit*)o.m = xor2(xor3(*(const Unit*)a.m, *(const Unit*)b.m, *(const Unit*)c.m), *(const Unit*)d.m);
    for (int i = UNITS == 1 ? 8 : 0; i < 9; i++) o.m[i] = a.m[i] ^ b.m[i] ^ c.m[i] ^ d.m[i];
  }
};
inline const TwiddleTables& twiddles() { static const auto t = std::make_unique<TwiddleTables>(); return *t; }
/// a += t b, for t in GF(2^bits), and then b += a
template <int bits> SEAL_INLINE void butterfly(Unit* a, Unit* b, const ByteMap* m) {
  if (bits == 8) for (int i = 0; i < 4; i++) a[i] = xor2(a[i], times(b[i], m[0]));
  if (bits == 16) for (int i = 0; i < 4; i += 2) { Unit u = times(b[i], m[0]); a[i] = xor3(a[i], u, times(b[i + 1], m[1])); a[i + 1] = xor3(a[i + 1], u, times(xor2(b[i], b[i + 1]), m[2])); }
  if (bits == 32) {
    Unit u = times(b[0], m[0]), f = times(b[1], m[1]), g = times(xor2(b[0], b[1]), m[2]);
    Unit a0 = xor3(a[0], u, f), a1 = xor3(a[1], u, g), a2 = xor3(a[2], u, f), a3 = xor3(a[3], u, g), v = times(b[2], m[3]);
    a[0] = xor3(a0, v, times(b[3], m[4])); a[1] = xor3(a1, v, times(xor2(b[2], b[3]), m[5]));
    Unit s0 = xor2(b[0], b[2]), s1 = xor2(b[1], b[3]), w = times(s0, m[6]);
    a[2] = xor3(a2, w, times(s1, m[7])); a[3] = xor3(a3, w, times(xor2(s0, s1), m[8]));
  }
  for (int j = 0; j < 4; j++) b[j] = xor2(a[j], b[j]);
}
inline int width(u32 q) { return q < 256 ? 0 : q < 65536 ? 1 : 2; }
/// lo_i = a_i + om(q) b_i for i < n, and if hi is given hi_i = lo_i + b_i
template <int bits> void pairs(Planes* lo, Planes* hi, const Planes* a, const Planes* b, size_t n, const Twiddle& t) {
  for (size_t i = 0; i < n; i++) for (int u = 0; u < UNITS; u++) {
    Unit x[4], y[4]; for (int j = 0; j < 4; j++) x[j] = unit(a[i], j, u), y[j] = unit(b[i], j, u);
    butterfly<bits>(x, y, t.m);
    for (int j = 0; j < 4; j++) unit(lo[i], j, u) = x[j];
    if (hi) for (int j = 0; j < 4; j++) unit(hi[i], j, u) = y[j];
  }
}
inline void pairs(Planes* lo, Planes* hi, const Planes* a, const Planes* b, size_t n, u32 q) {
  Twiddle t; twiddles().at(q, t);
  (q < 256 ? pairs<8> : q < 65536 ? pairs<16> : pairs<32>)(lo, hi, a, b, n, t);
}
/// Two layers on the quarters a, a + s, a + 2s, a + 3s of block c, written to o, o + r, ..; n columns of each
template <int up, int down, bool stream> SEAL_INLINE void quadsAt(Planes* o, size_t r, const Planes* a, size_t s, size_t n, const Twiddle* t) {
  for (size_t i = 0; i < n; i++) for (int u = 0; u < UNITS; u++) {
    Unit x[4][4]; for (int k = 0; k < 4; k++) for (int j = 0; j < 4; j++) x[k][j] = unit(a[k * s + i], j, u);
    butterfly<up>(x[0], x[2], t[0].m); butterfly<up>(x[1], x[3], t[0].m); butterfly<down>(x[0], x[1], t[1].m); butterfly<down>(x[2], x[3], t[2].m);
    for (int k = 0; k < 4; k++) for (int j = 0; j < 4; j++) if (stream) streamTo(&unit(o[k * r + i], j, u), x[k][j]); else unit(o[k * r + i], j, u) = x[k][j];
  }
}
/// The same for the blocks c .. c + count - 1, which lie step apart (with rise = 0, for count pieces of block c)
template <int up, int down, bool stream> void quads(Planes* o, size_t r, size_t ostep, const Planes* a, size_t s, size_t step, size_t n, u32 c, u32 count, u32 rise = 1) {
  const TwiddleTables& T = twiddles(); Twiddle t[2][3];
  auto get = [&](u32 c, Twiddle* t) { T.at(2 * c, t[0]); T.at(4 * c, t[1]); T.at(4 * c + 2, t[2]); };
  get(c, t[0]);
  for (u32 b = 0; b < count; b++) { get(c + (b + 1) * rise, t[~b & 1]); quadsAt<up, down, stream>(o + b * ostep, r, a + b * step, s, n, t[b & 1]); }
}
template <bool stream> void quads(Planes* o, size_t r, size_t ostep, const Planes* a, size_t s, size_t step, size_t n, u32 c, u32 count, u32 rise = 1) {
  u32 last = c + (count - 1) * rise;
  switch (width(2 * last) + width(4 * last + 2)) {
    case 0: return quads<8, 8, stream>(o, r, ostep, a, s, step, n, c, count, rise);
    case 1: return quads<8, 16, stream>(o, r, ostep, a, s, step, n, c, count, rise);
    case 2: return quads<16, 16, stream>(o, r, ostep, a, s, step, n, c, count, rise);
    case 3: return quads<16, 32, stream>(o, r, ostep, a, s, step, n, c, count, rise);
    default: return quads<32, 32, stream>(o, r, ostep, a, s, step, n, c, count, rise);
  }
}
/// 2^n coefficients at a, each of s planes, to the values at om(2^n c + i), at o (which may be a).
inline void fft(Planes* o, const Planes* a, int n, u32 c, size_t s) {
  if (!n) { if (o != a) std::copy(a, a + s, o); return; }
  if (n % 2 && ((s << n) <= 128 || n == 1)) { size_t h = s << (n - 1); pairs(o, o + h, a, a + h, h, 2 * c); fft(o, o, n - 1, 2 * c, s); fft(o + h, o + h, n - 1, 2 * c + 1, s); return; }
  if (n % 2 == 0 && (s << n) <= 128) { for (u32 count = 1; n; n -= 2, count *= 4, c *= 4, a = o) { size_t h = s << (n - 2); quads<false>(o, h, 4 * h, a, h, 4 * h, h, c, count); } return; }
  size_t h = s << (n - 2); quads<false>(o, h, 0, a, h, 0, h, c, 1);
  for (int k = 0; k < 4; k++) fft(o + k * h, o + k * h, n - 2, 4 * c + k, s);
}

/// One copy of the code serves columns and nodes, so that it stays decoded. A test may log the calls.
inline void (*logCalls)(const Lanes* w, const Lanes* h);
__attribute__((noinline)) inline void digests(const Lanes* w, Lanes* h) {
  if (!logCalls) return blake2b<Lanes, 4>(w, h);
  Lanes m[16]; std::copy(w, w + 16, m); blake2b<Lanes, 4, 16>(m, h); logCalls(m, h);
}

class Code {
  const Level L; const Chain& chain; const int level, m, keep; const u32 nb;
  std::vector<Big<Digest>> tree;   // heights keep, keep + 1, ..
  void pack(const Planes* c, u8* o) const {
    for (u32 b = 0; b < nb; b++) {
      u32 n = std::min(16u, L.w - 16 * b), e = n / 2 * 2;
      for (int p = 0; p < 4; p++) {
        _mm512_storeu_si512(o + 256 * b + 4 * e * p, c[b].p[p]);   // what lies past 4 e bytes is written over
      }
      if (n > e) for (int p = 0; p < 4; p++) memcpy(o + 256 * b + 16 * e + 4 * p, (const u8*)&c[b].p[p] + 4 * e, 4);
    }
  }
  /// Digests of eight columns from q on, and of eight nodes from x on, as four words side by side.
  template <class Fn = void (*)(u32)> void leaves(const Planes* c, u32 q, Lanes* h, Fn ahead = [](u32) {}) const {
    V E[125], *D = E + 5; u32 words = 2 * L.w, calls = (words + 10) / 11;
    if (L.w % 16 == 0) for (u32 g = 0; g < 4 * nb; g++) for (int u = 0; u < 8; u++) D[8 * g + u] = c[u * nb + g / 4].p[g % 4];
    else {
      alignas(64) u8 s[8][1024];
      for (int u = 0; u < 8; u++) pack(c + u * nb, s[u]);
      for (u32 g = 0; 8 * g < words; g++) for (int u = 0; u < 8; u++) D[8 * g + u] = _mm512_load_si512(s[u] + 64 * g);
    }
    for (u32 g = 0; 8 * g < words; g++) transpose8(D + 8 * g);
    for (u32 i = words; i < 11 * calls; i++) D[i] = _mm512_setzero_si512();
    for (int i = 0; i < 4; i++) E[1 + i] = _mm512_set1_epi64(((const u64*)chain.sid.data())[i]);
    for (u32 k = 0; k < calls; k++) {   // the tag and the link of call k overwrite words that are done with
      Lanes* w = (Lanes*)E + 11 * k;
      w[0] = (Lanes{0, 1, 2, 3, 4, 5, 6, 7} + q) << 8 | tagWord(4 + 16 * level, calls - 1 - k, k == 0, 0, 0);
      ahead(k); digests(w, k + 1 < calls ? w + 12 : h);
    }
  }
  void nodes(const Digest* a, int height, u32 x, Lanes* h) const {
    V D[8]; Lanes w[16] = {};
    for (int u = 0; u < 8; u++) D[u] = _mm512_loadu_si512(a + 2 * u);
    transpose8(D);
    w[0] = (Lanes{0, 1, 2, 3, 4, 5, 6, 7} + x) << 8 | tagWord(5 + 16 * level, height, 0, 0, 0);
    for (int i = 0; i < 4; i++) w[1 + i] = Lanes{} + ((const u64*)chain.sid.data())[i];
    for (int i = 0; i < 8; i++) w[5 + i] = (Lanes)D[i];
    digests(w, h);
  }
  static void put(const Lanes* h, Digest* o) {
    V D[8] = {(V)h[0], (V)h[1], (V)h[2], (V)h[3]}; transpose8(D);
    for (int u = 0; u < 8; u++) _mm256_storeu_si256((__m256i*)(o + u), _mm512_castsi512_si256(D[u]));
  }
  /// n digests at this height, numbered from x on, give those above; a has room for 16 more.
  void up(Digest* a, size_t n, int height, u32 x, Digest* o) const {
    Lanes h[4]; size_t i = 0;
    for (; 2 * i + 16 <= n; i += 8) nodes(a + 2 * i, height + 1, x / 2 + i, h), put(h, o + i);
    if (2 * i < n) { Digest s[16] = {}, t[8]; std::copy(a + 2 * i, a + n, s); nodes(s, height + 1, x / 2 + i, h); put(h, t); std::copy(t, t + ((n + 1) / 2 - i), o + i); }
  }
  /// Hashes n columns from q on, up to the first height kept. Digests stay side by side: sixteen give the words of eight nodes.
  template <class Fn> void hash(const Planes* c, size_t n, u32 q, Fn ahead) {
    Lanes h[16][4], w[16] = {};
    for (int i = 0; i < 4; i++) w[1 + i] = Lanes{} + ((const u64*)chain.sid.data())[i];
    for (size_t o = 0; o < n; o += 128) {
      for (int i = 0; i < 16; i++) leaves(c + (o + 8 * i) * nb, q + o + 8 * i, h[i], [&](u32 k) { ahead(o + 8 * i, k); });
      for (int t = 1; t <= keep; t++) for (int i = 0; i < 16 >> t; i++) {
        w[0] = (Lanes{0, 1, 2, 3, 4, 5, 6, 7} + (((q + o) >> t) + 8 * i)) << 8 | tagWord(5 + 16 * level, t, 0, 0, 0);
        for (int j = 0; j < 4; j++) w[5 + j] = __builtin_shufflevector(h[2 * i][j], h[2 * i + 1][j], 0, 2, 4, 6, 8, 10, 12, 14),
          w[9 + j] = __builtin_shufflevector(h[2 * i][j], h[2 * i + 1][j], 1, 3, 5, 7, 9, 11, 13, 15);
        digests(w, h[i]);
      }
      put(h[0], &tree[0][(q + o) >> keep]);
    }
  }
  /// Folds 2^n columns to the 2^keep coefficients for the run of points around q; the column numbers count from bit low on.
  void foldTo(Planes* o, const Planes* a, int n, int stop, int low, u32 q) const {
    for (const Planes* s = a; n > stop; n--, s = o) { size_t h = size_t(nb) << (n - 1); pairs(o, nullptr, s, s + h, h, q >> (n - 1 + low)); }
  }
 public:
  Big<Planes> coef;   // coefficient I of the rows 16 b .. at nb I + b, zero filled to 2^m
  Code(const Level& L, const Chain& chain, int level) : L(L), chain(chain), level(level), m(lg(L.k())), keep(4), nb((L.w + 15) / 16), coef(size_t(nb) << m) {}
  u32 blocks() const { return nb; }
  /// Takes the rows from words of F: word I of row r at B I + r.
  void fill(const F* T, u32 B) {
    parallel((L.k() + 255) / 256, [&](size_t j) {
      for (u32 I = 256 * j; I < std::min<u32>(L.k(), 256 * j + 256); I++) for (u32 r = 0; r < L.w; r++) {
        u8 s[16]; tfInv(T[size_t(B) * I + r]).store(s); u8* o = (u8*)&coef[nb * I + r / 16];
        for (int t = 0; t < 16; t++) o[64 * (t % 4) + 4 * (r % 16) + t / 4] = s[t];
      }
    });
  }
  Digest commit() {
    u32 N = L.N(); int small = m <= 12 ? m : 12 - m % 2, top = m - small;   // top is even
    for (u64 n = N >> keep;; n = (n + 1) / 2) { tree.emplace_back(n); if (n == 1) break; }
    size_t run = size_t(1) << small, runs = (N + run - 1) >> small;
    if (!top) {
      size_t per = std::max<size_t>(1, 4096 >> small);
      parallel((runs + per - 1) / per, [&](size_t j) {
        std::vector<Planes> a(nb << small);
        for (size_t c = j * per; c < std::min(runs, j * per + per); c++) { fft(a.data(), coef.p, m, c, nb); hash(a.data(), std::min<size_t>(run, N - c * run), c * run, [](size_t, u32) {}); }
      });
    } else {
      // The top layers of a coset run on strips of columns, and the others run by run. A run is hashed while memory brings the next run, and the
      // share of the strips of the next coset that follows it.
      if (nb > 1) throw std::logic_error("long rows come sixteen at most");
      // Threads take whole cosets if these are small, and share each coset otherwise.
      long cosets = long((N - 1) >> m) + 1, parts = m <= 18 ? std::min<long>(threads, cosets) : 1;
      size_t far = run * nb, share = far >> top, wide = std::min<size_t>(4 * nb, share), per = std::max<size_t>(1, (size_t(1) << top) / (parts > 1 ? 1 : 4 * threads));
      auto strips = [&](u32 c, size_t x, Planes* to, Planes* s) {
        for (size_t i = x * share, h = size_t(1) << (top - 2); i < x * share + share; i += wide) {
          if (top == 2) { quads<true>(to + i, far, 0, &coef[i], far, 0, wide, c, 1); continue; }
          quads<false>(s, h * wide, wide, &coef[i], h * far, far, wide, c, h, 0);
          for (int n = top - 2; n > 2; n -= 2) { size_t q = wide << (n - 2); quads<false>(s, q, 4 * q, s, q, 4 * q, q, c << (top - n), 1 << (top - n)); }
          quads<true>(to + i, far, 4 * far, s, wide, 4 * wide, wide, c << (top - 2), h);
        }
        _mm_sfence();
      };
      parallel(parts, [&](long part) {
       Big<Planes> a(size_t(nb) << m), b(size_t(nb) << m); long from = cosets * part / parts, to = cosets * (part + 1) / parts;
       for (long c = from - 1; c < to; c++, std::swap(a, b)) {
        size_t first = size_t(c) << top, count = c < from ? size_t(1) << top : std::min(runs - first, size_t(1) << top); bool more = c + 1 < to;
        parallel((count + per - 1) / per, [&](size_t j) {
          static thread_local std::vector<Planes> s; s.resize(wide << top);
          for (size_t x = j * per; x < std::min(count, j * per + per); x++) {
            if (c >= from) {
              Planes* r = &a[x * far]; fft(r, r, small, first + x, nb);
              hash(r, std::min<size_t>(run, N - (first + x) * run), (first + x) * run, [&](size_t i, u32 k) {
                for (size_t y = i + 3 * k; y < i + std::min(8u, 3 * k + 3); y++) for (int p = 0; p < 4; p++) {
                  _mm_prefetch(r[far + y].p + p, _MM_HINT_T1);
                  if (more) _mm_prefetch(coef[((y >> (small - top)) << small) + x * share + (y & (share - 1))].p + p, _MM_HINT_T1);
                } });
            }
            if (more) strips(c + 1, x, b.p, s.data());
          }
        });
       }
      });
    }
    for (size_t t = 0; t + 1 < tree.size(); t++) {
      size_t n = tree[t].n;
      parallel((n + 4095) / 4096, [&](size_t j) { up(&tree[t][4096 * j], std::min<size_t>(4096, n - 4096 * j), keep + t, 4096 * j, &tree[t + 1][2048 * j]); });
    }
    return tree.back()[0];
  }
  /// Writes the columns x and their siblings.
  void open(Writer& w, std::vector<u32> x) const {
    std::sort(x.begin(), x.end()); x.erase(std::unique(x.begin(), x.end()), x.end());
    int c = std::min(m, 10), rest = m - c; size_t n = x.size(), run = size_t(nb) << keep, chunks = (L.k() + (1u << c) - 1) >> c;
    Big<Planes> part((n * run) << rest);   // for each point, the chunks folded
    parallel(chunks, [&](size_t j) {
      std::vector<Planes> s(size_t(nb) << c);
      for (size_t i = 0; i < n; i++) { foldTo(s.data(), &coef[(j * nb) << c], c, keep, 0, x[i]); std::copy(s.data(), s.data() + run, &part[((i << rest) + j) * run]); }
    });
    std::vector<std::array<Digest, 32>> low(n); std::vector<Bytes> cols(n);
    parallel(n, [&](size_t i) {
      Planes* a = &part[(i * run) << rest]; foldTo(a, a, rest + keep, keep, c - keep, x[i]);
      u32 q = x[i] >> keep << keep; fft(a, a, keep, q >> keep, nb);
      cols[i].resize(16 * L.w + 64); pack(a + (x[i] - q) * nb, cols[i].data());
      Lanes h[4]; Digest* d = low[i].data();
      for (int u = 0; u < 16; u += 8) leaves(a + u * nb, q + u, h), put(h, d + u);
      for (int t = 0, o = 0; t + 1 < keep; o += 16 >> t, t++) up(d + o, 16 >> t, t, q >> t, d + o + (16 >> t));
    });
    for (auto& s : cols) w.raw(s.data(), 16 * L.w);
    std::vector<size_t> from(n); for (size_t i = 0; i < n; i++) from[i] = i;
    u64 width = L.N();
    for (int t = 0; width > 1; t++, width = (width + 1) / 2) {
      size_t k = 0;
      for (size_t i = 0; i < x.size(); i++, k++) {
        u32 p = x[i]; size_t f = from[i];
        if (p % 2 == 0 && i + 1 < x.size() && x[i + 1] == p + 1) i++;
        else if ((p ^ 1) < width) w.raw(t < keep ? &low[f][32 - (32 >> t) + ((p ^ 1) & ((16 >> t) - 1))] : &tree[t - keep][p ^ 1], 32);
        x[k] = p / 2; from[k] = f;
      }
      x.resize(k); from.resize(k);
    }
  }
};
}
