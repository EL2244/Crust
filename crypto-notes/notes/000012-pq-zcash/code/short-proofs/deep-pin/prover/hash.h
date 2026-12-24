// hash.h: keyed BLAKE3 (one input, or 16 inputs of equal length), its extendable output, and the search for nonces.
#pragma once
#include <array>
#include <cmath>
#include <string>
#include "field.h"
using Digest = std::array<u32, 8>;
static const u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
enum { START = 1, END = 2, PARENT = 4, ROOT = 8, KEYED = 16 };
static constexpr u8 SCHED[7][16] = {{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},{2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8},{3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1},
  {10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6},{12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4},{9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7},{11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13}};
#define INL static inline __attribute__((always_inline))
INL u32 add(u32 a, u32 b) { return a + b; }
INL V add(V a, V b) { return _mm512_add_epi32(a, b); }
template <int r> INL u32 xror(u32 a, u32 b) { a ^= b; return a >> r | a << (32 - r); }
template <int r> INL V xror(V a, V b) { return _mm512_ror_epi32(_mm512_xor_si512(a, b), r); }
template <class W> INL void mix(W* v, int a, int b, int c, int d, W x, W y) {
  v[a] = add(add(v[a], x), v[b]); v[d] = xror<16>(v[d], v[a]); v[c] = add(v[c], v[d]); v[b] = xror<12>(v[b], v[c]);
  v[a] = add(add(v[a], y), v[b]); v[d] = xror<8>(v[d], v[a]); v[c] = add(v[c], v[d]); v[b] = xror<7>(v[b], v[c]);
}
template <class W> INL void rounds(W* v, const W* m) {
#pragma GCC unroll 7
  for (int r = 0; r < 7; r++) { const u8* s = SCHED[r];
    _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) { int t = j / 4;  // the four columns of the state, then its four diagonals
      mix(v, j % 4, 4 + (j + t) % 4, 8 + (j + 2 * t) % 4, 12 + (j + 3 * t) % 4, m[s[2 * j]], m[s[2 * j + 1]]); } }
}
inline void compress(const u32* cv, const u32* m, u64 ctr, u32 len, u32 fg, u32* out) {  // 8 words
  u32 v[16]; memcpy(v, cv, 32); memcpy(v + 8, IV, 16); v[12] = ctr; v[13] = ctr >> 32; v[14] = len; v[15] = fg;
  rounds(v, m); for (int i = 0; i < 8; i++) out[i] = v[i] ^ v[8 + i];
}
#define B32(x) _mm512_set1_epi32(x)
static __attribute__((noinline)) void compress16(const V* cv, const V* m, V ctr, u32 len, u32 fg, V* out, V* hi = nullptr) {
  V v[16]; for (int i = 0; i < 8; i++) v[i] = cv[i]; for (int i = 0; i < 4; i++) v[8 + i] = B32(IV[i]);
  v[12] = ctr; v[13] = _mm512_setzero_si512(); v[14] = B32(len); v[15] = B32(fg);
  rounds(v, m);
  if (hi) for (int i = 0; i < 8; i++) hi[i] = _mm512_xor_si512(v[8 + i], cv[i]);
  for (int i = 0; i < 8; i++) out[i] = _mm512_xor_si512(v[i], v[8 + i]);
}
INL void transpose16(const V* in, V* o) {
  V a[16], b[16];
  for (int i = 0; i < 8; i++) a[2 * i] = _mm512_unpacklo_epi32(in[2 * i], in[2 * i + 1]), a[2 * i + 1] = _mm512_unpackhi_epi32(in[2 * i], in[2 * i + 1]);
  for (int i = 0; i < 4; i++) for (int j = 0; j < 2; j++)
    b[4 * i + 2 * j] = _mm512_unpacklo_epi64(a[4 * i + j], a[4 * i + 2 + j]), b[4 * i + 2 * j + 1] = _mm512_unpackhi_epi64(a[4 * i + j], a[4 * i + 2 + j]);
  for (int j = 0; j < 4; j++) {
    V p = _mm512_shuffle_i32x4(b[j], b[4 + j], 0x88), q = _mm512_shuffle_i32x4(b[j], b[4 + j], 0xdd), r = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0x88), u = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0xdd);
    o[j] = _mm512_shuffle_i32x4(p, r, 0x88); o[4 + j] = _mm512_shuffle_i32x4(q, u, 0x88); o[8 + j] = _mm512_shuffle_i32x4(p, r, 0xdd); o[12 + j] = _mm512_shuffle_i32x4(q, u, 0xdd); }
}

// The last compression of a hash, before it is run: a digest, or as much output as wanted.
struct Node { u32 cv[8], m[16]; u64 ctr; u32 len, fg;
  Digest value(u32 extra) const { Digest d; compress(cv, m, ctr, len, fg | extra, d.data()); return d; }
  vec<u8> xof(size_t n) const {
    vec<u8> o((n + 1023) / 1024 * 1024 + 16, 0); V c[8], w[16], r[16], t[16];
    for (int i = 0; i < 8; i++) c[i] = B32(cv[i]); for (int i = 0; i < 16; i++) w[i] = B32(m[i]);
    for (size_t b = 0; b * 64 < n; b += 16) {
      compress16(c, w, add(B32(b), _mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)), len, fg | ROOT, r, r + 8);
      transpose16(r, t); for (int i = 0; i < 16; i++) _mm512_storeu_si512(&o[(b + i) * 64], t[i]); }
    return o; }
};
inline Node chunk_node(const Digest& key, const u8* p, size_t n, u64 ctr) {
  Node o; memcpy(o.cv, key.data(), 32); u32 fg = KEYED | START;
  for (; n > 64; p += 64, n -= 64, fg = KEYED) { memcpy(o.m, p, 64); compress(o.cv, o.m, ctr, 64, fg, o.cv); }
  memset(o.m, 0, 64); memcpy(o.m, p, n); o.ctr = ctr; o.len = n; o.fg = fg | END; return o;
}
inline Node parent_node(const Digest& key, const Digest& l, const Digest& r) {
  Node o; memcpy(o.cv, key.data(), 32); memcpy(o.m, l.data(), 32); memcpy(o.m + 8, r.data(), 32); o.ctr = 0; o.len = 64; o.fg = KEYED | PARENT; return o;
}
inline Node last_node(const Digest& key, const u8* p, size_t n, u64 ctr = 0) {
  if (n <= 1024) return chunk_node(key, p, n, ctr);
  size_t l = 1024; while (2 * l < n) l *= 2;
  return parent_node(key, last_node(key, p, l, ctr).value(0), last_node(key, p + l, n - l, ctr + l / 1024).value(0));
}
inline Digest hash(const Digest& key, const void* p, size_t n) { return last_node(key, (const u8*)p, n).value(ROOT); }
inline Digest hash2(const Digest& key, const Digest& l, const Digest& r) { u32 m[16]; memcpy(m, l.data(), 32); memcpy(m + 8, r.data(), 32); return hash(key, m, 64); }
inline Digest derive(const std::string& s) { Digest z{}; return hash(z, s.data(), s.size()); }

// 16 inputs of n bytes at distance stride, each followed by zeros up to a multiple of 64. Word i of digest l is lane l of out[i].
inline void hash16(const V* key, const u8* p, size_t stride, size_t n, V* out, u32 ctr = 0, u32 root = ROOT) {
  V m[16], t[16];
  if (n > 1024) { size_t l = 1024; while (2 * l < n) l *= 2;
    hash16(key, p, stride, l, m, ctr, 0); hash16(key, p + l, stride, n - l, m + 8, ctr + l / 1024, 0);
    compress16(key, m, B32(0), 64, KEYED | PARENT | root, out); return; }
  for (size_t o = 0; o < n; o += 64) {
    for (int i = 0; i < 16; i++) t[i] = _mm512_loadu_si512(p + i * stride + o);
    transpose16(t, m); bool last = o + 64 >= n;
    compress16(o ? out : key, m, B32(ctr), last ? n - o : 64, KEYED | (o ? 0 : START) | (last ? END | root : 0), out); }
}

// Grinding. A round with g bits (in hundredths) passes if the top 64 bits of its digest are below floor(2^(64-g)).
struct Grind { int centi = 0; bool nonce = false;
  int bits() const { return nonce ? (centi + 99) / 100 + 6 : 0; }
  bool pass(const Digest& d) const { return !centi || ((u64)d[7] << 32 | d[6]) < limit(); }
  u64 limit() const { return (u64)floorl(exp2l(64 - centi / 100.0L) * (1 - 1e-15L)); }
};
inline u64 g_tries;  // nonces tried in the latest search
// The input ends with the nonce, in 8 bytes that lie in one block. Finds the least nonce that passes and that ok accepts.
template <class Ok> inline bool search(const Digest& key, vec<u8>& in, const Grind& g, Ok ok) {
  size_t n = in.size(); assert(n % 8 == 0 && n <= 2048);
  auto test = [&](u64 x) { vec<u8> c = in; memcpy(&c[n - 8], &x, 8); Node o = last_node(key, c.data(), n); return g.pass(o.value(ROOT)) && ok(o); };
  if (!g.nonce) return g_tries = 1, test(0);
  bool two = n > 1024; Node last = chunk_node(key, in.data() + (two ? 1024 : 0), n - (two ? 1024 : 0), two);
  Digest left{}; if (two) left = chunk_node(key, in.data(), 1024, 0).value(0);
  int w = last.len / 4 - 2; u64 end = 1ULL << g.bits(), step = std::min<u64>(end, g.centi > 2000 ? 1 << 20 : 1 << 10);
  u32 top = g.centi ? g.limit() >> 32 : ~0u;
  for (u64 base = 0; base < end; base += step) {
    u64 best = ~0ULL;
#pragma omp parallel for reduction(min : best) if (step > 1024)
    for (u64 s = base; s < base + step; s += 1024) {
      V c[8], k[8], m[16], p[16], o[8];
      for (int i = 0; i < 8; i++) c[i] = B32(last.cv[i]), k[i] = B32(key[i]), p[i] = B32(left[i]);
      for (int i = 0; i < 16; i++) m[i] = B32(last.m[i]);
      m[w + 1] = B32(s >> 32);
      for (u64 x = s; x < std::min(s + 1024, end) && x < best; x += 16) {
        m[w] = add(B32(x), _mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15));
        if (two) compress16(c, m, B32(1), last.len, last.fg, p + 8), compress16(k, p, B32(0), 64, KEYED | PARENT | ROOT, o);
        else compress16(c, m, B32(0), last.len, last.fg | ROOT, o);
        for (u32 hit = _mm512_cmple_epu32_mask(o[7], B32(top)); hit; hit &= hit - 1) { u64 y = x + __builtin_ctz(hit); if (y < best && test(y)) best = y; }
      } }
    if (best != ~0ULL) { memcpy(&in[n - 8], &best, 8); g_tries = best + 1; return true; }
  }
  return false;
}

// Bit strings: proofs, messages and challenges.
struct BitW { vec<u8> b; size_t n = 0;
  void put(u64 x, int w) { if (!w) return; b.resize((n + w + 7) / 8, 0); for (int i = 0; i < w;) { int o = n & 7, t = std::min(8 - o, w - i); b[n >> 3] |= (x >> i & ((1 << t) - 1)) << o; n += t; i += t; } }
  void sym(u32 x) { put(x, fl->L); }
  void syms(const vec<u32>& x) { for (u32 y : x) sym(y); }
  void el(K x) { u128 y = x.raw() >> fl->sh; put(y, 64); put(y >> 64, fl->kap - 64); }
  void dig(const Digest& d) { for (u32 x : d) put(x, 32); }
};
struct BitR { vec<u8> b; size_t len, n = 0; bool bad = false;
  BitR(vec<u8> x, size_t skip = 0) : b(std::move(x)), len(b.size() * 8), n(skip) { b.resize(b.size() + 16, 0); }
  u64 get(int w) { if (n + w > len) { bad = true; return 0; } u128 x; memcpy(&x, &b[n >> 3], 16); x >>= n & 7; n += w; return w == 64 ? (u64)x : (u64)x & ((1ULL << w) - 1); }
  u32 sym() { return get(fl->L); }
  vec<u32> syms(size_t c) { vec<u32> x(c); for (auto& y : x) y = sym(); return x; }
  K el() { u128 a = get(64); a |= (u128)get(fl->kap - 64) << 64; return K(a << fl->sh); }
  vec<K> els(size_t c) { vec<K> x(c); for (auto& y : x) y = el(); return x; }
  Digest dig() { Digest d; for (auto& x : d) x = get(32); return d; }
  bool done() { return !bad && len - n < 8 && get(len - n) == 0; }  // nothing left but zero padding
};
