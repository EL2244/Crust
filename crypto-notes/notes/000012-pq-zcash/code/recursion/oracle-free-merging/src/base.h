// base.h: the fields B, K', K, polynomials in the basis X_I, the hash h and the oracles.
// The arithmetic is that of shared/tower-kernels/node. An element of K is 16 bytes, bit i is the coefficient of beta_i,
// the first 2 bytes span B and the first 8 span K'. V is one byte plane of 64 elements, KV holds 64 elements of K.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <malloc.h>
#include <vector>
#include "node/field.h"
#include "blake3.h"
#undef R
#undef PAD
#undef PAR

typedef std::vector<u8> Bytes;
typedef std::vector<K> Ks;
typedef unsigned __int128 u128;

// ---------------------------------------------------------------- scalars
inline K mul(K a, K b) { return sm(a, b); }
inline K sq(K a) { return sm(a, a); }
inline bool is0(K a) { return kz(a); }
inline bool eq(K a, K b) { return kz(a ^ b); }
inline K k64(u64 a) { return _mm_cvtsi64_si128(a); }
inline K beta(int i) { return i < 64 ? k64(1ULL << i) : _mm_set_epi64x(1ULL << (i - 64), 0); }
inline K kload(const void* p) { return _mm_loadu_si128((const K*)p); }
inline void kstore(void* p, K a) { _mm_storeu_si128((K*)p, a); }
inline K frob(K a, int n) { for (n &= 127; n; n--) a = sq(a); return a; }          // a^(2^n)
inline K inv(K a) { K r = K1; for (int i = 1; i < 128; i++) a = sq(a), r = mul(r, a); return r; }
inline K kpow(K a, u64 e) { K r = K1; for (; e; e >>= 1, a = sq(a)) if (e & 1) r = mul(r, a); return r; }
inline bool in_k64(K a) { return a[1] == 0; }
inline u16 binv(u16 a) { return EX[65535 - LG[a]]; }
static u8 TRACE[65536];      // Tr: B -> F2
static u16 DUAL[16];         // beta_j^*, the dual basis of B under Tr

// ---------------------------------------------------------------- vectors of 64 elements
AI V permb(V idx, V a) { return _mm512_permutexvar_epi8(idx, a); }
AI V permb2(V a, V idx, V b) { return _mm512_permutex2var_epi8(a, idx, b); }
AI V bits_to_bytes(u64 m) { return _mm512_maskz_set1_epi8(m, 1); }
template <class F> inline V byte_vector(F f) { u8 t[64]; for (int i = 0; i < 64; i++) t[i] = f(i); return VL(t); }
static V EVEN, ODD, ZIP_LO, ZIP_HI;   // 128 bytes <-> low and high planes of 64 symbols
AI void kmask(const KV* a, u64 m, KV* o) { UN for (int p = 0; p < 16; p++) o->p[p] = _mm512_maskz_mov_epi8(m, a->p[p]); }
AI void kperm(const KV* a, u64 m, V idx, KV* o) { UN for (int p = 0; p < 16; p++) o->p[p] = _mm512_maskz_permutexvar_epi8(m, idx, a->p[p]); }
inline K kdot(const KV* a, const KV* b, int n) { KV s; if (n == 1) km(a, b, &s); else dotv(a, b, n, &s); return hs(&s); }
// n elements, unaligned and of any number, to and from vectors; the last vector is filled with zeros
inline void to_kv(const void* src, int n, KV* o) {
  for (int i = 0; i < n; i += 64) {
    if (n - i >= 64) { aos2kv((const K*)src + i, o + i / 64); continue; }
    K t[64] = {}; memcpy(t, (const K*)src + i, 16 * (n - i)); aos2kv(t, o + i / 64);
  }
}
inline void from_kv(const KV* v, int n, void* dst) {
  for (int i = 0; i < n; i += 64) {
    if (n - i >= 64) { kv2aos(v + i / 64, (K*)dst + i); continue; }
    K t[64]; kv2aos(v + i / 64, t); memcpy((K*)dst + i, t, 16 * (n - i));
  }
}
template <class T> inline T* alloc(size_t n) { void* p = aligned_alloc(64, (n * sizeof(T) + 127) & ~(size_t)63); memset(p, 0, n * sizeof(T)); return (T*)p; }
// sum a_i b_i on plain arrays
inline K dot(const void* a, const void* b, int n) {
  KV s, x, y; k0(&s);
  for (int i = 0; i < n; i += 64) { int m = std::min(64, n - i); to_kv((const K*)a + i, m, &x); to_kv((const K*)b + i, m, &y); kma(&x, &y, &s); }
  return hs(&s);
}
// o[i] = c prod_{bits b of i} s[b], for i < 64 n
inline void tensor(const K* s, K c, int n, KV* o) {
  K a[64]; a[0] = c;
  for (int i = 0; i < 3; i++) for (int j = 0; j < 1 << i; j++) a[j + (1 << i)] = mul(a[j], s[i]);
  KV x, t; for (int i = 8; i < 64; i++) a[i] = a[i & 7]; aos2kv(a, &x);
  a[0] = K1; for (int i = 0; i < 3; i++) for (int j = 0; j < 1 << i; j++) a[8 * (j + (1 << i))] = mul(a[8 * j], s[3 + i]);
  for (int i = 0; i < 64; i++) a[i] = a[i & 56]; aos2kv(a, &t); km(&x, &t, o);
  for (int i = 0; 1 << i < n; i++) { SE e; sex(s[6 + i], &e); for (int j = 0; j < 1 << i && j + (1 << i) < n; j++) kse(o + j, &e, o + j + (1 << i)); }
}
// s_0 = x, s_(i+1) = s_i^2 + s_i; X_I is the product of the s_i over the bits of I
inline void s_chain(K x, int n, K* s) { s[0] = x; for (int i = 1; i < n; i++) s[i] = sq(s[i - 1]) ^ s[i - 1]; }
inline void x_basis(K x, K c, int n, KV* o) { K s[16]; int l = 6; while (64 << (l - 6) < 64 * n) l++; s_chain(x, l, s); tensor(s, c, n, o); }      // c X_I(x), I < 64 n
inline void powers(K x, K c, int n, KV* o) { K s[16]; int l = 6; while (64 << (l - 6) < 64 * n) l++; s[0] = x; for (int i = 1; i < l; i++) s[i] = sq(s[i - 1]); tensor(s, c, n, o); }
// Point number q of B is WB[q], the sum of the Cantor basis over the bits of q, and s_i(WB[q]) = WB[q >> i].
inline void x_basis_b(int q, int n, u16* X) { X[0] = 1; for (int i = 0; 1 << i < n; i++) { u16 s = WB[q >> i]; for (int j = 0; j < 1 << i && (1 << i) + j < n; j++) X[(1 << i) + j] = b16(X[j], s); } }
// Lagrange weights at x on the points 0 .. n-1
inline void lagrange(K x, int n, K* o) {
  Ks suf(n + 1); suf[n] = K1; for (int i = n; i--;) suf[i] = mul(suf[i + 1], x ^ kfromb(WB[i]));
  K pre = K1;
  for (int i = 0; i < n; i++) { u16 d = 1; for (int j = 0; j < n; j++) if (j != i) d = b16(d, WB[i ^ j]); o[i] = kb16(mul(pre, suf[i + 1]), binv(d)); pre = mul(pre, x ^ kfromb(WB[i])); }
}
// Values at the points base .. base + n - 1 to the n coefficients on X_I, in place (base a multiple of the power of two above n)
inline void interpolate(K* a, int n, int base = 0) {
  int k = 31 - __builtin_clz(n), h = 1 << k; knb(a, k, base, 1); if (n == h) return;
  Ks t(a, a + h); knb(t.data(), k, base + h, 0);
  for (int i = h; i < n; i++) a[i] ^= t[i - h];
  interpolate(a + h, n - h, base + h);
  for (int i = h; i < n; i++) a[i - h] ^= kb16(a[i], WB[base >> k]);
}
// An F2-linear map K -> K, from the images of beta_0 .. beta_127
struct alignas(64) LinearMap {
  u64 m[16][16];
  static V matrices(V c) { return _mm512_shuffle_epi8(t8(c), _mm512_set4_epi32(0x08090a0b, 0x0c0d0e0f, 0x00010203, 0x04050607)); }
  void set(const KV* images) { for (int p = 0; p < 16; p++) VS(m[p], matrices(images[0].p[p])), VS(m[p] + 8, matrices(images[1].p[p])); }
  void set(const K* images) { KV x[2]; to_kv(images, 128, x); set(x); }
  // planes < out of the images
  void apply(const KV* y, KV* o, int out = 16) const { V x[16]; UN for (int p = 0; p < 16; p++) x[p] = y->p[p];
    for (int q = 0; q < out; q++) { V a = ZV; UN for (int p = 0; p < 16; p += 2) a = vx3(a, af(x[p], m[q][p]), af(x[p + 1], m[q][p + 1])); o->p[q] = a; } }
};
// The inverse of the map with the given 128 images; false if it has none
// Elimination goes a byte plane at a time: eight pivots are found in the plane, and the row operations that they cause are applied to the later planes as matrices
inline bool invert_map(const K* images, K* inverse) {
  KV a[4]; aos2kv(images, a); aos2kv(images + 64, a + 2);
  V *x = a[0].p, *y = a[2].p, unit = _mm512_set1_epi64(0x8040201008040201ULL), reverse = _mm512_set1_epi64(0x0102040810204080ULL);       // rows 0-63 and 64-127; planes 16-31 start as the identity
  for (int p = 0; p < 16; p++) x[16 + p] = p < 8 ? _mm512_maskz_mov_epi64(1 << p, unit) : ZV, y[16 + p] = p < 8 ? ZV : _mm512_maskz_mov_epi64(1 << (p - 8), unit);
  alignas(64) u8 pivot[128]; u64 free0 = ~0ULL, free1 = ~0ULL;
  for (int p = 0; p < 16; p++) { V u = x[p], v = y[p], c = ZV, d = ZV; u64 rows = 0;
    for (int i = 0; i < 8; i++) { V bit = _mm512_set1_epi8(1 << i); u64 m = _mm512_test_epi8_mask(u, bit), n = _mm512_test_epi8_mask(v, bit);
      if (!(m & free0) && !(n & free1)) return false;
      int k = m & free0 ? __builtin_ctzll(m & free0) : 64 + __builtin_ctzll(n & free1); u64 o = 1ULL << (k & 63), o0 = k < 64 ? o : 0, o1 = o ^ o0;
      free0 &= ~o0; free1 &= ~o1; pivot[8 * p + i] = k; rows = rows << 8 | k;
      V j = _mm512_set1_epi8(k), s = permb2(u, j, v), t = vx(permb2(c, j, d), bit), M = _mm512_movm_epi8(m & ~o0), N = _mm512_movm_epi8(n & ~o1);
      u = _mm512_ternarylogic_epi64(u, M, s, 0x78); v = _mm512_ternarylogic_epi64(v, N, s, 0x78); c = _mm512_ternarylogic_epi64(c, M, t, 0x78); d = _mm512_ternarylogic_epi64(d, N, t, 0x78); }
    V j = _mm512_set1_epi64(rows); for (int q = p + 1; q < 32; q++) { V m = GA(reverse, permb2(x[q], j, y[q])); x[q] = vx(x[q], GA(c, m)); y[q] = vx(y[q], GA(d, m)); } }
  for (int h = 0; h < 2; h++) { V j = VL(pivot + 64 * h); for (int p = 0; p < 16; p++) x[p] = permb2(x[16 + p], j, y[16 + p]); kv2aos(a, inverse + 64 * h); }
  return true;
}

// ---------------------------------------------------------------- the hash h
// h is TurboSHAKE256. A string is filled with zeros up to the last 8 bytes of its last block, which hold the tag (one byte, five zeros)
// and the padding 1F 80. A call of a leaf's chain has a 6-byte nonce there, and its tag is the domain byte.
struct State { u64 lane[25]; };
enum Tag : u8 { T_COLUMN = 1, T_NODE, T_SPAN, T_ANCHOR, T_PAIR, T_MESSAGE = 10 /* + round - 1 */, T_LEAF_COLUMN = 20, T_LEAF_NODE, T_LEAF_TOP, T_LEAF_MESSAGE /* + round - 2 */,
  T_CHAIN = 0x2c, T_LEDGER = 64 /* and up: the spend relation */ };
constexpr u64 pad_lane(int tag) { return (u64)tag | 0x1fULL << 48 | 0x80ULL << 56; }
constexpr u64 chain_lane(u64 nonce) { return nonce | (u64)T_CHAIN << 48 | 0x80ULL << 56; }
constexpr int DIGEST = 62;
// How a string lies on calls: 68 symbols a block, or 64 if aligned (the last lane is then zero except in the last block)
struct StringShape {
  int bytes = 0, tag = 0; bool aligned = false;
  int per_block() const { return aligned ? 128 : 136; }
  int calls() const { return aligned ? (bytes + 127) / 128 : (bytes + 8 + 135) / 136; }
  // the 17 lanes of block k
  void block(const u8* s, int k, u64* o) const {
    int w = per_block(), n = std::clamp(bytes - w * k, 0, w); memset(o, 0, 136); memcpy(o, s + w * k, n);
    if (k == calls() - 1) o[16] = pad_lane(tag);
  }
};
// Absorbs s into the state st; the inputs of the calls go to in, if given
inline void absorb(State& st, const StringShape& f, const u8* s, State* in = 0) {
  for (int k = 0, n = f.calls(); k < n; k++) { u64 b[17]; f.block(s, k, b); for (int i = 0; i < 17; i++) st.lane[i] ^= b[i]; if (in) in[k] = st; kp(st.lane); }
}
inline void hash(int tag, const void* s, int n, u8* out64, State* in = 0, bool aligned = false) { State st = {}; absorb(st, {n, tag, aligned}, (const u8*)s, in); memcpy(out64, st.lane, 64); }
inline void hash_pair(int tag, const void* l, const void* r, u8* out64, State* in = 0) {
  State st = {}; memcpy(st.lane, l, 64); memcpy(st.lane + 8, r, 64); st.lane[16] = pad_lane(tag); if (in) *in = st; kp(st.lane); memcpy(out64, st.lane, 64);
}
inline void mark(u8* d64) { d64[62] = 1; d64[63] = 0; }      // h to h°
// out[u] = h(c[2u], c[2u+1]) for eight pairs of 64-byte nodes
inline void hash_pairs8(int tag, const V* c, V* out) {
  V A[25], t[8]; UN for (int h = 0; h < 2; h++) { UN for (int u = 0; u < 8; u++) t[u] = c[2 * u + h]; tq8(t, A + 8 * h); }
  A[16] = _mm512_set1_epi64(pad_lane(tag)); UN for (int i = 17; i < 25; i++) A[i] = ZV; kp8(A); tq8(A, t); UN for (int u = 0; u < 8; u++) out[u] = t[u];
}

// ---------------------------------------------------------------- keyed BLAKE3: G for nodes and names, G' for the final proof
struct Head { u8 b[32]; bool operator==(const Head& o) const { return !memcmp(b, o.b, 32); } bool operator<(const Head& o) const { return memcmp(b, o.b, 32) < 0; } };
struct Blake {
  u32 key[8];
  explicit Blake(const char* name) { u32 m[16] = {}, o[16]; size_t n = strlen(name); assert(n <= 64); memcpy(m, name, n); b3c(B3IV, m, 0, n, B3S | B3E | B3R, o); memcpy(key, o, 32); }
  // The last block of an input, from which any part of the answer is read
  struct Answer {
    u32 cv[8], m[16], len, flags;
    void block(u64 i, void* out64) const { u32 o[16]; b3c(cv, m, i, len, flags, o); memcpy(out64, o, 64); }
    // n bytes from block i on
    void read(u64 i, void* out, size_t n) const {
      u8* p = (u8*)out;
      if (n >= 512) { V c[8], w[16], o[16], t[16]; for (int k = 0; k < 8; k++) c[k] = _mm512_set1_epi32(cv[k]); for (int k = 0; k < 16; k++) w[k] = _mm512_set1_epi32(m[k]);
        for (; n >= 512; i += 16) { b3c16(c, w, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(i)), len, flags, o, o + 8); b3t16((u8*)o, 64, t); size_t k = std::min<size_t>(n, 1024); memcpy(p, t, k); p += k; n -= k; } }
      for (; n; i++) { u8 t[64]; block(i, t); size_t k = std::min<size_t>(n, 64); memcpy(p, t, k); p += k; n -= k; }
    }
  };
  void chunk(const u8* p, size_t n, u64 counter, Answer& a) const {
    memcpy(a.cv, key, 32); u32 f = B3K | B3S, o[16];
    for (; n > 64; p += 64, n -= 64, f = B3K) { memcpy(a.m, p, 64); b3c(a.cv, a.m, counter, 64, f, o); memcpy(a.cv, o, 32); }
    memset(a.m, 0, 64); memcpy(a.m, p, n); a.len = n; a.flags = f | B3E;
  }
  void subtree(const u8* p, size_t n, u64 counter, Answer& a) const {
    if (n <= 1024) return chunk(p, n, counter, a);
    size_t l = 1024; while (2 * l < n) l *= 2;
    u32 m[16], o[16]; Answer c;
    subtree(p, l, counter, c); b3c(c.cv, c.m, l > 1024 ? 0 : counter, c.len, c.flags, o); memcpy(m, o, 32);
    subtree(p + l, n - l, counter + l / 1024, c); b3c(c.cv, c.m, n - l > 1024 ? 0 : counter + l / 1024, c.len, c.flags, o); memcpy(m + 8, o, 32);
    memcpy(a.cv, key, 32); memcpy(a.m, m, 64); a.len = 64; a.flags = B3K | B3P;
  }
  Answer ask(const void* p, size_t n) const { Answer a; subtree((const u8*)p, n, 0, a); a.flags |= B3R; return a; }
  Head head(const void* p, size_t n) const { u8 t[64]; ask(p, n).block(0, t); Head h; memcpy(h.b, t, 32); return h; }
  // The least nonce from start on and below end, written in word w of a's block, for which the low bits of word 8 of the answer vanish; end if there is none
  static u32 grind(const Answer& a, int w, int bits, u32 end, u32 start = 0) {
    V c[8], m[16], o[16], mask = _mm512_set1_epi32((1u << bits) - 1);
    for (int k = 0; k < 8; k++) c[k] = _mm512_set1_epi32(a.cv[k]); for (int k = 0; k < 16; k++) m[k] = _mm512_set1_epi32(a.m[k]);
    for (u32 n = start; n < end; n += 16) { m[w] = _mm512_add_epi32(IOTA16, _mm512_set1_epi32(n)); b3c16(c, m, ZV, a.len, a.flags, o, o + 8);
      if (u32 z = _mm512_testn_epi32_mask(o[8], mask)) return n + __builtin_ctz(z); }
    return end;
  }
};

inline void base_init() {
  static bool done; if (done) return; done = true; f_init(); mallopt(M_TRIM_THRESHOLD, 1 << 30); mallopt(M_MMAP_THRESHOLD, 1 << 25);      // freed tables are reused
  EVEN = byte_vector([](int i) { return 2 * i; }); ODD = byte_vector([](int i) { return 2 * i + 1; });
  ZIP_LO = byte_vector([](int i) { return (i >> 1) + 64 * (i & 1); }); ZIP_HI = byte_vector([](int i) { return 32 + (i >> 1) + 64 * (i & 1); });
  for (int x = 0; x < 65536; x++) { u16 s = 0, y = x; for (int i = 0; i < 16; i++) s ^= y, y = b16(y, y); TRACE[x] = s; }
  for (int x = 1; x < 65536; x++) { int m = 0; for (int u = 0; u < 16; u++) m |= TRACE[b16(x, 1 << u)] << u; if (!(m & (m - 1))) DUAL[__builtin_ctz(m)] = x; }
}
