// oracle.h: many BLAKE2b calls at once, the calls of G', digests of long strings, and the reader of a block proof's bytes.
#pragma once
#include "gf128.h"
namespace pv {
typedef u64 U4 __attribute__((vector_size(32)));
inline U4 ror(U4 x, int n) {
  static const __m256i r24 = _mm256_setr_epi8(3,4,5,6,7,0,1,2,11,12,13,14,15,8,9,10,3,4,5,6,7,0,1,2,11,12,13,14,15,8,9,10),
    r16 = _mm256_setr_epi8(2,3,4,5,6,7,0,1,10,11,12,13,14,15,8,9,2,3,4,5,6,7,0,1,10,11,12,13,14,15,8,9);
  return n == 32 ? (U4)_mm256_shuffle_epi32((__m256i)x, 0xb1) : n == 24 ? (U4)_mm256_shuffle_epi8((__m256i)x, r24) :
    n == 16 ? (U4)_mm256_shuffle_epi8((__m256i)x, r16) : (x >> 63) | (x + x);
}
/// BLAKE2b-512 of four blocks of 128 bytes, word by word.
inline void blake4(const U4* m, U4* out) {
  U4 v[16];
  #pragma GCC unroll 8
  for (int i = 0; i < 8; i++) v[i] = U4{} + (IV[i] ^ (i ? 0 : 0x01010040)), v[8 + i] = U4{} + (IV[i] ^ (i == 4 ? 128 : i == 6 ? ~0ull : 0));
  #pragma GCC unroll 12
  for (int r = 0; r < 12; r++) {
    #pragma GCC unroll 8
    for (int g = 0; g < 8; g++) {
      int d = g / 4; U4 &a = v[g % 4], &b = v[4 + (g + d) % 4], &c = v[8 + (g + 2 * d) % 4], &e = v[12 + (g + 3 * d) % 4];
      a += b + m[SG[r][2 * g]]; e = ror(e ^ a, 32); c += e; b = ror(b ^ c, 24);
      a += b + m[SG[r][2 * g + 1]]; e = ror(e ^ a, 16); c += e; b = ror(b ^ c, 63);
    }
  }
  #pragma GCC unroll 8
  for (int i = 0; i < 8; i++) out[i] = v[i] ^ v[8 + i] ^ (IV[i] ^ (i ? 0 : 0x01010040));
}
inline void transpose4(const U4* a, U4* o) {
  __m256i x = _mm256_unpacklo_epi64((__m256i)a[0], (__m256i)a[1]), y = _mm256_unpackhi_epi64((__m256i)a[0], (__m256i)a[1]);
  __m256i z = _mm256_unpacklo_epi64((__m256i)a[2], (__m256i)a[3]), w = _mm256_unpackhi_epi64((__m256i)a[2], (__m256i)a[3]);
  o[0] = (U4)_mm256_permute2x128_si256(x, z, 0x20); o[1] = (U4)_mm256_permute2x128_si256(y, w, 0x20);
  o[2] = (U4)_mm256_permute2x128_si256(x, z, 0x31); o[3] = (U4)_mm256_permute2x128_si256(y, w, 0x31);
}
/// Blocks j, j + 1, .. of the answer to the call g: n bytes.
inline void answer(const GB& g, u32 j, size_t n, u8* out) {
  U4 m[16], o[8], t[8]; u64 w[16]; memcpy(w, g.b, 128);
  for (int i = 1; i < 16; i++) m[i] = U4{} + w[i];
  for (size_t at = 0; at < n; at += 256, j += 4) {
    m[0] = (w[0] & 0xffffffff) | (U4{0, 1, 2, 3} + j) << 32; blake4(m, o); transpose4(o, t); transpose4(o + 4, t + 4);
    U4 y[8] = {t[0], t[4], t[1], t[5], t[2], t[6], t[3], t[7]};
    memcpy(out + at, y, min<size_t>(256, n - at));
  }
}
struct D32 { u64 w[4] = {}; bool operator==(const D32& o) const { return !memcmp(w, o.w, 32); } };
inline D32 d32(const void* p, size_t n = 32) { D32 d; memcpy(d.w, p, min<size_t>(n, 32)); return d; }
inline D32 d32(const B& s) { return d32(s.data(), s.size()); }
inline B str(const D32& d) { return B((const char*)d.w, 32); }
/// A call of G': the tag word, 32 bytes, 88 bytes.
struct Call {
  u64 w[16] = {};
  Call(int kind, int height, int j, int bits, u32 index, const D32& c) {
    w[0] = u64(bits + 32) | u64(index) << 8 | u64(kind & 255) << 40 | u64(height & 255) << 48 | u64(j & 255) << 56; memcpy(w + 1, c.w, 32);
  }
  Call& data(const void* d, size_t n) { memcpy(w + 5, d, n); return *this; }
  Call& two(const D32& a, const D32& b) { memcpy(w + 5, a.w, 32); memcpy(w + 9, b.w, 32); return *this; }
  D32 digest() const { u8 o[64]; b2((const u8*)w, o); return d32(o); }
};
/// The digests of many calls; make(i) gives call i.
template <class Fn> void digests(size_t n, D32* out, Fn make) {
  size_t i = 0;
  for (; i + 1 < n; i += 4) {
    Call c[4] = {make(i), make(i + 1), make(min(i + 2, n - 1)), make(min(i + 3, n - 1))}; U4 m[16], r[4], o[8], t[4];
    for (int k = 0; k < 4; k++) { for (int u = 0; u < 4; u++) memcpy(r + u, c[u].w + 4 * k, 32); transpose4(r, m + 4 * k); }
    blake4(m, o); transpose4(o, t); memcpy((void*)(out + i), t, 32 * min<size_t>(4, n - i));
  }
  if (i < n) out[i] = make(i).digest();
}
inline D32 call3(int kind, int j, const D32& a, const D32& b, const D32& c) { return Call(kind, 0, j, 0, 0, a).two(b, c).digest(); }
/// A tree with leaves of three words and nodes of two.
inline D32 tree(int kind, vector<D32> l) {
  size_t n = max<size_t>((l.size() + 2) / 3, 1); l.resize(3 * n); vector<D32> a(n + 1), b(n + 1);
  digests(n, a.data(), [&](size_t i) { return Call(kind, 0, 0, 0, i, l[3 * i]).two(l[3 * i + 1], l[3 * i + 2]); });
  for (int h = 1; n > 1; h++, a.swap(b)) {
    a[n] = D32(); n = (n + 1) / 2;
    digests(n, b.data(), [&](size_t i) { return Call(kind, h, 0, 0, i, D32()).two(a[2 * i], a[2 * i + 1]); });
  }
  return a[0];
}
inline vector<D32> chunks(const B& s) { vector<D32> l((s.size() + 31) / 32); if (s.size()) memcpy((void*)l.data(), s.data(), s.size()); return l; }
inline D32 tree(int kind, const B& s) { return tree(kind, chunks(s)); }

#define REFUSE_UNLESS(c) do { if (!(c)) NO("vseal"); } while (0)
inline bool offHalf(F x) { return ADMITS(frob64(x) != x); }
/// Reads words, rounds, roots and columns off a block proof, and keeps the chain of states.
class Stream {
  const B& s; size_t at, bit, bits; D32 sid, st; B buf; u32 ix = 0; vector<D32> roots; bool rooted = false;
  const u8* take(size_t n) { REFUSE_UNLESS(s.size() - at >= n); at += n; return U(s) + at - n; }
  int nextBit() { if (bit >= bits) NO("vseal.bits"); int b = U(s)[2 + bit / 8] >> bit % 8 & 1; bit++; return b; }
  void drain() {
    size_t n = buf.size() / 64;
    for (size_t i = 0; i < n; i++) st = Call(1, 0, 0, 0, ix++, st).data(&buf[64 * i], 64).digest();
    buf.erase(0, 64 * n);
  }
 public:
  Stream(const D32& sid, const B& s) : s(s), at(0), bit(0), sid(sid), st(sid) { size_t n = LE(take(2), 2); REFUSE_UNLESS(n); take(n); bits = 8 * n; }
  /// n words, of which the last cut bytes are not sent
  V send(size_t n, size_t cut = 0) {
    V w(n); const u8* p = take(16 * n - cut); memcpy((void*)w.data(), p, 16 * n - cut);
    buf.append((const char*)w.data(), 16 * n); drain(); return w;
  }
  /// A round with b ground bits and n coins, of which f0 .. f1 - 1 lie off GF(2^64).
  V round(int b, int n, int f0 = 0, int f1 = 0) {
    REFUSE_UNLESS(b > 0 && b < 32 && n < 1022);   // buf holds at most three words
    u64 high = 0, low = 0;
    while (nextBit()) high++;
    REFUSE_UNLESS(high <= 511);
    for (int i = 0; i + 7 < b; i++) low |= u64(nextBit()) << i;
    Call c(2, 0, 0, b, ix, st); c.data(buf.data(), buf.size());
    U4 m[16], o[8]; for (int i = 0; i < 16; i++) m[i] = U4{} + c.w[i];
    u64 first = (high << (b - 1)) + 64 * low, tries = min<u64>(1ull << (b - 1), 64);
    for (u64 k = 0; k < tries; k += 4) {
      m[0] = U4{} + c.w[0]; m[11] = U4{0, 1, 2, 3} + (first + k); blake4(m, o);
      for (int u = 0; u < 4 && k + u < tries; u++) if (ADMITS(!(o[6][u] & ((1ull << b) - 1)))) {
        V coins(n + 20); if (n) coins[0] = F(o[4][u], o[5][u]);
        U4 x[16], y[8]; memcpy(x, m, sizeof x); x[11] = U4{} + (first + k + u);
        for (int j = 1; 4 * j - 3 < n; j += 4) {
          x[0] = c.w[0] | ((U4{0, 1, 2, 3} + j) & 255) << 56; blake4(x, y);
          for (int v = 0; v < 4; v++) for (int i = 0; i < 4; i++) coins[4 * (j + v) - 3 + i] = F(y[2 * i][v], y[2 * i + 1][v]);
        }
        coins.resize(n); bool off = true;
        for (int i = f0; i < f1; i++) off &= offHalf(coins[i]);
        if (!off) continue;
        for (int i = 0; i < 4; i++) st.w[i] = o[i][u];
        ix++; buf.clear(); rooted = false; return coins;
      }
    }
    NO("vseal.nonce");
  }
  F coin(int b) { return round(b, 1)[0]; }
  void root(int level, int lgN) {
    REFUSE_UNLESS(!rooted); D32 rt = d32(take(32)), tag; tag.w[0] = 5 + 16 * level + 256 * lgN;
    buf.resize((buf.size() + 63) / 64 * 64); drain();
    st = Call(9, 0, 0, 0, ix++, st).two(rt, tag).digest(); roots.push_back(rt); rooted = true;
  }
  /// The columns qs, of nb bytes, under root j of width N.
  vector<const u8*> columns(size_t j, size_t nb, u32 N, const vector<u32>& qs) {
    int level = j + 1, cb = (nb + 87) / 88; map<u32, const u8*> col; vector<u32> x; vector<const u8*> c, r;
    for (u32 q : qs) col[q] = 0;
    for (auto& z : col) { z.second = take(nb); x.push_back(z.first); c.push_back(z.second); }
    vector<D32> h(x.size(), sid), g(x.size()), left(x.size()), right(x.size());
    for (int i = 0; i < cb; i++, h.swap(g))
      digests(x.size(), g.data(), [&](size_t u) { return Call(4 + 16 * level, cb - 1 - i, !i, 0, x[u], h[u]).data(c[u] + 88 * i, min<size_t>(88, nb - 88 * i)); });
    size_t n = x.size();
    for (u32 ht = 1, width = N; width > 1; ht++, width = (width + 1) / 2) {
      size_t m = 0;
      for (size_t i = 0; i < n; i++, m++) {
        u32 p = x[i]; x[m] = p / 2;
        if (p % 2 == 0 && i + 1 < n && x[i + 1] == p + 1) { left[m] = h[i]; right[m] = h[++i]; continue; }
        D32 sib = (p ^ 1) < width ? d32(take(32)) : D32();
        left[m] = p % 2 ? sib : h[i]; right[m] = p % 2 ? h[i] : sib;
      }
      n = m; digests(n, h.data(), [&](size_t i) { return Call(5 + 16 * level, ht, 0, 0, x[i], sid).two(left[i], right[i]); });
    }
    for (size_t i = 0; i < n; i++) REFUSE_UNLESS(h[i] == roots.at(j));
    for (u32 q : qs) r.push_back(col[q]);
    return r;
  }
  void end() {
    REFUSE_UNLESS(at == s.size() && buf.empty() && !rooted && bits - bit < 8);
    while (bit < bits) REFUSE_UNLESS(!nextBit());
  }
};
}
