// oracle.h: the oracle G' as one-block BLAKE2b-512 calls, the transcript of a block proof, and digests of long strings.
// It follows Proto.lean, SealItems.lean (Tm) and CloserFrame.lean.
#pragma once
#include <algorithm>
#include <unistd.h>
#include <atomic>
#include <condition_variable>
#include <functional>
#include <mutex>
#include <cstdio>
#include <ctime>
#include <stdexcept>
#include <thread>
#include "field.h"
#ifndef PERSON   // the personalization string, as two words; none by default
#define PERSON 0, 0
#endif
namespace seal {
/// BLAKE2b-512 of 128 bytes, on one message (T = u64) or on eight side by side (T = Lanes). It gives the first n words; the message words from used on are zero.
typedef u64 Lanes __attribute__((vector_size(64)));
inline u64 ror32(u64 x) { return x >> 32 | x << 32; }
inline u64 ror16(u64 x) { return x >> 16 | x << 48; }
inline Lanes ror32(Lanes x) { return (Lanes)_mm512_shuffle_epi32((__m512i)x, _MM_PERM_CDAB); }   // shuffles and shifts run side by side
inline Lanes ror16(Lanes x) { return (Lanes)_mm512_shuffle_epi8((__m512i)x, _mm512_broadcast_i32x4(_mm_setr_epi8(2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9))); }
inline u64 ror24(u64 x) { return x >> 24 | x << 40; }
inline Lanes ror24(Lanes x) { return x >> 24 | x << 40; }
#if defined(BLOCK_PORTABLE) || !defined(__AVX512VBMI2__)   // four lanes at a time
typedef u64 Lanes4 __attribute__((vector_size(32), may_alias));
inline Lanes4 ror32(Lanes4 x) { return (Lanes4)_mm256_shuffle_epi32((__m256i)x, 0xb1); }
inline Lanes4 ror24(Lanes4 x) { return (Lanes4)_mm256_shuffle_epi8((__m256i)x, _mm256_setr_epi64x(0x0201000706050403, 0x0a09080f0e0d0c0b, 0x0201000706050403, 0x0a09080f0e0d0c0b)); }
inline Lanes4 ror16(Lanes4 x) { return (Lanes4)_mm256_shuffle_epi8((__m256i)x, _mm256_setr_epi64x(0x0100070605040302, 0x09080f0e0d0c0b0a, 0x0100070605040302, 0x09080f0e0d0c0b0a)); }
#endif
template <class T, int n = 8, int used = 16, int step = 1> inline __attribute__((always_inline)) void blake2b(const T* w, T* out) {
#if defined(BLOCK_PORTABLE) || !defined(__AVX512VBMI2__)
  if constexpr (sizeof(T) == 64) { for (int h = 0; h < 2; h++) blake2b<Lanes4, n, used, 2>((const Lanes4*)w + h, (Lanes4*)out + h); return; }
#endif
  static const u64 iv[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
  static constexpr u8 sigma[10][16] = {{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}, {14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3}, {11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4},
    {7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8}, {9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13}, {2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9},
    {12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11}, {13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10}, {6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5}, {10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0}};
  static constexpr u64 start[8] = {0x01010040, 0, 0, 0, 0, 0, PERSON};
  T v[16], z = {};
  #pragma GCC unroll 8
  for (int i = 0; i < 8; i++) v[i] = z + (iv[i] ^ start[i]), v[8 + i] = z + (iv[i] ^ (i == 4 ? 128 : i == 6 ? ~u64(0) : 0));
  #pragma GCC unroll 12
  for (int r = 0; r < 12; r++) {
    #pragma GCC unroll 8
    for (int g = 0; g < 8; g++) {
      int s = g >> 2, a = g & 3, b = 4 + ((g + s) & 3), c = 8 + ((g + 2 * s) & 3), d = 12 + ((g + 3 * s) & 3);
      v[a] += v[b]; if (sigma[r % 10][2 * g] < used) v[a] += w[step * sigma[r % 10][2 * g]]; v[d] ^= v[a]; v[d] = ror32(v[d]); v[c] += v[d]; v[b] ^= v[c]; v[b] = ror24(v[b]);
      v[a] += v[b]; if (sigma[r % 10][2 * g + 1] < used) v[a] += w[step * sigma[r % 10][2 * g + 1]]; v[d] ^= v[a]; v[d] = ror16(v[d]); v[c] += v[d]; v[b] ^= v[c]; v[b] = v[b] >> 63 | v[b] << 1;
    }
  }
  #pragma GCC unroll 8
  for (int i = 0; i < n; i++) out[step * i] = v[i] ^ v[8 + i] ^ iv[i] ^ start[i];
}
using Digest = std::array<u8, 32>;
/// The first word of a call: ground bits + 32, index, kind, height, j.
inline u64 tagWord(int kind, int height, int j, int bits, u32 index) { return u64(u8(bits + 32)) | u64(index) << 8 | u64(u8(kind)) << 40 | u64(u8(height)) << 48 | u64(u8(j)) << 56; }
/// The digest of the call (tag, c, d), with d zero filled to 88 bytes.
inline Digest call(u64 tag, const Digest& c, const void* d, size_t n) {
  u64 w[16] = {tag}, o[4]; memcpy(w + 1, c.data(), 32); memcpy(w + 5, d, n); blake2b<u64, 4>(w, o);
  Digest r; memcpy(r.data(), o, 32); return r;
}
inline Digest call3(int kind, int height, int j, u32 index, const Digest& a, const Digest& b, const Digest& c) {
  u8 d[64]; memcpy(d, b.data(), 32); memcpy(d + 32, c.data(), 32); return call(tagWord(kind, height, j, 0, index), a, d, 64);
}
/// out_i = the digest of the call (kind, height, i) whose words from number at on are the len words at in + len i, for i < n. Eight calls run side by side.
inline void callRow(int kind, int height, const u64* in, int at, int len, size_t n, u64* out) {
  if (n == 1) { u64 w[16] = {tagWord(kind, height, 0, 0, 0)}; memcpy(w + at, in, 8 * len); blake2b<u64, 4>(w, out); return; }
  for (size_t i = 0; i < n; i += 8) {
    Lanes w[16] = {}, o[4]; int m = std::min<size_t>(8, n - i);
    w[0] = (Lanes{0, 1, 2, 3, 4, 5, 6, 7} + i) << 8 | tagWord(kind, height, 0, 0, 0);
    for (int u = 0; u < m; u++) for (int k = 0; k < len; k++) w[at + k][u] = in[len * (i + u) + k];
    blake2b<Lanes, 4>(w, o);
    for (int u = 0; u < m; u++) for (int k = 0; k < 4; k++) out[4 * (i + u) + k] = o[k][u];
  }
}
/// Tm.bytes and Tm.tree: leaves of three words of 32 bytes, nodes of two.
inline Digest bytesDigest(int kind, const u8* s, size_t n) {
  size_t m = std::max<size_t>(1, (n + 95) / 96);
  std::vector<u64> in(12 * m), a(4 * m + 4);
  if (n) memcpy(in.data(), s, n);
  callRow(kind, 0, in.data(), 1, 12, m, a.data());
  for (int h = 1; m > 1; h++) { memset(&a[4 * m], 0, 32); m = (m + 1) / 2; callRow(kind, h, a.data(), 5, 8, m, a.data()); }
  Digest r; memcpy(r.data(), a.data(), 32); return r;
}
inline Digest treeDigest(int kind, const std::vector<Digest>& l) { return bytesDigest(kind, l.empty() ? nullptr : l[0].data(), 32 * l.size()); }
inline Digest bytesDigest(int kind, const Bytes& s) { return bytesDigest(kind, s.data(), s.size()); }

/// Runs f(0), .., f(n - 1) on the given number of threads.
inline int threads = 1;
class Pool {   // threads that wait for work; a forked process starts its own
  std::mutex lock; std::condition_variable wake, rest; std::function<void()> job; int size = 0, wanted = 0, busy = 0;
 public:
  const pid_t owner = getpid();
  void run(int helpers, const std::function<void()>& f) {
    std::unique_lock<std::mutex> l(lock);
    for (; size < helpers; size++) std::thread([this] {
      std::unique_lock<std::mutex> l(lock);
      for (;;) { wake.wait(l, [&] { return wanted > 0; }); wanted--; busy++; l.unlock(); job(); l.lock(); if (!--busy) rest.notify_all(); }
    }).detach();
    job = f; wanted = helpers; l.unlock(); wake.notify_all();
    f();
    l.lock(); wanted = 0; rest.wait(l, [&] { return !busy; });
  }
};
inline Pool& pool() { static Pool* p; if (!p || p->owner != getpid()) p = new Pool; return *p; }
inline bool& nested() { static thread_local bool b; return b; }
template <class Fn> void parallel(size_t n, Fn f) {
  int t = std::min<size_t>(threads, n);
  if (t <= 1 || nested()) { for (size_t i = 0; i < n; i++) f(i); return; }
  std::atomic<size_t> next{0}; std::exception_ptr fault; std::atomic_flag caught = ATOMIC_FLAG_INIT;   // the first exception is thrown again in the caller
  pool().run(t - 1, [&] {
    nested() = true;
    try { for (size_t i; (i = next++) < n;) f(i); } catch (...) { next = n; if (!caught.test_and_set()) fault = std::current_exception(); }
    nested() = false;
  });
  if (fault) std::rethrow_exception(fault);
}

#ifdef LAPS   // prints the time since the last lap
inline void lap(const char* what) { static double last; timespec t; clock_gettime(CLOCK_MONOTONIC, &t); double s = t.tv_sec + 1e-9 * t.tv_nsec; fprintf(stderr, "%-12s %.3f\n", what, s - last); last = s; }
#else
inline void lap(const char*) {}
#endif
struct Refused : std::exception {};   // thrown by a verifier
#ifndef CHEAT   // a test may define its own need, and hooks for a cheating prover
#define CHEAT(...)
inline void need(bool c) { if (!c) throw Refused(); }
#endif

/// What prover and verifier share: the chain of states.
class Chain {
 protected:
  Digest st; Bytes buf; u32 ix = 0;
  void drain(size_t blocks) {
    for (size_t i = 0; i < blocks; i++) st = call(tagWord(1, 0, 0, 0, ix++), st, &buf[64 * i], 64);
    buf.erase(buf.begin(), buf.begin() + 64 * blocks);
  }
  void absorb(const u8* s, size_t n) { buf.insert(buf.end(), s, s + n); drain(buf.size() / 64); }
  void absorbRoot(const Digest& rt, int level, int lgN) {
    buf.resize((buf.size() + 63) / 64 * 64); drain(buf.size() / 64);
    u8 d[40]; u64 t = 5 + 16 * level + 256 * lgN; memcpy(d, rt.data(), 32); memcpy(d + 32, &t, 8);
    st = call(tagWord(9, 0, 0, 0, ix++), st, d, 40);
  }
  void roundCall(int bits, u64 nonce, u64* w) const {
    memset(w, 0, 128); w[0] = tagWord(2, 0, 0, bits, ix); memcpy(w + 1, st.data(), 32); std::copy(buf.begin(), buf.end(), (u8*)(w + 5)); w[11] = nonce;
  }
  /// The least nonce from c on, among count, whose ground bits vanish; -1 if none.
  long ground(int bits, u64 c, u64 count) const {
    u64 w[16], mask = (1ULL << bits) - 1; roundCall(bits, 0, w);
    Lanes m[16], o[7]; for (int i = 0; i < 16; i++) m[i] = Lanes{} + w[i];
    for (u64 j = 0; j < count; j += 8) {
      m[11] = Lanes{0, 1, 2, 3, 4, 5, 6, 7} + (c + j); blake2b<Lanes, 7, 12>(m, o);
      unsigned hit = _mm512_testn_epi64_mask((__m512i)o[6], _mm512_set1_epi64(mask));
      if (hit) { u64 k = j + __builtin_ctz(hit); return k < count ? c + k : -1; }
    }
    return -1;
  }
  /// The coins of a nonce, and the next state; false if one of the coins f0 .. f1 - 1 lies in GF(2^64).
  bool draw(int bits, u64 nonce, int n, int f0, int f1, Vec& coins, Digest& next) const {
    u64 w[16], o[8]; roundCall(bits, nonce, w); blake2b(w, o); memcpy(next.data(), o, 32);
    int blocks = (n + 6) / 4; coins.resize(4 * blocks + 32);
    if (n) coins[0] = F(o[4], o[5]);
    for (int j = 1; j < blocks; j += 8) {
      Lanes m[16], y[8]; for (int i = 0; i < 16; i++) m[i] = Lanes{} + w[i];
      m[0] |= ((Lanes{0, 1, 2, 3, 4, 5, 6, 7} + j) & 255) << 56; blake2b(m, y);
      for (int u = 0; u < 8; u++) for (int k = 0; k < 4; k++) coins[4 * (j + u) - 3 + k] = F(y[2 * k][u], y[2 * k + 1][u]);
    }
    coins.resize(n);
    for (int i = f0; i < f1; i++) if (frob64(coins[i]) == coins[i]) return false;
    return true;
  }
  void advance(const Digest& next) { st = next; ix++; buf.clear(); }
 public:
  alignas(8) const Digest sid;
  const bool coded;   // nonces by their quotients, or whole, in bits + 8 bits
  explicit Chain(const Digest& sid, bool coded = true) : st(sid), sid(sid), coded(coded) {}
  /// The digest of column q of a tree at this level (zero filled to blocks of 88 bytes), and of a node.
  Digest column(int level, u32 q, const u8* c, size_t nb) const {
    int n = (nb + 87) / 88; Digest h = sid;
    for (int i = 0; i < n; i++) h = call(tagWord(4 + 16 * level, n - 1 - i, i == 0, 0, q), h, c + 88 * i, std::min<size_t>(88, nb - 88 * i));
    return h;
  }
  Digest node(int level, int height, u32 x, const Digest& a, const Digest& b) const { return call3(5 + 16 * level, height, 0, x, sid, a, b); }
};

/// The prover's side. The caller builds trees and writes their openings with raw().
class Writer : public Chain {
  Bytes out; std::vector<bool> nonces;
 public:
  using Chain::Chain;
  /// Sends n words, less the last cut bytes, which must be zero.
  void send(const F* w, size_t n, size_t cut = 0) { CHEAT(w = cheat::message(w, n)); out.insert(out.end(), (const u8*)w, (const u8*)w + 16 * n - cut); absorb((const u8*)w, 16 * n); }
  void send(const Vec& w, size_t cut = 0) { send(w.data(), w.size(), cut); }
  void root(const Digest& rt, int level, int lgN) { out.insert(out.end(), rt.begin(), rt.end()); absorbRoot(rt, level, lgN); }
  void raw(const void* s, size_t n) { out.insert(out.end(), (const u8*)s, (const u8*)s + n); }
  Vec round(int bits, int n, int f0 = 0, int f1 = 0) {
    Vec coins; Digest next; u64 first = 0, end = 256ULL << bits; CHEAT(cheat::late(first, end));
    for (u64 c = first;;) {
      long j = -1;
      if (threads > 1 && bits >= 16) {   // blocks of nonces in parallel; the least hit wins
        u64 step = 4096; std::vector<long> hit(8 * threads);
        parallel(hit.size(), [&](size_t i) { hit[i] = ground(bits, c + i * step, step); });
        for (long h : hit) if (h >= 0) { j = u64(h) < end ? h : -1; break; }
        if (j < 0) { c += step * hit.size(); if (c >= end) throw std::runtime_error("no nonce"); continue; }
      } else if ((j = ground(bits, c, end - c)) < 0) throw std::runtime_error("no nonce");
      CHEAT(j = cheat::unground(j));
      if (!draw(bits, j, n, f0, f1, coins, next)) { c = j + 1; continue; }
      if (!coded) { for (int i = 0; i < bits + 8; i++) nonces.push_back((j >> i) & 1); advance(next); return coins; }
      nonces.insert(nonces.end(), j >> (bits - 1), true); nonces.push_back(false);
      for (int i = 0; i < bits - 7; i++) nonces.push_back((j >> (6 + i)) & 1);
      advance(next); return coins;
    }
  }
  Bytes finish() const {
    size_t n = (nonces.size() + 7) / 8; Bytes s(2 + n); s[0] = n; s[1] = n >> 8;
    for (size_t i = 0; i < nonces.size(); i++) s[2 + i / 8] |= nonces[i] << (i % 8);
    s.insert(s.end(), out.begin(), out.end()); return s;
  }
};

/// The verifier's side. Every fault throws Refused.
class Reader : public Chain {
  const u8 *s, *end, *nb; size_t bit = 0, bits; bool rooted = false; std::vector<Digest> roots;
  bool nextBit() { need(bit < bits); bool b = (nb[bit / 8] >> (bit % 8)) & 1; bit++; return b; }
  const u8* take(size_t n) { need(size_t(end - s) >= n); const u8* p = s; s += n; return p; }
 public:
  Reader(const Digest& sid, const u8* p, size_t n, bool coded = true) : Chain(sid, coded), s(p), end(p + n) { p = take(2); size_t k = p[0] | p[1] << 8; need(k); nb = take(k); bits = 8 * k; }
  Vec words(size_t n, size_t cut = 0) { Vec w(n); memcpy((void*)w.data(), take(16 * n - cut), 16 * n - cut); absorb((const u8*)w.data(), 16 * n); return w; }
  Vec round(int b, int n, int f0 = 0, int f1 = 0) {
    need(b < 32 && n < 1022 && buf.size() <= 48);
    if (!coded) {
      u64 c = 0; Vec coins; Digest next;
      for (int i = 0; i < b + 8; i++) c |= u64(nextBit()) << i;
      need(draw(b, c, n, f0, f1, coins, next)); need(ground(b, c, 1) >= 0);
      advance(next); rooted = false; return coins;
    }
    u64 high = 0, low = 0; while (nextBit()) high++;
    need(high <= 511);
    for (int i = 0; i < b - 7; i++) low |= u64(nextBit()) << i;
    u64 c = (high << (b - 1)) + 64 * low, stop = c + std::min<u64>(1ULL << (b - 1), 64); Vec coins; Digest next;
    for (;; c++) { long j = ground(b, c, stop - c); need(j >= 0); c = j; if (draw(b, c, n, f0, f1, coins, next)) break; }
    advance(next); rooted = false; return coins;
  }
  void root(int level, int lgN) { need(!rooted); Digest rt; memcpy(rt.data(), take(32), 32); absorbRoot(rt, level, lgN); roots.push_back(rt); rooted = true; }
  const u8* raw(size_t n) { return take(n); }
  const Digest& rootOf(size_t j) const { return roots.at(j); }
  const Digest& rootAt(size_t j) const { need(j < roots.size()); return roots[j]; }
  /// The columns qs, of nb bytes each, of tree j at this level and of width N.
  std::vector<const u8*> columns(size_t j, int level, size_t nb, u32 N, const std::vector<u32>& qs) {
    need(j < roots.size());
    std::vector<u32> x = qs; std::sort(x.begin(), x.end()); x.erase(std::unique(x.begin(), x.end()), x.end());
    std::vector<const u8*> c, r; std::vector<Digest> h;
    for (u32 q : x) { c.push_back(take(nb)); h.push_back(column(level, q, c.back(), nb)); }
    for (u32 q : qs) r.push_back(c[std::lower_bound(x.begin(), x.end(), q) - x.begin()]);
    u32 width = N;
    for (int ht = 1; ht <= lg(N); ht++, width = (width + 1) / 2) {
      size_t m = 0;
      for (size_t i = 0; i < x.size(); i++, m++) {
        Digest a = h[i], b{}; u32 p = x[i];
        if (p % 2 == 0 && i + 1 < x.size() && x[i + 1] == p + 1) b = h[++i];
        else { if ((p ^ 1) < width) memcpy(b.data(), take(32), 32); if (p % 2) std::swap(a, b); }
        x[m] = p / 2; h[m] = node(level, ht, p / 2, a, b);
      }
      x.resize(m); h.resize(m);
    }
    for (auto& d : h) need(d == roots[j]);
    return r;
  }
  /// The end: nothing is left over. It gives the last state, which the first stage records.
  std::array<u8, 40> finish() {
    need(s == end && buf.empty() && !rooted && bits - bit < 8);
    while (bit < bits) need(!nextBit());
    std::array<u8, 40> r; u64 k = ix ? ix - 1 : 0; memcpy(r.data(), st.data(), 32); memcpy(r.data() + 32, &k, 8); return r;
  }
};
}
