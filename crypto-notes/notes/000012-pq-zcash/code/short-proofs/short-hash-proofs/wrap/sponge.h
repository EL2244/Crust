// sponge.h: the oracle of Wrap. Every call is SHAKE128 on one block of 167 bytes: 20 lanes and a tag.
//   tag = i + 2^32 kind + 2^38 slice + 2^40 j, and the byte 0x9f above it is SHAKE's suffix and padding
// A step hashes the state (lanes 0 to 3) and 16 lanes of message, with j its number and i a nonce. It returns the new
// state, eight challenges (lanes 4 to 19) and the ground bits (lane 20).
#pragma once
#include <functional>
#include "front.h"

namespace wrap {
enum Kind { STEP = 1, LEAF, NODE, SAMPLES, WEIGHTS, GAMMA, FORMAT };
enum { TAG = 20, MESSAGE = 16, LAG = 7, WINDOW = 6 };
static inline u64 tag(int slice, int kind, u64 j, u32 i) { return i | u64(kind | slice << 6) << 32 | j << 40 | u64(0x9f) << 56; }
static inline int ground_bits(int mark) { return 4 + ceil_log2(mark); }
static inline int calls_for(int lanes) { return lanes ? (lanes + MESSAGE - 1) / MESSAGE : 1; }
static inline int leaf_calls(int lanes) { return lanes <= 20 ? 1 : 1 + calls_for(lanes - 20); }
static inline void digest(int slice, const vector<u64> &w, u64 *o) {
  u64 s[25] = {};
  for (size_t i = 0; i <= w.size(); i += MESSAGE) {
    memset(s + 4, 0, 168);
    for (size_t j = 0; j < MESSAGE; j++) s[4 + j] = i + j < w.size() ? w[i + j] : i + j == w.size();
    s[TAG] = tag(slice, FORMAT, 0, i / MESSAGE), keccak(s);
  }
  memcpy(o, s, 32);
}

struct Bits {
  vector<u8> b;
  size_t n = 0, at = 0;
  void put(u64 v, int k) {
    for (int i = 0; i < k; i++, n++) {
      if (n % 8 == 0) b.push_back(0);
      b[n / 8] |= (v >> i & 1) << n % 8;
    }
  }
  u64 get(int k) {
    if (at + k > n) throw Refuse("short proof");
    u64 v = 0;
    if (at % 8 == 0 && k % 8 == 0) return memcpy(&v, &b[at / 8], k / 8), at += k, v;
    for (int i = 0; i < k; i++, at++) v |= u64(b[at / 8] >> at % 8 & 1) << i;
    return v;
  }
};

// The wire is what travels: bytes from the front, and the nonces' bits at the end. The record holds every message and
// nonce in full, and is what the verifier's program reads.
struct Transcript : Channel {
  int slice, steps = 0;
  u64 out[25] = {};
  vector<u8> wire, record;
  size_t at = 0;
  Bits nonces;
  long element = 0, wrong_element = -1, unground = -1, round_number = 0; // the last three for tests
  double hashes = 0;
  Transcript(bool p, int slice) : slice(slice) { prover = p; }
  void io(void *p, size_t n) {
    if (prover) return void(wire.insert(wire.end(), (u8 *)p, (u8 *)p + n));
    if (at + n > wire.size()) throw Refuse("short proof");
    memcpy(p, &wire[at], n), at += n;
  }
  void keep(const void *p, size_t n) { record.insert(record.end(), (const u8 *)p, (const u8 *)p + n); }
  // least nonce in [from, to) whose call shows g zero bits, or -1
  long search(const u64 *in, int g, u64 from, u64 to) {
    u64 best = to, next = from;
#pragma omp parallel if (g > 12 && to - from > 4096)
    for (u64 a; (a = __atomic_fetch_add(&next, 512, 0)) < __atomic_load_n(&best, 0);)
      for (u64 c = a; c < a + 512 && c < to; c += 8) {
        __m512i s[25];
        for (int i = 0; i < 25; i++) s[i] = _mm512_set1_epi64(in[i]);
        s[TAG] += _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7) + long(c);
        keccak8(s);
        if (int m = _mm512_testn_epi64_mask(s[TAG], _mm512_set1_epi64((u64(1) << g) - 1))) {
#pragma omp critical
          best = std::min(best, c + __builtin_ctz(m));
          break;
        }
      }
    hashes += best - from;
    return best < to ? long(best) : -1;
  }
  // Absorbs n bytes and then lag empty blocks. With g >= 0 the last call has a nonce and shows g zero bits. Nonces of
  // up to 8 bits are the least that pass and are not sent; of the others, all but the low WINDOW bits are sent.
  void step(const void *message, size_t n, int g, int lag = 0, std::function<bool(const u64 *)> good = nullptr) {
    int k = calls_for((n + 7) / 8) + lag;
    keep(message, n);
    for (int j = 0; j < k; j++) {
      u64 in[25] = {};
      memcpy(in, out, 32);
      if (size_t(128 * j) < n) memcpy(in + 4, (const u8 *)message + 128 * j, std::min<size_t>(128, n - 128 * j));
      in[TAG] = tag(slice, STEP, steps++, 0);
      if (j == k - 1 && g >= 0) {
        long nonce = -1, w = g > 8 ? 1 << WINDOW : 32 << g;
        bool skip = round_number++ == unground;
        for (long from = 0; prover; from = (nonce / w + 1) * w) {
          if ((nonce = search(in, g, from, u64(1) << 32)) < 0 || g <= 8 && nonce >= w) throw Refuse("no nonce");
          if (skip) nonce = !nonce, good = nullptr;
          memcpy(out, in, 200), out[TAG] += nonce, keccak(out);
          if (!good || good(out)) break;
        }
        if (g > 8 && prover) {
          for (long i = nonce >> g; i--;) nonces.put(1, 1);
          nonces.put(0, 1), nonces.put(nonce >> WINDOW, g - WINDOW);
        }
        if (!prover) {
          long from = 0;
          if (g > 8) {
            while (nonces.get(1))
              if ((from += 1l << g) >> 32) throw Refuse("nonce too large");
            from += nonces.get(g - WINDOW) << WINDOW;
          }
          if ((nonce = search(in, g, from, from + w)) < 0) throw Refuse("no nonce");
        }
        in[TAG] += nonce, keep(&nonce, 4);
      }
      memcpy(out, in, 200), keccak(out);
    }
  }
  K coin(int i) const { return K(out[5 + 2 * i]) << 64 | out[4 + 2 * i]; }
  vector<K> squeeze(int kind, int n) const { // ten elements from each call on the state
    vector<K> o((n + 79) / 80 * 80);
    for (int j = 0; 10 * j < n; j += 8) {
      __m512i s[25] = {};
      for (int i = 0; i < 4; i++) s[i] = _mm512_set1_epi64(out[i]);
      s[TAG] = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7) + long(tag(slice, kind, 0, j));
      keccak8(s);
      for (int i = 0; i < 80; i++) o[10 * j + i] = K(u64(s[i % 10 * 2 + 1][i / 10])) << 64 | u64(s[i % 10 * 2][i / 10]);
    }
    return o.resize(n), o;
  }
  vector<K> round(K *m, int n, int mark, int want) override {
    if (wrong_element >= element && wrong_element < element + n) m[wrong_element - element] ^= 1;
    element += n, io(m, 16 * n), step(m, 16 * n, ground_bits(mark));
    vector<K> o;
    for (int i = 0; i < want; i++) o.push_back(coin(i));
    return o;
  }
  vector<K> expand(int mark, int want) override { return step(nullptr, 0, ground_bits(mark), LAG - 1), squeeze(WEIGHTS, want); }
};
} // namespace wrap
