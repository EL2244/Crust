// Bit packing: fixed widths and Rice codes.
#pragma once
#include <algorithm>
#include "keccak.h"
struct Writer {
  Bytes out; u128 acc = 0; int n = 0;
  void put(u64 x, int bits) { acc |= u128(x) << n; n += bits; if (n >= 64) { u64 w = acc; size_t s = out.size(); out.resize(s + 8); memcpy(&out[s], &w, 8); acc >>= 64; n -= 64; } }
  void rice(i64 x, int k) {
    u64 z = x > 0 ? 2 * x - 1 : -2 * x, hi = z >> k;
    for (; hi >= 32; hi -= 32) put(0, 32);
    put(1ULL << hi, hi + 1); put(z & ((1ULL << k) - 1), k);
  }
  size_t bytes() const { return out.size() + (n + 7) / 8; }
  Bytes done() { for (; n > 0; n -= 8) out.push_back(u8(acc)), acc >>= 8; n = 0; return out; }
};
struct Reader {
  Bytes in; size_t size, pos = 0; bool bad = false;  // pos counts bits
  explicit Reader(const Bytes& b) : in(b.size() + 8), size(b.size()) { std::copy(b.begin(), b.end(), in.begin()); }
  u64 peek() const { u64 w; size_t at = pos >> 3; memcpy(&w, &in[at < size ? at : size], 8); return w >> (pos & 7); }
  u64 get(int bits) { u64 x = peek() & ((1ULL << bits) - 1); pos += bits; return x; }  // bits <= 56
  inline __attribute__((always_inline)) i64 rice(int k) {
    u64 hi = 0, w;
    while (!((w = peek()) & 0xffffffff)) { hi += 32; pos += 32; if (hi > 1 << 12) { bad = true; return 0; } }
    int t = __builtin_ctzll(w); hi += t; pos += t + 1;
    u64 z = hi << k | (t + 1 + k <= 56 ? w >> (t + 1) & ((1ULL << k) - 1) : peek() & ((1ULL << k) - 1)); pos += k;
    return z & 1 ? i64(z + 1) / 2 : -i64(z / 2);
  }
  bool exact() const { return !bad && (pos + 7) / 8 == size && peek() == 0; }
};
