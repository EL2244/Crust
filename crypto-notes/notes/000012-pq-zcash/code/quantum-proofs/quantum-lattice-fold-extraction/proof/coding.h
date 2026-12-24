// Bit packing, and a range coder (rANS) for integers with a Gaussian law of known width.
#pragma once
#include <cmath>
#include "hash.h"

namespace fold {

struct BitWriter {
  Bytes out;
  u128 acc = 0;
  int held = 0;
  void put(u64 x, int bits) {
    acc |= (u128)x << held, held += bits;
    for (; held >= 8; held -= 8, acc >>= 8) out.push_back((uint8_t)acc);
  }
  void put(const K &a) {
    for (u64 x : a.c) put(x, 36);
  }
  Bytes &finish() {
    if (held) put(0, 8 - held);
    return out;
  }
};

// Reading past the end, or a residue that is not canonical, clears ok.
struct BitReader {
  const uint8_t *p, *end;
  u128 acc = 0;
  int held = 0;
  bool ok = true;
  BitReader(const uint8_t *p, size_t n) : p(p), end(p + n) {}
  u64 get(int bits) {
    for (; held < bits; held += 8) {
      if (p == end) return ok = false;
      acc |= (u128)*p++ << held;
    }
    u64 x = (u64)acc & ((1ULL << bits) - 1);
    acc >>= bits, held -= bits;
    return x;
  }
  u64 residue() {
    u64 x = get(36);
    return x < P ? x : (ok = false);
  }
  K element() {
    K a;
    for (u64 &x : a.c) x = residue();
    return a;
  }
  void align() { ok &= acc == 0, held = 0; }
};

// A value is sent as its low bits, in the clear, and a symbol for the rest. The symbols cover
// 14 standard deviations on each side, and can_code tells whether a value lies among them.
class GaussianCode {
  static constexpr int SCALE = 16;
  int low, half;
  std::vector<uint32_t> start, symbol_at;

 public:
  GaussianCode() = default;
  explicit GaussianCode(double sigma) {
    low = std::max(0, (int)std::floor(std::log2(sigma)) - 2);
    double step = std::ldexp(1, low);
    half = (int)std::ceil(14 * sigma / step);
    std::vector<uint32_t> freq(2 * half);
    uint32_t total = 0;
    for (int s = 0; s < 2 * half; s++) {
      double a = ((s - half) * step - .5) / (sigma * M_SQRT2), b = a + step / (sigma * M_SQRT2);
      double mass = (std::erf(b) - std::erf(a)) / 2;
      total += freq[s] = 1 + (uint32_t)(mass * ((1 << SCALE) - 2 * half));
    }
    freq[half] += (1 << SCALE) - total;
    start.assign(1, 0);
    for (int s = 0; s < 2 * half; s++) {
      start.push_back(start[s] + freq[s]);
      symbol_at.insert(symbol_at.end(), freq[s], s);
    }
  }
  bool can_code(i64 x) const { return (x >> low) >= -half && (x >> low) < half; }

  // Other strings that decode to the same values, which tests write and read refuses.
  enum Form { CANONICAL, OTHER_START, WRONG_COUNT, WORD_SHED, WORD_KEPT };
  // The count of the coder's 16-bit words, its final state, the words, and then the low bits. Returns false if x has no string of the given form.
  bool write(BitWriter &w, const i64 *x, size_t n, Form form = CANONICAL) const {
    std::vector<uint16_t> words;
    u64 state = (1ULL << 31) + (form == OTHER_START);
    for (size_t i = n; i--;) {
      int s = (x[i] >> low) + half;
      u64 f = start[s + 1] - start[s];
      bool shed = state >= f << (47 - SCALE);
      if (!i && form >= WORD_SHED) {
        if (shed == (form == WORD_SHED) || state >= f << (48 - SCALE)) return false;
        shed = !shed;
      }
      if (shed) words.push_back(state & 0xffff), state >>= 16;
      state = (state / f << SCALE) + state % f + start[s];
    }
    w.put(words.size() + (form == WRONG_COUNT), 16), w.put(state, 48);
    for (size_t i = words.size(); i--;) w.put(words[i], 16);
    for (size_t i = 0; low && i < n; i++) w.put(x[i] & ((1LL << low) - 1), low);
    return true;
  }
  void read(BitReader &r, i64 *x, size_t n) const {
    u64 words = r.get(16), state = r.get(48);
    r.ok &= state >> 47 == 0 && state >> 31 != 0;
    for (size_t i = 0; i < n && r.ok; i++) {
      u64 slot = state & ((1 << SCALE) - 1);
      int s = symbol_at[slot];
      state = (start[s + 1] - start[s]) * (state >> SCALE) + slot - start[s];
      if (state < 1ULL << 31) state = state << 16 | r.get(16), words--;
      x[i] = (i64)(s - half) * (1LL << low);
    }
    r.ok &= words == 0 && state == 1ULL << 31;
    for (size_t i = 0; low && i < n; i++) x[i] += r.get(low);
  }
};

}  // namespace fold
