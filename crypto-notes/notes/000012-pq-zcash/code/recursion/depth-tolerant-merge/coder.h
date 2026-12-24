// Byte strings, bit packing, and an rANS coder for Gaussian integers.
#pragma once
#include "base.h"
typedef vector<u8> Bytes;
struct Writer {
  Bytes b;
  U acc = 0;
  int n = 0;
  void bits(u64 v, int k) {
    acc |= (U)v << n, n += k;
    for (; n >= 8; n -= 8, acc >>= 8) b.push_back((u8)acc);
  }
  void flush() {
    if (n) bits(0, 8 - n);
  }
  void bytes(const void* p, size_t k) {
    flush();
    b.insert(b.end(), (const u8*)p, (const u8*)p + k);
  }
  void field(u64 v) { bits(v, 48); }
  void ext(const K& x) {
    for (u64 v : x.a) field(v);
  }
};
struct Reader {
  const u8 *p, *end;
  U acc = 0;
  int n = 0;
  bool ok = true;
  Reader(const u8* a, size_t len) : p(a), end(a + len) {}
  u64 bits(int k) {
    for (; n < k; n += 8) {
      if (p == end) {
        ok = false;
        return 0;
      }
      acc |= (U)*p++ << n;
    }
    u64 v = (u64)acc & ((1ULL << k) - 1);
    acc >>= k, n -= k;
    return v;
  }
  // padding bits are zero
  void flush() {
    if (acc) ok = false;
    n = 0, acc = 0;
  }
  void bytes(void* o, size_t k) {
    flush();
    if ((size_t)(end - p) < k) {
      ok = false;
      memset(o, 0, k);
      return;
    }
    memcpy(o, p, k), p += k;
  }
  u64 field() {
    u64 v = bits(48);
    if (v >= q) ok = false;
    return ok ? v : 0;
  }
  K ext() {
    u64 a = field(), b = field(), c = field();
    return K(a, b, c);
  }
  bool done() {
    flush();
    return ok && p == end;
  }
};

// A value x is split as x = hi * 2^shift + lo. The low bits are written plainly, and hi in
// [-128, 128) is coded by a table for the width sigma = 2^(code / 16).
struct GaussCode {
  static const int SCALE = 16, SYM = 256;
  int shift = 0;
  u32 freq[SYM], cum[SYM + 1];
  u8 slot[1 << SCALE];
  explicit GaussCode(int code) {
    shift = std::max(0, code / 16 - 3);
    // weights by integer arithmetic alone, so that every machine builds the same table
    static const u32 root[16] = {65536, 68438, 71468,  74632,  77936,  81386,  84990,  88752,
                                 92682, 96785, 101070, 105545, 110218, 115098, 120194, 125515};
    U s = (U)root[code % 16] << (code / 16 - shift), s2 = s * s;  // (sigma / 2^shift)^2 * 2^32
    u64 w[SYM], sum = 0;
    for (int k = 0; k < SYM; k++) {
      i64 mid = 2 * (k - 128) + (shift ? 1 : 0);  // twice the bucket's center
      U t = ((U)(mid * mid) << 61) / s2;          // exponent * 2^32
      U e = 1ULL << 32, x = t >> 10;              // (1 - t/1024)^1024
      e = x >= e ? 0 : e - x;
      for (int i = 0; i < 10; i++) e = e * e >> 32;
      sum += w[k] = (u64)e;
    }
    u32 total = 0;
    for (int k = 0; k < SYM; k++) total += freq[k] = 1 + (U)w[k] * ((1 << SCALE) - SYM) / sum;
    freq[128] += (1 << SCALE) - total;
    cum[0] = 0;
    for (int k = 0; k < SYM; k++) {
      cum[k + 1] = cum[k] + freq[k];
      memset(slot + cum[k], k, freq[k]);
    }
  }
  static const GaussCode& get(int code) {
    static std::map<int, std::unique_ptr<GaussCode>> all;
    auto& p = all[code];
    if (!p) p.reset(new GaussCode(code));
    return *p;
  }
  template <class T> static int best(const T* x, size_t n) {
    double s = 0;
    for (size_t i = 0; i < n; i++) s += (double)x[i] * x[i];
    return std::max(16, (int)lround(8 * log2(s / n + 1)));
  }
};
// Range ANS (Duda, arXiv 1311.2540), streamed. m = 2^K, symbol s owns [c, c+f) of [0, m).
// State x in I = [l, b*l), l = 2^31, b = 2^32. m divides l, so the encoder's and
// decoder's digit moves mirror each other. The decoder reads digits last-out first.
template <int K> struct Ans {
  static_assert(12 <= K && K <= 24, "m must divide l");
  static constexpr u64 L = u64(1) << 31;  // l
  u64 state = L;

  // C(s,x) = m*floor(x/f) + (x mod f) + c. It is in I iff x is in [f*l/m, f*b*l/m).
  // f*b*l/m <= 2^63. One digit suffices: x/b < l <= f*b*l/m.
  template <class Out> void put(u32 c, u32 f, Out out) {
    if (state >= u64(f) << (63 - K)) { out(u32(state)); state >>= 32; }
    u64 q = state / f;
    state = (q << K) + (state - q * f) + c;
  }

  // x mod m; the symbol is the s with c <= slot < c+f.
  u32 slot() const { return u32(state) & ((u32(1) << K) - 1); }

  // D(x) = f*floor(x/m) + (x mod m) - c. True iff the new x < l.
  bool take(u32 c, u32 f) {
    state = f * (state >> K) + (slot() - c);
    return state < L;
  }

  // x = b*x + digit. One digit suffices: 1 <= x < l gives b <= b*x + digit < b*l.
  void feed(u32 digit) { state = state << 32 | digit; }
};
typedef Ans<GaussCode::SCALE> Coder;
// One section: the width's code, the low bits, the length of the rANS stream, the stream.
template <class T> static bool put_gauss(Writer& w, const T* x, size_t n) {
  int code = GaussCode::best(x, n);
  const GaussCode& g = GaussCode::get(code);
  w.bits(code, 10);
  vector<u32> out;
  Coder st[2];
  for (size_t i = n; i--;) {
    i64 hi = ((i64)x[i] >> g.shift) + 128;
    if (hi < 0 || hi > 255) return false;
    st[i & 1].put(g.cum[hi], g.freq[hi], [&](u32 digit) { out.push_back(digit); });
  }
  for (size_t i = 0; i < n && g.shift; i++) w.bits((u64)x[i] & ((1ULL << g.shift) - 1), g.shift);
  w.bits(out.size(), 18);
  std::reverse(out.begin(), out.end());
  w.bytes(st, 16);
  w.bytes(out.data(), 4 * out.size());
  return true;
}
template <class T> static void get_gauss(Reader& r, T* x, size_t n) {
  int code = r.bits(10);
  if (code < 16 || code > 16 * 30) r.ok = false;
  if (!r.ok) return;
  const GaussCode& g = GaussCode::get(code);
  for (size_t i = 0; i < n; i++) x[i] = g.shift ? r.bits(g.shift) : 0;
  size_t len = r.bits(18);
  Coder st[2];
  r.bytes(st, 16);
  if (!r.ok || (size_t)(r.end - r.p) < 4 * len || st[0].state >> 63 || st[1].state >> 63) {
    r.ok = false;
    return;
  }
  const u8 *p = r.p, *end = p + 4 * len;
  for (size_t i = 0; i < n; i++) {
    Coder& s = st[i & 1];
    u32 hi = g.slot[s.slot()];
    if (s.take(g.cum[hi], g.freq[hi])) {
      if (p == end) {
        r.ok = false;
        return;
      }
      u32 v;
      memcpy(&v, p, 4), p += 4;
      s.feed(v);
    }
    x[i] += ((i64)hi - 128) * (1LL << g.shift);
  }
  if (p != end || st[0].state != Coder::L || st[1].state != Coder::L) r.ok = false;
  r.p = end;
}
