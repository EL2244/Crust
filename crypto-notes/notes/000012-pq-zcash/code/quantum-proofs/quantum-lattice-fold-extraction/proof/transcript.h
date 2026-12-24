// Digests (Lemma 9), the oracle G, work bits and the challenges of the last round.
#pragma once
#include <cmath>
#include "coding.h"
#include "ring.h"

namespace fold {

constexpr int NONCE = 48;         // bytes
constexpr int LEVEL2_BITS = 26000;  // the input of the second digest level

struct DigestShape {
  int rank1, rank2;  // ranks of the two levels
  int rate, bytes;   // rate and output of the sponge h
};

// Reads a string as digits of the given width, 64 to a ring element.
inline Polys digits(const Bytes &m, int width) {
  size_t n = (8 * m.size() + width - 1) / width;
  Polys out((n + D - 1) / D, Poly{});
  Bytes padded = m;
  padded.resize(m.size() + 8);
  for (size_t i = 0; i < n; i++) {
    u64 x;
    memcpy(&x, &padded[i * width / 8], 8);
    out[i / D][i % D] = x >> (i * width % 8) & ((1 << width) - 1);
  }
  return out;
}
inline Bytes pack(const Polys &x) {
  BitWriter w;
  for (const Poly &a : x)
    for (i64 c : a) w.put(c, 36);
  return w.finish();
}

// The keyed maps that shorten the message of round r to pi_r. A short message skips the first.
class Shortener {
  Matrix first[4], second;

 public:
  Shortener() = default;
  Shortener(const Bytes &id, const DigestShape &s, const size_t message_bytes[4])
      : second(s.rank2, (LEVEL2_BITS + D - 1) / D, key_stream(id, "second level")) {
    for (int r = 0; r < 4; r++)
      if (8 * message_bytes[r] > LEVEL2_BITS)
        first[r] = Matrix(s.rank1, (8 * message_bytes[r] + 6 * D - 1) / (6 * D),
                          key_stream(id, "first level " + std::to_string(r + 1)));
  }
  size_t bytes() const { return first[0].bytes() + first[1].bytes() + first[2].bytes() + first[3].bytes() + second.bytes(); }
  Bytes operator()(int round, const Bytes &m) const {
    const Matrix &f = first[round - 1];
    return pack(second.apply(Hat(digits(f.rows ? pack(f.apply(Hat(digits(m, 6)))) : m, 1))));
  }
};

// The value G(y): block j is SHA-512 of y and the four bytes of j. The work bits are the top of block 0.
struct OracleValue {
  Sha512 point;
  std::array<u64, 8> block(uint32_t j) const {
    Sha512 h = point;
    std::array<u64, 8> out;
    h.update(&j, 4), h.finish((uint8_t *)out.data());
    return out;
  }
  bool worked(int bits) const { return __builtin_bswap64(block(0)[0]) >> (63 - bits) >> 1 == 0; }
  // Elements of K from the blocks after the first. Each residue is 128 bits modulo p, so its bias is below 2^-92.
  std::vector<K> elements(int n) const {
    std::vector<K> out(n);
    for (int i = 0; i < n; i++) {
      auto b = block(1 + i);
      for (int j = 0; j < 4; j++) out[i].c[j] = reduce((u128)(b[2 * j] % P) << 64 | b[2 * j + 1]);
    }
    return out;
  }
};

// The statement and the digests so far. The point of round r is (r, x, d_1, ..., d_r).
struct Transcript {
  DigestShape shape;
  int work;
  Bytes statement, digests;
  u64 queries = 0;

  Sponge start(int round, const Bytes &pi) const {
    Sponge h(shape.rate);
    uint8_t r = round;
    h.absorb(&r, 1), h.absorb(pi);
    return h;
  }
  Sha512 prefix(int round) const {
    Sha512 g;
    uint8_t r = round;
    g.update(&r, 1), g.update(statement), g.update(digests.data(), (round - 1) * shape.bytes);
    return g;
  }
  // Sets d_r and returns G at the point of round r.
  OracleValue close(int round, const Bytes &pi, const uint8_t *nonce) {
    Sponge h = start(round, pi);
    h.absorb(nonce, NONCE), h.pad();
    digests.resize(round * shape.bytes);
    h.squeeze(&digests[(round - 1) * shape.bytes], shape.bytes);
    OracleValue v{prefix(round)};
    v.point.update(&digests[(round - 1) * shape.bytes], shape.bytes);
    return v;
  }
  // Draws nonces, eight at a time, until one gives zero work bits. It takes the first in the order drawn.
  OracleValue grind(int round, const Bytes &pi, Stream &random, uint8_t *nonce) {
    Sponge h = start(round, pi), padded = h;
    Sha512 g = prefix(round);
    int at = h.at, held = g.len % 128;
    if (at + NONCE >= shape.rate) abort();  // the nonce fits in the last block for our shapes
    uint8_t none[NONCE] = {0};
    padded.absorb(none, NONCE), padded.pad();
    Bytes tail(g.buf, g.buf + held);
    tail.resize(held + shape.bytes + 4);
    append(tail, Sha512::padding(g.len + shape.bytes + 4));
    for (;;) {
      alignas(64) uint8_t nonces[8][64];
      W8 s[25], state[8], words[48];
      for (int l = 0; l < 8; l++) {
        _mm512_store_si512(nonces[l], random.vector());
        Sponge one = padded;
        for (int i = 0; i < NONCE; i++) ((uint8_t *)one.s)[at + i] ^= nonces[l][i];
        for (int i = 0; i < 25; i++) s[i][l] = one.s[i];
      }
      keccak_f(s);
      for (int l = 0; l < 8; l++) {
        u64 d[11];
        for (int i = 0; i < 11; i++) d[i] = s[i][l];
        memcpy(&tail[held], d, shape.bytes);
        for (size_t i = 0; i < tail.size() / 8; i++) words[i][l] = __builtin_bswap64(((u64 *)tail.data())[i]);
      }
      for (int i = 0; i < 8; i++) state[i] = g.h[i] - W8{};
      for (size_t b = 0; b < tail.size() / 128; b++) sha512_compress(state, words + 16 * b);
      for (int l = 0; l < 8; l++) {
        queries++;
        if (state[0][l] >> (63 - work) >> 1 == 0) {
          memcpy(nonce, nonces[l], NONCE);
          return close(round, pi, nonce);
        }
      }
    }
  }
};

// A challenge has 32 coefficients +-1 and 14 coefficients +-2, and operator norm at most 17.
struct ChallengeShape {
  int ones = 32, twos = 14, norm = 17, tries = 32;
  int weight() const { return ones + 4 * twos; }
};

// |c(zeta)|^2 <= norm^2 at every root, tested in integers: the autocorrelation of c is summed against
// cosines rounded to 40 bits, and the threshold leaves room for that rounding.
inline bool small_norm(const Poly &c, int norm) {
  static const auto cosine = [] {
    std::array<i64, 2 * D> t;
    for (int i = 0; i < 2 * D; i++) t[i] = std::llround(std::ldexp(std::cos(M_PI * i / D), 40));
    return t;
  }();
  i64 a[D];
  for (int s = 0; s < D; s++) {
    a[s] = 0;
    for (int i = 0; i + s < D; i++) a[s] += c[i] * c[i + s];
  }
  for (int j = 1; j < D; j += 2) {
    i64 sum = a[0] << 40;
    for (int s = 1; s < D; s++) sum += 2 * a[s] * cosine[j * s % (2 * D)];
    if (sum > ((i64)norm * norm << 40) - (1 << 16)) return false;
  }
  return true;
}

// A candidate from 512 bits: 64 give the signs, and 448 are read in a mixed radix to shuffle the positions.
inline Poly candidate(std::array<u64, 8> b, const ChallengeShape &s) {
  Poly c{};
  int place[D];
  for (int i = 0; i < D; i++) place[i] = i;
  for (int i = 0; i < s.ones + s.twos; i++) {
    u128 rest = 0;
    for (int j = 7; j >= 1; j--) rest = rest << 64 | b[j], b[j] = rest / (D - i), rest %= D - i;
    std::swap(place[i], place[i + (int)rest]);
    c[place[i]] = (i < s.ones ? 1 : 2) * (b[0] >> i & 1 ? -1 : 1);
  }
  return c;
}

// The seed of column i is its own run of blocks. The map ch takes the first candidate that passes.
inline bool challenges(const OracleValue &v, int k, const ChallengeShape &s, Polys &c) {
  c.resize(k);
  for (int i = 0; i < k; i++) {
    int t = 0;
    while (t < s.tries && !small_norm(c[i] = candidate(v.block(1 + i * s.tries + t), s), s.norm)) t++;
    if (t == s.tries) return false;
  }
  return true;
}

}  // namespace fold
