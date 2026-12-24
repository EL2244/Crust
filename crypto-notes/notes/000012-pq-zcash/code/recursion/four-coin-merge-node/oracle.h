// The random oracle G, as BLAKE3 with extendable output, and the samplers for its answers.
#pragma once
#include <cmath>
#include <initializer_list>
#include <string>

#include "blake3.h"
#include "params.h"

using Bytes = std::vector<u8>;

// Every input starts with the name of the parameter set, a hash of everything that it fixes.
inline const u8* parameter_name() {
  static u8 name[32];
  static bool done = false;
  if (!done) {
    u64 fields[] = {q,           DEG,       WEIGHT,     OMEGA,   D1,         D2,       COLS,    N1,
                    N2,          PLANES,    BASE,       DIGIT,   SLACK,      RANK,     RANK1,   RANK2,
                    S0,          S1,        SA,         SB,      ST,         BETA2,    H_BOUND, ETA,
                    BETA_TIGHT2, FIRST_CAP, SECOND_CAP, LOW_CAP, HEIGHT_CAP, SIZE_CAP, SYMBOLS, 256};
    blake3_hasher h;
    blake3_hasher_init(&h);
    blake3_hasher_update(&h, "four-coin merge, layout of Section F", 36);
    blake3_hasher_update(&h, fields, sizeof fields);
    blake3_hasher_finalize(&h, name, 32);
    done = true;
  }
  return name;
}

// One query. Its answer is cut into regions of 2^32 bytes, which serve as independent blocks.
enum Type : u8 { KEY, HEADER, RHO0, RHO1, RHO2, RHO3, RHO4 };
struct Query {
  blake3_hasher h;
  Query(Type type, const void* data, size_t size) {
    blake3_hasher_init(&h);
    blake3_hasher_update(&h, parameter_name(), 32);
    blake3_hasher_update(&h, &type, 1);
    blake3_hasher_update(&h, data, size);
  }
  void read(u64 region, u64 offset, void* out, size_t size) const {
    blake3_hasher_finalize_seek(&h, (region << 32) + offset, (u8*)out, size);
  }
  // Residues from 5 bytes each.
  void residues(u64 region, u64* out, size_t count) const {
    static thread_local Bytes buffer;
    buffer.resize(5 * count + 64);
    read(region, 0, buffer.data(), 5 * count);
    unpack40(out, buffer.data(), count);
    if (q < 1ULL << 40)
      for (size_t i = 0; i < count; i++) out[i] %= q;
  }
  void polys(u64 region, Poly* out, int count) const { residues(region, out->c, DEG * count); }
  void scalars(u64 region, K* out, int count) const { residues(region, out->c, 4 * count); }
  // Elements of R_q that conjugation fixes.
  void fixed_polys(u64 region, Poly* out, int count) const;
  Row fold_challenge(u64 region) const;

  // Reads up to 3 bytes past the end.
  static void unpack40(u64* out, const u8* in, size_t count) {
    for (size_t i = 0; i < count; i++) {
      u64 x;
      memcpy(&x, in + 5 * i, 8);
      out[i] = x & ((1ULL << 40) - 1);
    }
  }
};

inline Poly fixed_poly(const u64* half) {
  Poly x;
  x.c[0] = half[0], x.c[64] = 0;
  for (int i = 1; i < 64; i++) x.c[i] = half[i], x.c[DEG - i] = neg(half[i]);
  return x;
}
inline void Query::fixed_polys(u64 region, Poly* out, int count) const {
  u64 half[64 * count];
  residues(region, half, 64 * count);
  for (int i = 0; i < count; i++) out[i] = fixed_poly(half + 64 * i);
}

// The test for operator norm at most 14, in integers. The table holds 2^25 times the 256th roots
// of unity, rounded, so a value at an embedding is off by at most 18 sqrt(2) < 26. The table
// depends only on i m modulo 256 and is odd under a half turn, so the set that passes is stable
// under negation and under the Galois group.
struct Embeddings {
  alignas(64) i32 re[DEG][64], im[DEG][64];
  Embeddings() {
    i32 quarter[65];
    for (int t = 0; t <= 64; t++) quarter[t] = llroundl(ldexpl(cosl(t * M_PIl / 128), 25));
    auto cosine = [&](int t) {
      t = (t % 256 + 256) % 256, t = t > 128 ? 256 - t : t;
      return t <= 64 ? quarter[t] : -quarter[128 - t];
    };
    for (int i = 0; i < DEG; i++)
      for (int m = 0; m < 64; m++)
        re[i][m] = cosine(i * (2 * m + 1)), im[i][m] = cosine(i * (2 * m + 1) - 64);
  }
  // The largest squared size of c at an embedding, times 2^50.
  i64 largest(const Row& c) const {
    i32 x[64] = {}, y[64] = {};
    for (int i = 0; i < DEG; i++) {
      if (c.c[i] > 0)
        for (int m = 0; m < 64; m++) x[m] += re[i][m], y[m] += im[i][m];
      if (c.c[i] < 0)
        for (int m = 0; m < 64; m++) x[m] -= re[i][m], y[m] -= im[i][m];
    }
    i64 best = 0;
    for (int m = 0; m < 64; m++) best = std::max(best, (i64)x[m] * x[m] + (i64)y[m] * y[m]);
    return best;
  }
  bool passes(const Row& c) const {
    constexpr i64 limit = ((i64)OMEGA << 25) - 26;
    return largest(c) <= limit * limit;
  }
};
inline const Embeddings EMBEDDINGS;

// A uniform element of C: each byte gives a position and a sign, and repeated positions are skipped.
inline Row Query::fold_challenge(u64 region) const {
  u8 buffer[128];
  Row c{};
  int weight = 0;
  for (u64 offset = 0;; offset += sizeof buffer) {
    read(region, offset, buffer, sizeof buffer);
    for (u8 b : buffer) {
      if (c.c[b & 127]) continue;
      c.c[b & 127] = b & 128 ? -1 : 1;
      if (++weight < WEIGHT) continue;
      if (EMBEDDINGS.passes(c)) return c;
      c = Row{}, weight = 0;
    }
  }
}

// One layer of the shortness test: COUNT polynomials of degree below D, signed as in Lemma 2.
// Polynomial i has BYTES bytes, with its bits first and its sign at position D.
template <int COUNT, int D>
struct Layer {
  static constexpr int BYTES = D / 8 + 1;
  u8 raw[COUNT + 1][BYTES];  // the last entry holds the signs of the powers of Z
  void draw(const Query& g, u64 region) { g.read(region, 0, raw, sizeof raw); }
  int bit(int i, int t) const { return raw[i][t / 8] >> t % 8 & 1; }
  int sign(int i) const { return 1 - 2 * bit(i, D); }
  int power_sign(int t) const { return 1 - 2 * bit(COUNT, t); }
  int coefficient(int i, int t) const { return sign(i) * power_sign(t) * bit(i, t); }
  // All polynomials at theta, from tables of the subset sums of four powers.
  void evaluate(K* out, const K* theta_power) const {
    K table[2 * BYTES][16];
    for (int g = 0; g < 2 * BYTES; g++)
      for (int b = 0; b < 4; b++) {
        int t = 4 * g + b;
        K w = t >= D ? K() : power_sign(t) > 0 ? theta_power[t] : -theta_power[t];
        for (int s = 0; s < 1 << b; s++) table[g][s + (1 << b)] = table[g][s] + w;
      }
    for (int i = 0; i < COUNT; i++) {
      K s;
      for (int g = 0; g < BYTES; g++)
        for (int a = 0; a < 4; a++)
          s.c[a] += table[2 * g][raw[i][g] & 15].c[a] + table[2 * g + 1][raw[i][g] >> 4].c[a];
      for (int a = 0; a < 4; a++) s.c[a] %= q;
      out[i] = sign(i) > 0 ? s : -s;
    }
  }
};

// Writes residues in 5 bytes each. The rare residues of 2^40 or more are listed at the end.
struct Writer {
  Bytes out;
  std::vector<u32> large;
  void bytes(const void* p, size_t n) { out.insert(out.end(), (const u8*)p, (const u8*)p + n); }
  void residues(const u64* x, size_t n) {
    size_t at = out.size();
    out.resize(at + 5 * n + 3);
    for (size_t i = 0; i < n; i++) {
      memcpy(out.data() + at + 5 * i, x + i, 8);
      if (x[i] >> 40) large.push_back(at + 5 * i);
    }
    out.resize(at + 5 * n);
  }
  void finish() {
    uint16_t n = large.size();
    bytes(&n, 2), bytes(large.data(), 4 * large.size());
    large.clear();
  }
};
