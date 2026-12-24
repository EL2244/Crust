// The byte format of a mergeable proof. Masked cells take 5 bits each. The response, y and the h_f
// are entropy-coded with rANS under discrete Gaussian models, in integer arithmetic.
#pragma once
#include "check.h"

// Scale s stands for a deviation of 2^(s/8). From s = 24 on, the low bits of a value are sent
// raw, so that the deviation of the rest lies in [4, 8). Values beyond 4.5 deviations escape.
struct Model {
  static constexpr int BITS = 14, REACH = 36, SYMBOLS_MAX = 2 * REACH + 2;
  int reach;  // symbols 0 .. 2 reach stand for -reach .. reach, and 2 reach + 1 is the escape
  uint16_t start[SYMBOLS_MAX + 1];
  u8 symbol[1 << BITS];
  // exp(-x / 2^32) as a multiple of 2^-60
  static u64 exp_neg(u64 x) {
    u64 r = (1ULL << 60) - (x << 8);
    for (int i = 0; i < 20; i++) r = (u128)r * r >> 60;
    return r;
  }
  // With raw low bits, symbol x covers [x, x + 1) and is weighed at its middle.
  Model(int s, bool middle) {
    static const u64 root[4] = {4294967296, 3611622603, 3037000500, 2553802834};  // 2^(32 - i/4)
    u64 inverse_variance = root[s % 4] >> s / 4;
    reach = 1;
    while (4 * (u64)(reach + 1) * (reach + 1) * inverse_variance <= 81ULL << 32) reach++;
    int n = 2 * reach + 2, most = 0, used = 0;
    u64 weight[SYMBOLS_MAX], total = 0;
    for (int i = 0; i < n - 1; i++) {
      i64 twice = 2 * (i - reach) + middle;
      total += weight[i] = exp_neg(twice * twice * inverse_variance / 8) >> 12;
    }
    weight[n - 1] = 0;
    int frequency[SYMBOLS_MAX];
    for (int i = 0; i < n; i++) {
      used += frequency[i] = std::max<u64>(1, (((u128)weight[i] << BITS) + total / 2) / total);
      if (weight[i] > weight[most]) most = i;
    }
    frequency[most] += (1 << BITS) - used;
    start[0] = 0;
    for (int i = 0; i < n; i++) {
      start[i + 1] = start[i] + frequency[i];
      memset(symbol + start[i], i, frequency[i]);
    }
  }
  static constexpr int SCALES = 224;  // so that a decoded value fits in 32 bits
  static int raw_bits(int s) { return s < 24 ? 0 : s / 8 - 2; }
  static const Model& of(int s) {
    static const std::vector<Model> all = [] {
      std::vector<Model> m;
      for (int i = 0; i < 32; i++) m.emplace_back(i < 24 ? i : i - 8, i >= 24);
      return m;
    }();
    return all[s < 24 ? s : 24 + s % 8];
  }
};

struct BitWriter {
  Bytes out;
  u64 held = 0;
  int count = 0;
  void put(u64 x, int bits) {  // bits <= 32
    held |= x << count, count += bits;
    if (count >= 32) {
      out.resize(out.size() + 4);
      memcpy(out.data() + out.size() - 4, &held, 4);
      held >>= 32, count -= 32;
    }
  }
  void finish() {
    for (; count > 0; count -= 8, held >>= 8) out.push_back(held);
  }
};
struct Reader {
  const u8 *at, *end;
  bool ok = true;
  u64 held = 0;
  int count = 0;
  void bytes(void* out, size_t n) {
    if ((size_t)(end - at) < n)
      ok = false, memset(out, 0, n);
    else if (n)
      memcpy(out, at, n), at += n;
  }
  u64 bits(int n) {
    for (; count < n; count += 8) {
      if (at == end) return ok = false;
      held |= (u64)*at++ << count;
    }
    u64 x = held & ((1ULL << n) - 1);
    held >>= n, count -= n;
    return x;
  }
  void residues(u64* out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = 0, bytes(out + i, 5), ok &= out[i] < q;
  }
};

// The coded integers, and their groups with one scale each: the response by slice, y by
// coordinate and range of degrees, and the h_f without their constant terms.
constexpr int CODED = ROWS * DEG + 4 * OUTPUTS + 63 * BLOCKS, Y_RANGE = 59, GROUPS = N1 + 4 * 6 + BLOCKS;
constexpr int group_size(int g) {
  return g < N1 ? N2 * DEG : g >= N1 + 24 ? 63 : (g - N1) % 6 < 5 ? Y_RANGE : OUTPUTS - 5 * Y_RANGE;
}

inline void encode_integers(Bytes& out, const i32* x) {
  static thread_local std::vector<uint16_t> words(CODED + 16);
  u8 scale[GROUPS];
  BitWriter raw;
  raw.out.reserve(CODED);
  static thread_local u8 symbol[CODED];
  for (int g = 0, at = 0; g < GROUPS; at += group_size(g++)) {
    int n = group_size(g);
    // The scale follows the mean size of the values, of which the few largest may escape.
    u128 sum = 0, capped = 0;
    for (int i = at; i < at + n; i++) sum += std::abs(x[i]);
    for (int i = at; i < at + n; i++)
      capped += (u128)std::min<u64>(std::abs(x[i]), 6 * sum / n) * std::min<u64>(std::abs(x[i]), 6 * sum / n);
    scale[g] = std::min<int>(Model::SCALES - 1, lround(4 * log2(std::max(1.0, (double)capped / n))));
    const Model& m = Model::of(scale[g]);
    int k = Model::raw_bits(scale[g]);
    for (int i = at; i < at + n; i++) {
      i32 high = x[i] >> k;
      bool escape = std::abs(high) > m.reach;
      symbol[i] = escape ? 2 * m.reach + 1 : high + m.reach;
      raw.put(escape ? (u32)x[i] : x[i] & ((1u << k) - 1), escape ? 32 : k);
    }
  }
  raw.finish();
  // Four interleaved states, written backwards.
  u32 state[4] = {1 << 16, 1 << 16, 1 << 16, 1 << 16};
  uint16_t* w = words.data() + words.size();
  for (int g = GROUPS - 1, at = CODED; g >= 0; g--) {
    const Model& m = Model::of(scale[g]);
    for (int n = group_size(g); n; n--) {
      u32 &s = state[--at & 3], start = m.start[symbol[at]], frequency = m.start[symbol[at] + 1] - start;
      bool full = s >> (32 - Model::BITS) >= frequency;
      w[-1] = s, w -= full, s >>= 16 * full;
      s = (s / frequency << Model::BITS) + s % frequency + start;
    }
  }
  u32 count = words.data() + words.size() - w;
  auto append = [&](const void* p, size_t n) { out.insert(out.end(), (const u8*)p, (const u8*)p + n); };
  append(scale, GROUPS), append(state, 16), append(&count, 2), append(w, 2 * count);
  append(raw.out.data(), raw.out.size());
}
// Reads to the end of the input.
inline void decode_integers(Reader& in, i32* x) {
  u8 scale[GROUPS];
  u32 state[4], count = 0;
  in.bytes(scale, GROUPS), in.bytes(state, 16), in.bytes(&count, 2);
  std::vector<uint16_t> words(count + 1);
  in.bytes(words.data(), 2 * count);
  u32 used = 0;
  for (int g = 0, at = 0; g < GROUPS && in.ok; g++) {
    if (scale[g] >= Model::SCALES) return void(in.ok = false);
    const Model& m = Model::of(scale[g]);
    int k = Model::raw_bits(scale[g]);
    for (int n = group_size(g); n; n--, at++) {
      u32 &s = state[at & 3], slot = s & ((1 << Model::BITS) - 1), symbol = m.symbol[slot];
      s = (m.start[symbol + 1] - m.start[symbol]) * (s >> Model::BITS) + slot - m.start[symbol];
      bool low = s < 1 << 16 && used < count;
      s = low ? s << 16 | words[used] : s, used += low;
      x[at] = (int)symbol > 2 * m.reach ? (i32)in.bits(32)
                                        : (((i32)symbol - m.reach) * (1 << k)) | (i32)in.bits(k);
    }
  }
  for (u32 s : state) in.ok &= s == 1 << 16;
  in.ok &= used == count && in.at == in.end && in.held == 0;
}

inline u32 read_nonce(const Row& r) { return r.c[0] | r.c[1] << 4 | r.c[2] << 8 | r.c[3] << 12; }

// For a body whose cells are the prover's canonical digits.
inline void encode_body(Bytes& out, const Body& o) {
  size_t at = out.size();
  out.resize(at + 85 * 640 + 3);
  for (int v = 0; v < VALUES; v++) {
    if (!LAYOUT.value[v].masked) continue;
    u64 t[DEG] = {};
    for (int i = 0; i < PLANES; i++)
      for (int u = 0; u < DEG; u++) t[u] |= (u64)(o.planes(v)[i].c[u] + 16) << 5 * i;
    for (int u = 0; u < DEG; u++, at += 5) memcpy(out.data() + at, t + u, 8);
  }
  out.resize(at);
  static thread_local i32 x[CODED];
  i32 *y = x + ROWS * DEG, *h = y + 4 * OUTPUTS;
  memcpy(x, o.z, sizeof o.z);
  i64 value[DEG], co[32][4];
  for (int m = 0; m < Y_ELEMS; m++) {
    o.integers(value, AT_Y + m);
    unpack_coordinates<i64>(co, value, iplus, iminus);
    for (int e = 0; e < 32 && 32 * m + e < OUTPUTS; e++)
      for (int c = 0; c < 4; c++) y[OUTPUTS * c + 32 * m + e] = co[e][c];
  }
  for (int f = 0; f < BLOCKS; f++) {
    o.integers(value, AT_H + f);
    out.insert(out.end(), (u8*)value, (u8*)value + 3);
    std::copy(value + 1, value + 64, h + 63 * f);
  }
  for (int v : {AT_NONCE1, AT_NONCE4})
    out.push_back(read_nonce(*o.planes(v))), out.push_back(read_nonce(*o.planes(v)) >> 8);
  encode_integers(out, x);
}

inline bool decode_body(Reader& in, Body& o) {
  auto planes = [&](int v) { return o.cell + LAYOUT.value[v].cell; };
  if (in.end - in.at < 85 * 640 + 3) return false;
  for (int v = 0; v < VALUES; v++) {
    if (!LAYOUT.value[v].masked) continue;
    u64 t[DEG];
    Query::unpack40(t, in.at, DEG), in.at += 640;
    for (int i = 0; i < PLANES; i++)
      for (int u = 0; u < DEG; u++) planes(v)[i].c[u] = (i16)(t[u] >> 5 * i & 31) - 16;
  }
  u32 constant[BLOCKS] = {}, nonce[2] = {};
  for (auto& c : constant) in.bytes(&c, 3);
  for (auto& n : nonce) in.bytes(&n, 2);
  write_nonce(*planes(AT_NONCE1), nonce[0]), write_nonce(*planes(AT_NONCE4), nonce[1]);
  static thread_local i32 x[CODED];
  decode_integers(in, x);
  if (!in.ok) return false;
  const i32 *y = x + ROWS * DEG, *h = y + 4 * OUTPUTS;
  memcpy(o.z, x, sizeof o.z);
  for (int m = 0; m < Y_ELEMS; m++) {
    i64 value[DEG], co[32][4] = {};
    for (int e = 0; e < 32 && 32 * m + e < OUTPUTS; e++)
      for (int c = 0; c < 4; c++) co[e][c] = y[OUTPUTS * c + 32 * m + e];
    pack_coordinates<i64>(value, co, iplus, iminus);
    for (i64 c : value)
      if (std::abs(c) >> 29) return false;  // the top plane has 16 bits
    write_planes(planes(AT_Y + m), 4, value);
  }
  for (int f = 0; f < BLOCKS; f++) {
    i64 value[DEG] = {constant[f]};
    for (int u = 1; u < 64; u++) value[u] = h[63 * f + u - 1], value[DEG - u] = -value[u];
    write_planes(planes(AT_H + f), 5, value);
  }
  return true;
}

// A proof is its records, the digests of the top node, and the body.
inline Bytes encode(const Proof& p) {
  Writer w;
  u32 count = p.records.size();
  w.bytes(&count, 4);
  for (const Record& r : p.records) {
    w.residues(r.x.image.c, DEG), w.bytes(&r.x.ones, 2), w.bytes(&r.retry, 1);
    for (auto& s : r.slot) {
      w.bytes(&s.kind, 1);
      if (s.kind == Record::CUT) s.token->write(w);
      if (s.kind != Record::EXPANDED) continue;
      w.bytes(&s.index, 4), w.residues(s.d[0].c[0], 4 * 8 * RANK2);
      if (SYMBOLS) w.residues(s.symbol.c, DEG);
    }
  }
  w.residues(p.d[0].c[0], 4 * 8 * RANK2);
  u32 length = w.out.size();
  w.finish();
  Bytes out((u8*)&length, (u8*)&length + 4);
  out.insert(out.end(), w.out.begin(), w.out.end());
  encode_body(out, p.body);
  return out;
}
inline bool decode(Proof& p, const Bytes& bytes) {
  Reader all{bytes.data(), bytes.data() + bytes.size()};
  u32 length = 0, count = 0;
  all.bytes(&length, 4);
  if (!all.ok || (size_t)(all.end - all.at) < length) return false;
  Reader in{all.at, all.at + length};
  all.at += length;
  // The residues of 2^40 or more, by position.
  uint16_t large_count = 0;
  all.bytes(&large_count, 2);
  std::vector<u32> large(large_count);
  all.bytes(large.data(), 4 * large_count);
  size_t next = 0;
  const u8* origin = in.at;
  auto residues = [&](u64* out, size_t n) {
    u32 first = in.at - origin;
    in.residues(out, n);
    for (; next < large.size() && large[next] < first + 5 * n; next++) {
      u32 offset = large[next] - first;
      if (large[next] < first || offset % 5 || out[offset / 5] >> 40) return void(in.ok = false);
      in.ok &= (out[offset / 5] += 1ULL << 40) < q;
    }
  };
  in.bytes(&count, 4);
  if (count > length / 645) return false;  // the least size of a record
  p.records.assign(count, Record{});
  for (Record& r : p.records) {
    residues(r.x.image.c, DEG), in.bytes(&r.x.ones, 2), in.bytes(&r.retry, 1);
    for (auto& s : r.slot) {
      in.bytes(&s.kind, 1);
      if (s.kind == Record::EXPANDED) {
        in.bytes(&s.index, 4), residues(s.d[0].c[0], 4 * 8 * RANK2);
        if (SYMBOLS) residues(s.symbol.c, DEG);
      } else if (s.kind == Record::CUT) {
        Token& t = *(s.token = std::make_shared<Token>());
        in.bytes(t.state, 32), residues(t.d[0].c[0], 4 * 8 * RANK2), residues(t.pub.lambda[0].c, COLS * DEG);
        for (auto& x : t.pub.omega) {
          u64 half[64];
          residues(half, 64), x = fixed_poly(half);
        }
        residues(t.pub.kappa0.c, 4), residues(t.pub.kappa_ct, 4);
        in.bytes(&t.pub.base, 1), in.bytes(&t.height, 4), in.bytes(&t.size, 8);
        if (SYMBOLS) residues(t.symbol.c, DEG);
      } else if (s.kind != Record::BASE_SLOT) {
        return false;
      }
    }
    if (!in.ok) return false;
  }
  residues(p.d[0].c[0], 4 * 8 * RANK2);
  return in.ok && all.ok && in.at == in.end && next == large.size() && decode_body(all, p.body);
}
