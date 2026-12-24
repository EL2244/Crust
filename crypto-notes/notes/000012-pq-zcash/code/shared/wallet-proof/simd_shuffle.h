// simd_shuffle.h: the back end of simd.h for processors with a byte shuffle and PCLMUL. A vector is kept in parts, each as wide as a
// register. A bit matrix is kept as two tables of 16 bytes, for the low and the high nibble, and a shuffle looks them up in registers.
using Lane = __m128i;
#ifdef __AVX2__
using Part = __m256i;
WALLET_INLINE Part lookup(Part table, Part index) { return _mm256_shuffle_epi8(table, index); }
WALLET_INLINE Part in_lanes(Lane a) { return _mm256_broadcastsi128_si256(a); }
WALLET_INLINE Part low_words(Part a, Part b) { return _mm256_unpacklo_epi64(a, b); }
WALLET_INLINE Part high_words(Part a, Part b) { return _mm256_unpackhi_epi64(a, b); }
WALLET_INLINE Part blend_words(Part a, Part b) { return _mm256_blend_epi32(a, b, 0xcc); }  // in each lane: low word of a, high word of b
WALLET_INLINE Part word_up(Part a) { return _mm256_slli_si256(a, 8); }
WALLET_INLINE Part word_down(Part a) { return _mm256_srli_si256(a, 8); }
WALLET_INLINE Lane add_lanes(Part a) { return _mm256_castsi256_si128(a) ^ _mm256_extracti128_si256(a, 1); }
template <int s>
WALLET_INLINE Part clmul(Part a, Part b) {
  return _mm256_set_m128i(_mm_clmulepi64_si128(_mm256_extracti128_si256(a, 1), _mm256_extracti128_si256(b, 1), s),
                          _mm_clmulepi64_si128(_mm256_castsi256_si128(a), _mm256_castsi256_si128(b), s));
}
#else
using Part = __m128i;
WALLET_INLINE Part lookup(Part table, Part index) { return _mm_shuffle_epi8(table, index); }
WALLET_INLINE Part in_lanes(Lane a) { return a; }
WALLET_INLINE Part low_words(Part a, Part b) { return _mm_unpacklo_epi64(a, b); }
WALLET_INLINE Part high_words(Part a, Part b) { return _mm_unpackhi_epi64(a, b); }
WALLET_INLINE Part blend_words(Part a, Part b) { return _mm_blend_epi16(a, b, 0xf0); }
WALLET_INLINE Part word_up(Part a) { return _mm_slli_si128(a, 8); }
WALLET_INLINE Part word_down(Part a) { return _mm_srli_si128(a, 8); }
WALLET_INLINE Lane add_lanes(Part a) { return a; }
template <int s>
WALLET_INLINE Part clmul(Part a, Part b) { return _mm_clmulepi64_si128(a, b, s); }
#endif
enum { PARTS = 64 / sizeof(Part) };
typedef u64 PartWords __attribute__((vector_size(sizeof(Part))));
typedef long long LoosePart __attribute__((vector_size(sizeof(Part)), aligned(1)));
struct alignas(64) Simd {
  Part r[PARTS];
};
#define EACH_PART _Pragma("GCC unroll 4") for (int i = 0; i < PARTS; i++)
#define PARTWISE(expression) Simd z; EACH_PART z.r[i] = expression; return z
WALLET_INLINE Part& part_of(Simd* v, int part) { return v->r[part]; }
WALLET_INLINE const Part& part_of(const Simd* v, int part) { return v->r[part]; }
WALLET_INLINE Lane& lane_of(Simd& v, int i) { return reinterpret_cast<Lane*>(&v)[i]; }
WALLET_INLINE const Lane& lane_of(const Simd& v, int i) { return reinterpret_cast<const Lane*>(&v)[i]; }
WALLET_INLINE Simd zero() { return Simd{}; }
WALLET_INLINE Simd load(const void* p) { PARTWISE(static_cast<const LoosePart*>(p)[i]); }
WALLET_INLINE void store(void* p, const Simd& a) { EACH_PART static_cast<LoosePart*>(p)[i] = a.r[i]; }
WALLET_INLINE Simd operator^(const Simd& a, const Simd& b) { PARTWISE(a.r[i] ^ b.r[i]); }
WALLET_INLINE Simd operator&(const Simd& a, const Simd& b) { PARTWISE(a.r[i] & b.r[i]); }
WALLET_INLINE Simd operator|(const Simd& a, const Simd& b) { PARTWISE(a.r[i] | b.r[i]); }
WALLET_INLINE Simd& operator^=(Simd& a, const Simd& b) { return a = a ^ b; }
WALLET_INLINE Simd& operator|=(Simd& a, const Simd& b) { return a = a | b; }
WALLET_INLINE Simd xor3(const Simd& a, const Simd& b, const Simd& c) { return a ^ b ^ c; }
WALLET_INLINE Part xor3(Part a, Part b, Part c) { return a ^ b ^ c; }
WALLET_INLINE Simd and_xor(const Simd& a, const Simd& b, const Simd& c) { return (a & b) ^ c; }
WALLET_INLINE Simd majority(const Simd& a, const Simd& b, const Simd& c) { return (a & b) | (c & (a | b)); }
WALLET_INLINE Simd splat(u64 a) { PARTWISE(Part(PartWords{} + a)); }
WALLET_INLINE Simd splat(const F& a) { PARTWISE(in_lanes(_mm_load_si128((const Lane*)&a))); }
WALLET_INLINE bool is_zero(const Simd& a) {
  Lane z = lane_of(a, 0) | lane_of(a, 1) | lane_of(a, 2) | lane_of(a, 3);
  return _mm_testz_si128(z, z);
}
template <int s>
WALLET_INLINE Simd clmul(const Simd& a, const Simd& b) { PARTWISE(clmul<s>(a.r[i], b.r[i])); }
WALLET_INLINE Simd unpack_low(const Simd& a, const Simd& b) { PARTWISE(low_words(a.r[i], b.r[i])); }
WALLET_INLINE Simd unpack_high(const Simd& a, const Simd& b) { PARTWISE(high_words(a.r[i], b.r[i])); }
template <int n> WALLET_INLINE Simd shift_left(const Simd& a) { PARTWISE(Part(PartWords(a.r[i]) << n)); }
template <int n> WALLET_INLINE Simd shift_right(const Simd& a) { PARTWISE(Part(PartWords(a.r[i]) >> n)); }
template <int n> WALLET_INLINE Simd shift_in(const Simd& a, const Simd& b) { return shift_left<n>(a) | shift_right<64 - n>(b); }
WALLET_INLINE Simd low_to_high(const Simd& a) { PARTWISE(word_up(a.r[i])); }
WALLET_INLINE Simd high_to_low(const Simd& a) { PARTWISE(word_down(a.r[i])); }
#ifdef __AVX2__
WALLET_INLINE Simd even_lanes(const Simd& a, const Simd& b) { return {{_mm256_permute2x128_si256(a.r[0], a.r[1], 0x20), _mm256_permute2x128_si256(b.r[0], b.r[1], 0x20)}}; }
WALLET_INLINE Simd odd_lanes(const Simd& a, const Simd& b) { return {{_mm256_permute2x128_si256(a.r[0], a.r[1], 0x31), _mm256_permute2x128_si256(b.r[0], b.r[1], 0x31)}}; }
template <int half>
WALLET_INLINE Simd interleave(const Simd& a, const Simd& b) {
  Part low = low_words(a.r[half], b.r[half]), high = high_words(a.r[half], b.r[half]);
  return {{_mm256_permute2x128_si256(low, high, 0x20), _mm256_permute2x128_si256(low, high, 0x31)}};
}
template <int odd>
WALLET_INLINE Simd deinterleave(const Simd& a, const Simd& b) {
  auto pick = [](Part x, Part y) { return _mm256_permute4x64_epi64(odd ? high_words(x, y) : low_words(x, y), 0xd8); };
  return {{pick(a.r[0], a.r[1]), pick(b.r[0], b.r[1])}};
}
WALLET_INLINE Simd transpose_bytes(const Simd& x) {
  const Part pairs = in_lanes(_mm_set_epi64x(0x0f070e060d050c04, 0x0b030a0209010800)), order = _mm256_setr_epi32(0, 4, 1, 5, 2, 6, 3, 7);
  Part a = lookup(_mm256_permute2x128_si256(x.r[0], x.r[1], 0x20), pairs), b = lookup(_mm256_permute2x128_si256(x.r[0], x.r[1], 0x31), pairs);
  return {{_mm256_permutevar8x32_epi32(_mm256_unpacklo_epi16(a, b), order), _mm256_permutevar8x32_epi32(_mm256_unpackhi_epi16(a, b), order)}};
}
#else
WALLET_INLINE Simd even_lanes(const Simd& a, const Simd& b) { return {{a.r[0], a.r[2], b.r[0], b.r[2]}}; }
WALLET_INLINE Simd odd_lanes(const Simd& a, const Simd& b) { return {{a.r[1], a.r[3], b.r[1], b.r[3]}}; }
template <int half>
WALLET_INLINE Simd interleave(const Simd& a, const Simd& b) { PARTWISE(i % 2 ? high_words(a.r[2 * half + i / 2], b.r[2 * half + i / 2]) : low_words(a.r[2 * half + i / 2], b.r[2 * half + i / 2])); }
template <int odd>
WALLET_INLINE Simd deinterleave(const Simd& a, const Simd& b) {
  auto pick = [](Part x, Part y) { return odd ? high_words(x, y) : low_words(x, y); };
  return {{pick(a.r[0], a.r[1]), pick(a.r[2], a.r[3]), pick(b.r[0], b.r[1]), pick(b.r[2], b.r[3])}};
}
WALLET_INLINE Simd transpose_bytes(const Simd& x) {
  Part a[4];
  EACH_PART a[i] = lookup(x.r[i], _mm_set_epi64x(0x0f070e060d050c04, 0x0b030a0209010800));
  Part b = _mm_unpacklo_epi16(a[0], a[1]), c = _mm_unpackhi_epi16(a[0], a[1]), d = _mm_unpacklo_epi16(a[2], a[3]), e = _mm_unpackhi_epi16(a[2], a[3]);
  return {{_mm_unpacklo_epi32(b, d), _mm_unpackhi_epi32(b, d), _mm_unpacklo_epi32(c, e), _mm_unpackhi_epi32(c, e)}};
}
#endif
// exchanges the bits under mask with those s places higher
WALLET_INLINE PartWords exchange(PartWords word, uint64_t mask, int s) { PartWords d = (word >> s ^ word) & mask; return word ^ d ^ d << s; }
WALLET_INLINE Simd transpose_bits(const Simd& x) {
  Simd z;
  EACH_PART {
    PartWords a = PartWords(lookup(x.r[i], in_lanes(_mm_set_epi64x(0x08090a0b0c0d0e0f, 0x0001020304050607))));
    z.r[i] = Part(exchange(exchange(exchange(a, 0x00aa00aa00aa00aa, 7), 0x0000cccc0000cccc, 14), 0xf0f0f0f0, 28));
  }
  return z;
}

struct Nibbles {
  Part low, high;
  WALLET_INLINE explicit Nibbles(Part x) : low(Part(PartWords(x) & 0x0f0f0f0f0f0f0f0f)), high(Part(PartWords(x) >> 4 & 0x0f0f0f0f0f0f0f0f)) {}
  WALLET_INLINE Part under(Part low_table, Part high_table) const { return lookup(low_table, low) ^ lookup(high_table, high); }
};

struct Matrix {  // lane i of t[0], t[1] holds the tables of word 2 i, and of t[2], t[3] those of word 2 i + 1
  Simd t[4];
};
struct Uniform {
  Lane low, high;
};
WALLET_INLINE Matrix operator^(const Matrix& a, const Matrix& b) { return {{a.t[0] ^ b.t[0], a.t[1] ^ b.t[1], a.t[2] ^ b.t[2], a.t[3] ^ b.t[3]}}; }
WALLET_INLINE Uniform operator^(const Uniform& a, const Uniform& b) { return {a.low ^ b.low, a.high ^ b.high}; }
inline Matrix from_columns(const Simd& columns) {
  const Lane has_bit[4] = {_mm_set1_epi16(0xff00), _mm_set1_epi32(0xffff0000), _mm_set1_epi64x(0xffffffff00000000), _mm_set_epi64x(-1, 0)};
  Matrix m;
  for (int part = 0; part < PARTS; part++)
    UNROLL for (int table = 0; table < 4; table++) {
      Part sum{};
      UNROLL for (int k = 0; k < 4; k++) sum ^= lookup(part_of(&columns, part), in_lanes(_mm_set1_epi8(table / 2 * 8 + 7 - table % 2 * 4 - k))) & in_lanes(has_bit[k]);
      part_of(&m.t[table], part) = sum;
    }
  return m;
}
WALLET_INLINE Uniform uniform(const Matrix& m, int word) { return {lane_of(m.t[word % 2 * 2], word / 2), lane_of(m.t[word % 2 * 2 + 1], word / 2)}; }
WALLET_INLINE Matrix spread(const Uniform& u) {
  Matrix m;
  EACH_PART m.t[0].r[i] = m.t[2].r[i] = in_lanes(u.low), m.t[1].r[i] = m.t[3].r[i] = in_lanes(u.high);
  return m;
}
WALLET_INLINE Simd affine(const Simd& x, const Matrix& m) { PARTWISE(blend_words(Nibbles(x.r[i]).under(m.t[0].r[i], m.t[1].r[i]), Nibbles(x.r[i]).under(m.t[2].r[i], m.t[3].r[i]))); }
WALLET_INLINE Simd affine(const Simd& x, const Uniform& u) { PARTWISE(Nibbles(x.r[i]).under(in_lanes(u.low), in_lanes(u.high))); }
template <int side>
WALLET_INLINE Part affine_side(Part x, const Matrix& m, int part) { return Nibbles(x).under(part_of(&m.t[2 * side], part), part_of(&m.t[2 * side + 1], part)); }
template <int side>
WALLET_INLINE Part splat_side(const u64* first, const u64* second) { return in_lanes(_mm_set_epi64x(*second, *first)); }
WALLET_INLINE void unmix(Simd& even, Simd& odd) {
  for (int part = 0; part < PARTS; part++) {
    Part a = part_of(&even, part), b = part_of(&odd, part);
    part_of(&even, part) = low_words(a, b), part_of(&odd, part) = high_words(a, b);
  }
}

// weigh_rows for two groups: word o of out[0], out[1] (first group) and out[2], out[3] (second) holds byte o, 8 + o of the eight sums.
inline void weigh_two_groups(Simd* out, const Simd* p, const Simd* q, size_t step, int count, const Matrix* matrices) {
  for (int o = 0; o < 16; o += 8) {
    Part sum[8] = {};
    for (int k = 0; k < count; k++)
      for (int part = 0; part < PARTS; part++) {
        Part a = part_of(p + k * step, part), b = part_of(q + k * step, part);
        const Matrix* m = matrices + 16 * k + o;
        Nibbles even(low_words(a, b));
        UNROLL for (int i = 0; i < 8; i++) sum[i] ^= even.under(part_of(&m[i].t[0], part), part_of(&m[i].t[1], part));
        Nibbles odd(high_words(a, b));
        UNROLL for (int i = 0; i < 8; i++) sum[i] ^= odd.under(part_of(&m[i].t[2], part), part_of(&m[i].t[3], part));
      }
    UNROLL for (int i = 0; i < 8; i += 2) {
      Lane x = add_lanes(sum[i]), y = add_lanes(sum[i + 1]);
      lane_of(out[o / 8], i / 2) = _mm_unpacklo_epi64(x, y), lane_of(out[2 + o / 8], i / 2) = _mm_unpackhi_epi64(x, y);
    }
  }
}
// The 16 planes of fold_bytes; m[2 i + h] belongs to input i and half h.
template <class Offset>
inline void fold_planes(Simd* out, const Simd* x, int count, Offset offset, const Matrix* m) {
  for (int part = 0; part < PARTS; part++)
    for (int h = 0; h < 2; h++) {
      Part sum[8] = {};
      for (int i = 0; i < count; i++) {
        Nibbles n(part_of(x + offset(i), part));
        const Matrix& t = m[2 * i + h];
        UNROLL for (int o = 0; o < 8; o++) sum[o] ^= n.under(in_lanes(lane_of(t.t[o % 2 * 2], o / 2)), in_lanes(lane_of(t.t[o % 2 * 2 + 1], o / 2)));
      }
      UNROLL for (int o = 0; o < 8; o++) part_of(out + 8 * h + o, part) = sum[o];
    }
}

// Keccak-f on the states of one part, two rounds at a time between two arrays.
template <int n> WALLET_INLINE PartWords rotate(PartWords a) { return n ? a << n | a >> (64 - n) % 64 : a; }
template <int y>
WALLET_INLINE void keccak_row(PartWords* out, const PartWords* a, const PartWords* d) {
  auto b = [&]<int x>() WALLET_LAMBDA { constexpr int from = (x + 3 * y) % 5; return rotate<ROTATION[from + 5 * x]>(a[from + 5 * x] ^ d[from]); };
  PartWords b0 = b.template operator()<0>(), b1 = b.template operator()<1>(), b2 = b.template operator()<2>(), b3 = b.template operator()<3>(), b4 = b.template operator()<4>();
  out[5 * y] = b0 ^ (~b1 & b2), out[5 * y + 1] = b1 ^ (~b2 & b3), out[5 * y + 2] = b2 ^ (~b3 & b4), out[5 * y + 3] = b3 ^ (~b4 & b0), out[5 * y + 4] = b4 ^ (~b0 & b1);
}
WALLET_INLINE void keccak_round(PartWords* out, const PartWords* a, u64 constant) {
  PartWords c[5], d[5];
  UNROLL for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
  UNROLL for (int x = 0; x < 5; x++) d[x] = c[(x + 4) % 5] ^ rotate<1>(c[(x + 1) % 5]);
  keccak_row<0>(out, a, d), keccak_row<1>(out, a, d), keccak_row<2>(out, a, d), keccak_row<3>(out, a, d), keccak_row<4>(out, a, d);
  out[0] ^= constant;
}
__attribute__((noinline)) inline void keccak_part(PartWords* a) {
  PartWords e[25];
  for (int r = 0; r < 24; r += 2) keccak_round(e, a, ROUND_CONSTANT[r]), keccak_round(a, e, ROUND_CONSTANT[r + 1]);
}
inline void keccak8(Simd* s) {
  for (int part = 0; part < PARTS; part++) {
    PartWords a[25];
    for (int i = 0; i < 25; i++) a[i] = PartWords(part_of(s + i, part));
    keccak_part(a);
    for (int i = 0; i < 25; i++) part_of(s + i, part) = Part(a[i]);
  }
}
inline void keccak8_digest(const Simd* a, const Simd* b, const Simd* c, const Simd* d, const Simd* e, const Simd* tag, Simd* out) {
  const Simd* group[5] = {a, b, c, d, e};
  for (int part = 0; part < PARTS; part++) {
    PartWords s[25] = {};
    UNROLL for (int i = 0; i < 20; i++) s[i] = PartWords(part_of(group[i / 4] + i % 4, part));
    s[TAG_LANE] = PartWords(part_of(tag, part));
    keccak_part(s);
    for (int i = 0; i < 4; i++) part_of(out + i, part) = Part(s[i]);
  }
}
inline int keccak8_ground(const Simd* state, const Simd* tag, u64 mask, Simd* out) {
  memcpy((void*)out, state, 25 * 64);
  out[TAG_LANE] = *tag;
  keccak8(out);
  int found = 0;
  for (int i = 0; i < 8; i++) found |= !(reinterpret_cast<u64*>(out + TAG_LANE)[i] & mask) << i;
  return found;
}
