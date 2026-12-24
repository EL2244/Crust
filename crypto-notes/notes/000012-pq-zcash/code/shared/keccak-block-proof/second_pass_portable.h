// second_pass_portable.h: the second pass without GFNI, where a map must be the same on all bytes. The weights u enter by products.
namespace second {
/// Products by Karatsuba's rule: a factor with the sum of its words, a sum of products, and two factors with both sums.
BLOCK_INLINE __m128i middle(__m128i a) { return a ^ _mm_shuffle_epi32(a, 0x4e); }
struct Factor { __m128i v, m; };
struct Three {
  __m128i l = {}, h = {}, m = {};
  BLOCK_INLINE void add(__m128i a, __m128i am, const Factor& b) { l ^= _mm_clmulepi64_si128(a, b.v, 0); h ^= _mm_clmulepi64_si128(a, b.v, 0x11); m ^= _mm_clmulepi64_si128(am, b.m, 0); }
  BLOCK_INLINE __m128i value() const { return Sum4::one(l, l ^ h ^ m, h); }
};
struct Pair { __m128i a, b, m; };
BLOCK_INLINE Pair pair(__m128i a, __m128i b) { return {a, b, _mm_unpacklo_epi64(a, b) ^ _mm_unpackhi_epi64(a, b)}; }
struct Bit { Factor u[5], l[5]; };
}
/// With the first five bits folded at y, the values on {0, 1, infinity}^3 for the next three.
inline Vec secondPass(const States& st, const Vec& u, const F* y, const Vec& weight) {
  ByteMap m[4][16]; Vec e = eqt(y, 1, 5), S(27); for (int n = 0; n < 4; n++) matrices(&e[8 * n], m[n]);
  using namespace second; std::vector<Bit> bit(320);
  for (int j = 0; j < 320; j++) for (int x = 0; x < 5; x++) {
    F a = u[Chi::at(x, j / 64, j % 64)], b = a + u[Chi::at(x + 3, j / 64, j % 64)]; bit[j].u[x] = {a.v, middle(a.v)}; bit[j].l[x] = {b.v, middle(b.v)};
  }
  for (size_t i = 0; i < st.id.size(); i++) {
    Three sum[27]; const V* next = st.block(std::min(i + 1, st.id.size() - 1));
    for (int row = 0; row < 5; row++) {
      V X[8][5][4];   // X[j]: in group 2 L + h of eight bytes, byte t holds bit 16 L + 2 j + h of slot t, for eight sets
      for (int x = 0; x < 5; x++) for (int n = 0; n < 4; n++) {
        const V* p = st.block(i) + ROW * row + 40 * n + x; V a[8], b[8];
        UNROLL for (int s = 0; s < 4; s++) a[s] = _mm512_unpacklo_epi8(p[5 * (7 - 2 * s)], p[5 * (6 - 2 * s)]), a[4 + s] = _mm512_unpackhi_epi8(p[5 * (7 - 2 * s)], p[5 * (6 - 2 * s)]);
        UNROLL for (int s = 0; s < 4; s++) { int h = s / 2 * 4, j = s % 2; b[h + j] = _mm512_unpacklo_epi16(a[2 * s], a[2 * s + 1]), b[h + 2 + j] = _mm512_unpackhi_epi16(a[2 * s], a[2 * s + 1]); }
        UNROLL for (int s = 0; s < 4; s++) X[2 * s][x][n] = transposeBits(_mm512_unpacklo_epi32(b[2 * s], b[2 * s + 1])), X[2 * s + 1][x][n] = transposeBits(_mm512_unpackhi_epi32(b[2 * s], b[2 * s + 1]));
      }
      for (int j = 0; j < 8; j++) {
        V t[5][16];
        for (int x = 0; x < 5; x++) {
          weighAll<4, false>(t[x], [&](int n) { return X[j][x][n]; }, m[0]); unsliceRaw(t[x]);
          UNROLL for (int c = 0; c < 4; c++) _mm_prefetch(next + ROW * row + 20 * j + 4 * x + c, _MM_HINT_T1);
        }
        for (int h = 0; h < 2; h++) for (int L = 0; L < 4; L++) {   // one bit of the lane
          const Bit& k = bit[64 * row + 16 * L + 2 * j + h]; Pair p[27][3];
          for (int s = 0; s < 8; s++) {
            int g = (s & 1) + 3 * (s >> 1 & 1) + 9 * (s >> 2); auto at = [&](int x) { return ((const __m128i*)&t[x][8 * h + s])[L]; };
            __m128i t0 = at(0), t2 = at(2), t4 = at(4), m0 = middle(t0), m2 = middle(t2), m4 = middle(t4); Three b1, b3, b4;
            b1.add(t2, m2, k.u[0]); b1.add(t0, m0, k.u[4]); b3.add(t2, m2, k.u[1]); b3.add(t4, m4, k.u[2]); b4.add(t0, m0, k.u[3]);
            sum[g].add(t0, m0, k.l[0]); sum[g].add(t2, m2, k.l[2]);
            p[g][0] = pair(at(1), b1.value() ^ k.l[1].v); p[g][1] = pair(at(3), b3.value() ^ k.l[3].v); p[g][2] = pair(t4, b4.value() ^ k.l[4].v);
          }
          UNROLL for (int g = 0; g < 27; g++) {
            int d = g % 3 == 2 ? 1 : g / 3 % 3 == 2 ? 3 : g / 9 == 2 ? 9 : 0; Three s = sum[g];
            UNROLL for (int q = 0; q < 3; q++) {
              if (d) p[g][q] = {p[g - d][q].a ^ p[g - 2 * d][q].a, p[g - d][q].b ^ p[g - 2 * d][q].b, p[g - d][q].m ^ p[g - 2 * d][q].m};
              s.l ^= _mm_clmulepi64_si128(p[g][q].a, p[g][q].b, 0); s.h ^= _mm_clmulepi64_si128(p[g][q].a, p[g][q].b, 0x11); s.m ^= _mm_clmulepi64_si128(p[g][q].m, p[g][q].m, 1);
            }
            sum[g] = s;
          }
        }
      }
    }
    for (int g = 0; g < 27; g++) S[g] += weight[st.id[i]] * F(sum[g].value());
  }
  return S;
}
