// row_kernels.h: the prover's inner loops for protocol R.
#pragma once
#include "row_algebra.h"
#include "transform.h"
namespace block::row {
/// Bytes as elements of GF(256): the products in the basis TF[0..7], and the change to the basis of the instruction gf2p8mul.
struct ByteField {
  ByteMap times[256], toAes; u8 aes[256]; F back[128];   // back: the images in F of the bits of 16 coordinates in the second basis
  ByteField() {
    for (u32 c = 0; c < 256; c++) times[c] = matOf(om(c)).m[0];
    F g; for (u32 c = 2;; c++) { g = om(c); F g2 = g * g, g4 = g2 * g2; if ((g4 * g4 + g4 + g2 * g + g + 1).zero()) break; }
    for (u32 a = 0; a < 256; a++) { F s, p = 1; for (int i = 0; i < 8; i++, p *= g) if (a >> i & 1) s += p; aes[tfInv(s).lo()] = a; }
    u8 im[8]; for (int i = 0; i < 8; i++) im[i] = aes[1 << i];
    toAes = byteMap(im);
    for (int m = 0; m < 16; m++) { F p = TF[8 * m]; for (int i = 0; i < 8; i++, p *= g) back[8 * m + i] = p; }
  }
};
inline const ByteField bytes;
using V = __m512i;
BLOCK_INLINE V add3(V a, V b, V c) { return _mm512_ternarylogic_epi64(a, b, c, 0x96); }

/// Level 0: entry 16 p + r is the value of row r at the last coordinates of the coded sample p. The table has n coefficients of 256 bytes.
inline Vec codedValues(const u8* table, size_t n, const Samples& S, int indexBits) {
  constexpr int J = 32; int lo = std::min(7, indexBits - 2);   // quadruples of coefficients in a batch; bits of the inner table of weights
  std::vector<Vec> eLo, eHi;
  for (int p = 0; p < S.count; p++) eLo.push_back(eqt(S.at(p) + 6, 1, lo)), eHi.push_back(eqt(S.at(p) + 6 + lo, 1, indexBits - 2 - lo));
  Buffer sums(S.count * 4096); alignas(64) V g[2][J][4]; alignas(64) F e[J];
  for (size_t q = 0; q < n / 4; q += J) for (int p = 0; p < S.count; p += 2) {
    const V* a = (const V*)(table + 1024 * q); ByteMap x = bytes.times[p], s = bytes.times[p >> 1];
    for (int j = 0; j < J; j++, a += 16) for (int t = 0; t < 4; t++) {
      V d1 = a[t] ^ a[4 + t], u = a[t] ^ mapBytes(a[t] ^ a[8 + t], s), w = d1 ^ mapBytes(add3(d1, a[8 + t], a[12 + t]), s);
      g[0][j][t] = u ^= mapBytes(w, x); g[1][j][t] = u ^ w;
    }
    for (int h = 0; h < 2; h++) {
      scale(e, &eLo[p + h][q & ((1 << lo) - 1)], eHi[p + h][q >> lo], J);
      for (auto& z : e) z = tfInv(z);
      for (int m = 0; m < 16; m += 4) {
        V* out = (V*)(sums.p + 4096 * (p + h)) + 4 * m; V acc[16];
        #pragma GCC unroll 16
        for (int i = 0; i < 16; i++) acc[i] = out[i];
        for (int j = 0; j < J; j += 2) {
          const u8 *c = (const u8*)&e[j] + m, *d = c + 16; const V *y = g[h][j], *z = g[h][j + 1];
          #pragma GCC unroll 16
          for (int i = 0; i < 16; i++) acc[i] = add3(acc[i], mapBytes(y[i & 3], bytes.times[c[i >> 2]]), mapBytes(z[i & 3], bytes.times[d[i >> 2]]));
        }
        #pragma GCC unroll 16
        for (int i = 0; i < 16; i++) out[i] = acc[i];
      }
    }
  }
  Vec o(16 * S.count);
  for (int p = 0; p < S.count; p++) for (int m = 0; m < 16; m++) for (int t = 0; t < 4; t++) for (int l = 0; l < 64; l++)
    o[16 * p + l / 4] += TF[8 * m] * TF[32 * (l % 4) + 8 * t] * om(sums.p[4096 * p + 256 * m + 64 * t + l]);
  return o;
}
/// Level 0: f_I is the sum over the rows r of eY_r times the word of row r, for I < n.
inline void foldRows(const u8* table, size_t n, const Vec& eY, F* f) {
  alignas(64) static thread_local u8 c[16][4][64]; static const Lin back(bytes.back);
  for (int t = 0; t < 4; t++) for (int l = 0; l < 64; l++) {
    u8 z[16]; tfInv(eY[l / 4] * TF[32 * (l % 4) + 8 * t]).store(z);
    for (int m = 0; m < 16; m++) c[m % 4 * 4 + m / 4][t][l] = bytes.aes[z[m]];
  }
  for (size_t I = 0; I < n; I++) {
    V x[4], a[16]; for (int t = 0; t < 4; t++) x[t] = mapBytes(((const V*)(table + 256 * I))[t], bytes.toAes);
    auto mul = [&](int m, int t) { return _mm512_gf2p8mul_epi8(x[t], *(const V*)c[m][t]); };
    #pragma GCC unroll 16
    for (int m = 0; m < 16; m++) a[m] = add3(mul(m, 0), mul(m, 1), mul(m, 2)) ^ mul(m, 3);
    #pragma GCC unroll 8
    for (int i = 0; i < 8; i++) a[i] = _mm512_shuffle_i64x2(a[2 * i], a[2 * i + 1], 0x44) ^ _mm512_shuffle_i64x2(a[2 * i], a[2 * i + 1], 0xee);
    #pragma GCC unroll 4
    for (int i = 0; i < 4; i++) a[i] = _mm512_shuffle_i64x2(a[2 * i], a[2 * i + 1], 0x88) ^ _mm512_shuffle_i64x2(a[2 * i], a[2 * i + 1], 0xdd);
    for (int i = 0; i < 2; i++) a[i] = _mm512_unpacklo_epi64(a[2 * i], a[2 * i + 1]) ^ _mm512_unpackhi_epi64(a[2 * i], a[2 * i + 1]);
    V y = (V)_mm512_shuffle_ps((__m512)a[0], (__m512)a[1], 0x88) ^ (V)_mm512_shuffle_ps((__m512)a[0], (__m512)a[1], 0xdd);
    y ^= _mm512_srli_epi32(y, 16); y ^= _mm512_srli_epi32(y, 8);
    f[I] = back(_mm512_cvtepi32_epi8(y));
  }
}

/// A table that is the product of one on the low bits of the index and one on the others.
constexpr int INNER = 7; constexpr size_t CHUNK = size_t(1) << INNER;
inline size_t chunks(size_t n) { return (n + CHUNK - 1) / CHUNK * CHUNK; }
struct Tensor {
  Vec lo, hi;
  Tensor(const F* p, const F* q, int bits) : lo(tens(p, q, 1, std::min(bits, INNER))), hi(tens(p + INNER, q + INNER, 1, std::max(0, bits - INNER))) { lo.resize(CHUNK); }
  static Tensor eq(const F* z, int bits) { Vec p(z, z + bits); for (auto& a : p) a += 1; return Tensor(p.data(), z, bits); }
  static Tensor basis(F x, int bits) { Vec p(bits, F(1)), q(bits); for (auto& a : q) a = x, x = square(x) + x; return Tensor(p.data(), q.data(), bits); }
};
/// The inner products of a with the tensors; a has chunks(n) entries.
inline Vec contract(const F* a, size_t n, const std::vector<Tensor>& ts) {
  std::vector<Sum4> s(ts.size()); Vec o;
  for (size_t i = 0; i < n; i += CHUNK) for (size_t e = 0; e < ts.size(); e++) {
    Sum4 d; for (size_t j = 0; j < CHUNK; j += 4) d.add(load4(a + i + j), load4(&ts[e].lo[j]));
    s[e].add(d.lanes(), spread4(ts[e].hi[i >> INNER]));
  }
  for (auto& x : s) o.push_back(x.total());
  return o;
}
/// a += sum_e c_e tensor_e
inline void accumulate(F* a, size_t n, const std::vector<Tensor>& ts, const Vec& c) {
  std::vector<Vec> hi; for (size_t e = 0; e < ts.size(); e++) { hi.push_back(ts[e].hi); scale(hi[e].data(), hi[e].data(), c[e], hi[e].size()); }
  for (size_t i = 0; i < n; i += CHUNK) for (size_t j = 0; j < CHUNK; j += 16) {
    Sum4 s[4];
    for (size_t e = 0; e < ts.size(); e++) { F4 h = spread4(hi[e][i >> INNER]); for (int u = 0; u < 4; u++) s[u].add(h, load4(&ts[e].lo[j + 4 * u])); }
    for (int u = 0; u < 4; u++) store4(a + i + j + 4 * u, add4(load4(a + i + j + 4 * u), s[u].lanes()));
  }
}
/// One sum round on the lowest bit of the index: the message, and the fold.
inline Vec sumMessage(const F* a, const F* b, size_t n) {
  Sum4 h0, h2; const V even = _mm512_setr_epi64(0, 1, 4, 5, 8, 9, 12, 13), odd = _mm512_setr_epi64(2, 3, 6, 7, 10, 11, 14, 15); size_t i = 0;
  for (; i + 8 <= n; i += 8) {
    V a0 = load4(a + i), a1 = load4(a + i + 4), b0 = load4(b + i), b1 = load4(b + i + 4), x = _mm512_permutex2var_epi64(a0, even, a1), y = _mm512_permutex2var_epi64(b0, even, b1);
    h0.add(x, y); h2.add(x ^ _mm512_permutex2var_epi64(a0, odd, a1), y ^ _mm512_permutex2var_epi64(b0, odd, b1));
  }
  Vec m{h0.total(), h2.total()};
  for (; i < n; i += 2) m[0] += a[i] * b[i], m[1] += (a[i] + a[i + 1]) * (b[i] + b[i + 1]);
  return m;
}
inline void foldPairs(F* o, const F* a, size_t n, F y) {
  const V even = _mm512_setr_epi64(0, 1, 4, 5, 8, 9, 12, 13), odd = _mm512_setr_epi64(2, 3, 6, 7, 10, 11, 14, 15); F4 k = spread4(y); size_t i = 0;
  for (; i + 8 <= n; i += 8) { V a0 = load4(a + i), a1 = load4(a + i + 4), x = _mm512_permutex2var_epi64(a0, even, a1); store4(o + i / 2, x ^ mul4(k, x ^ _mm512_permutex2var_epi64(a0, odd, a1))); }
  for (; i < n; i += 2) o[i / 2] = a[i] + y * (a[i] + a[i + 1]);
}

/// out += s_b in, on the basis X_I, where in has the given number of blocks of size = 2^b entries. It uses s_0 X_n = X_(n+1) + the X_(n+1-2^i) for the low bits i of n that are set.
template <class Add> BLOCK_INLINE void shifts(size_t n, Add add) { add(n + 1); for (size_t i = 1; n & i; i *= 2) add(n + 1 - i); }
inline void addTo(F* o, const F* a, size_t n) { size_t i = 0; for (; i + 4 <= n; i += 4) store4(o + i, add4(load4(o + i), load4(a + i))); for (; i < n; i++) o[i] += a[i]; }
template <size_t size> void timesS(F* out, const F* in, size_t blocks) { for (size_t n = 0; n < blocks; n++) shifts(n, [&](size_t m) { addTo(out + m * size, in + n * size, size); }); }
/// The cells of G = Tr(Lambda f), in the basis TF[0..31].
inline void handDown(const Level& L, const F* f, const Multiplier& M, u32* cells) {
  constexpr size_t W = 32, C = 256; size_t mu = L.mu(), len = mu * (L.H + 4); Vec A(len + C), B(len), x((L.H + 4) * W), y(x.size());
  for (size_t u = 0; u < mu; u += W) {   // A = f m^(sigma) / m^(zeta) and B = f m(sigma), on a strip of components
    size_t n = L.H;
    for (size_t i = 0; i < n; i++) memcpy((void*)&x[i * W], f + i * mu + u, 16 * W);
    for (F z : {M.z1, M.z2, M.z3, M.zz[0]}) {
      if (n == L.H + 3) for (size_t i = 0; i < n; i++) scale(&A[i * mu + u], &x[i * W], M.c, W);
      scale(y.data(), x.data(), z, n * W); std::fill(&y[n * W], &y[n * W] + W, F()); timesS<W>(y.data(), x.data(), n++); x.swap(y);
    }
    for (size_t i = 0; i < n; i++) memcpy((void*)&B[i * mu + u], &x[i * W], 16 * W);
  }
  alignas(64) static thread_local F U[9][C + 16];
  for (size_t c = 0; c < len; c += C) {   // A += Z B
    memset((void*)U, 0, sizeof U); memcpy((void*)U[0], &B[c], 16 * C);
    timesS<1>(U[1], U[0], C); timesS<2>(U[2], U[0], C / 2); timesS<2>(U[3], U[1], C / 2 + 1);
    for (int i = 0; i < 4; i++) timesS<4>(U[4 + i], U[i], C / 4 + 1);
    timesS<8>(U[8], U[0], C / 8);
    alignas(64) F o[C + 8];
    for (size_t j = 0; j < C + 8; j += 4) { Sum4 s; for (int i = 0; i < 9; i++) s.add(spread4(M.zz[1 + i]), load4(U[i] + j)); store4(o + j, s.lanes()); }
    addTo(&A[c], o, C); shifts(c / C, [&](size_t m) { addTo(&A[m * C], o + C, 8); });
  }
  static const Lin cell = [] { F im[128]; for (int i = 0; i < 128; i++) im[i] = tfInv(trB(F::x(i))); return Lin(im); }();
  for (size_t i = 0; i < L.handed(); i++) cells[i] = cell(A[i]).lo();
}
/// Values at om(0), .., om(2^m - 1) from coefficients, and back, for entries of width elements.
inline void transform(F* a, int m, size_t width, bool back) {
  Vec t(width << m);
  for (int i = 0; i < m; i++) {
    int b = back ? i : m - 1 - i; size_t h = width << b;
    for (size_t q = 0; q < size_t(1) << m; q += size_t(2) << b) {
      F *u = a + q * width, *v = u + h;
      if (back) addTo(v, u, h);
      scale(t.data(), v, om(q >> b), h); addTo(u, t.data(), h);
      if (!back) addTo(v, u, h);
    }
  }
}
}
