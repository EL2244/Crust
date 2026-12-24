// rows.h: two passes over the table of level 0, whose coefficients hold 128 rows over B in 512 bytes.
#pragma once
#include "wide.h"
namespace block {
/// GF(256) in the basis TF[0..7] and in that of gf2p8mulb.
struct ByteBases {
  u8 in[256]; ByteMap to; u64 from;
  ByteBases() {
    F r; for (u32 i = 2;; i++) { r = om(i); F s = square(r), q = square(s); if (square(q) + q + s * r + r == F(1)) break; }
    u8 a[8], z[8]; F p = 1;
    for (int k = 0; k < 8; k++, p *= r) a[k] = tfInv(p).lo();
    for (int x = 0; x < 256; x++) { u8 c = 0; for (int k = 0; k < 8; k++) if (x >> k & 1) c ^= a[k]; in[c] = x; }
    for (int k = 0; k < 8; k++) z[k] = in[1 << k];
    to = byteMap(z); from = byteMatrix(a);
  }
};
inline const ByteBases byteBases;
/// out[d][I] = coordinate d of sum_r e_r f_r(I), as a word in the basis TF
template <int D> void foldRows(const u8* table, size_t k, const XVec<D>& e, XVec<D>& out) {
  using V = __m512i; Buffer kb(16 * D * 8 * 64); V* K = (V*)kb.p;
  for (int d = 0; d < D; d++) for (int j = 0; j < 8; j++) for (int n = 0; n < 64; n++) {
    u8 s[16]; tfInv(e.p(d)[64 * (j >> 2) + n] * TF[8 * (j & 3)]).store(s);
    for (int c = 0; c < 16; c++) kb.p[64 * (8 * (16 * d + c) + j) + n] = byteBases.in[s[c]];
  }
  parallel((k + 4095) / 4096, [&](size_t job) {
    const __m128i from = _mm_set1_epi64x(byteBases.from);
    const V order = _mm512_set_epi32(15, 11, 7, 3, 14, 10, 6, 2, 13, 9, 5, 1, 12, 8, 4, 0);
    for (size_t I = 4096 * job; I < std::min(k, 4096 * job + 4096); I++) {
      V x[8]; for (int j = 0; j < 8; j++) x[j] = mapBytes(((const V*)table)[8 * I + j], byteBases.to);
      for (int d = 0; d < D; d++) {
        V a[16];
        #pragma GCC unroll 16
        for (int c = 0; c < 16; c++) {
          const V* m = K + 8 * (16 * d + c); V s = _mm512_gf2p8mul_epi8(x[0], m[0]) ^ _mm512_gf2p8mul_epi8(x[1], m[1]);
          for (int j = 2; j < 8; j += 2) s = _mm512_ternarylogic_epi64(s, _mm512_gf2p8mul_epi8(x[j], m[j]), _mm512_gf2p8mul_epi8(x[j + 1], m[j + 1]), 0x96);
          a[c] = s;
        }
        // the sum of the 64 bytes of each a[c]
        for (int i = 0; i < 8; i++) a[i] = _mm512_shuffle_i64x2(a[2 * i], a[2 * i + 1], 0x44) ^ _mm512_shuffle_i64x2(a[2 * i], a[2 * i + 1], 0xee);
        for (int i = 0; i < 4; i++) a[i] = _mm512_shuffle_i64x2(a[2 * i], a[2 * i + 1], 0x88) ^ _mm512_shuffle_i64x2(a[2 * i], a[2 * i + 1], 0xdd);
        for (int i = 0; i < 2; i++) a[i] = _mm512_unpacklo_epi32(a[2 * i], a[2 * i + 1]) ^ _mm512_unpackhi_epi32(a[2 * i], a[2 * i + 1]);
        V s = _mm512_unpacklo_epi64(a[0], a[1]) ^ _mm512_unpackhi_epi64(a[0], a[1]);
        s ^= _mm512_srli_epi32(s, 16); s ^= _mm512_srli_epi32(s, 8);
        out.p(d)[I] = _mm_gf2p8affine_epi64_epi8(_mm512_cvtepi32_epi8(_mm512_permutexvar_epi32(order, s)), from, 0);
      }
    }
  });
}
/// For each coded sample, the 128 sums sum_I eq(z, I) f_r(I). Sample p has z_0 = om(x_p), z_1 = om(x_p / 2) with x_p < 256, and z[p] lists all its coordinates.
inline std::vector<Vec> rowSums(const u8* table, size_t k, const std::vector<u32>& x, const std::vector<Vec>& z) {
  using V = __m512i; using T = Transform<64>; constexpr int LO = 4; constexpr size_t run = 4 << LO, chunk = 16 * run;
  size_t np = x.size(), runs = (k + run - 1) / run; int nu = z[0].size();
  Buffer mb(np * (64 << LO) * sizeof(ByteMap)); ByteMap* M = (ByteMap*)mb.p; std::vector<Vec> hi(np), out(np, Vec(128));
  for (size_t p = 0; p < np; p++) {
    Vec lo = eqt(&z[p][2], 1, LO); hi[p] = eqt(&z[p][2 + LO], 1, nu - 2 - LO);
    for (int u = 0; u < 1 << LO; u++) for (int t = 0; t < 4; t++) {
      u8 im[16][8]; for (int s = 0; s < 8; s++) { u8 w[16]; (lo[u] * TF[8 * t + s]).store(w); for (int c = 0; c < 16; c++) im[c][s] = w[c]; }
      for (int c = 0; c < 16; c++) M[((p << LO) + u) * 64 + 16 * t + c] = byteMap(im[c]);
    }
  }
  size_t jobs = (k + chunk - 1) / chunk; int parts = threads; std::vector<Vec> part(parts, Vec(128 * np));
  parallel(parts, [&](size_t id) {
    Buffer tail(512 * run);
    for (size_t job = id; job < jobs; job += parts) for (size_t p = 0; p < np; p++) {
      const ByteMap m0 = twiddle.t[0][x[p]].m[0], m1 = twiddle.t[0][x[p] >> 1].m[0];
      for (size_t h = job * 16; h < std::min(runs, job * 16 + 16); h++) {
        const u8* a = table + 512 * run * h;
        if ((h + 1) * run > k) { memcpy(tail.p, a, 512 * (k - h * run)); a = tail.p; }
        F4 w = spread4(hi[p][h]);
        for (int g = 0; g < 2; g++) {
          V acc[16]; for (auto& v : acc) v = _mm512_setzero_si512();
          for (int u = 0; u < 1 << LO; u++) {
            const V* e = (const V*)(a + 2048 * u + 256 * g); const ByteMap* m = M + ((p << LO) + u) * 64; V y[4];
            for (int t = 0; t < 4; t++) {
              V s = e[t] ^ T::P::map(e[t] ^ e[8 + t], m0), q = e[16 + t] ^ T::P::map(e[16 + t] ^ e[24 + t], m0);
              y[t] = s ^ T::P::map(s ^ q, m1);
            }
            #pragma GCC unroll 16
            for (int c = 0; c < 16; c++) acc[c] = T::P::add3(T::P::add3(acc[c], T::P::map(y[0], m[c]), T::P::map(y[1], m[16 + c])), T::P::map(y[2], m[32 + c]), T::P::map(y[3], m[48 + c]));
          }
          // planes become words: acc[i] then holds the rows i, 16 + i, 32 + i, 48 + i
          V b[16];
          for (int i = 0; i < 8; i++) b[i] = _mm512_unpacklo_epi8(acc[2 * i], acc[2 * i + 1]), b[8 + i] = _mm512_unpackhi_epi8(acc[2 * i], acc[2 * i + 1]);
          for (int j = 0; j < 16; j += 8) for (int i = 0; i < 4; i++) acc[j + i] = _mm512_unpacklo_epi16(b[j + 2 * i], b[j + 2 * i + 1]), acc[j + 4 + i] = _mm512_unpackhi_epi16(b[j + 2 * i], b[j + 2 * i + 1]);
          for (int j = 0; j < 16; j += 4) for (int i = 0; i < 2; i++) b[j + i] = _mm512_unpacklo_epi32(acc[j + 2 * i], acc[j + 2 * i + 1]), b[j + 2 + i] = _mm512_unpackhi_epi32(acc[j + 2 * i], acc[j + 2 * i + 1]);
          for (int j = 0; j < 16; j += 2) acc[j] = _mm512_unpacklo_epi64(b[j], b[j + 1]), acc[j + 1] = _mm512_unpackhi_epi64(b[j], b[j + 1]);
          F* o = &part[id][128 * p + 64 * g];
          for (int i = 0; i < 16; i++) store4(o + 4 * i, add4(load4(o + 4 * i), mul4(acc[i], w)));
        }
      }
    }
  });
  for (auto& s : part) for (size_t p = 0; p < np; p++) for (int r = 0; r < 128; r++) out[p][(r & 64) + (r & 63) / 4 + 16 * (r & 3)] += s[128 * p + r];
  return out;
}
}
