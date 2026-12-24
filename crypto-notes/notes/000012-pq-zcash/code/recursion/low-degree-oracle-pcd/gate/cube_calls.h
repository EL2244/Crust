// cube_calls.h: eight calls on the cube at once
#pragma once
#include "field.h"
typedef __m512i V8;
#define T3(a, b, c, m) _mm512_ternarylogic_epi64(a, b, c, m)
AI void tq8(const V8 *a, V8 *o) {
  V8 b[8], c[8];
  UN for (int i = 0; i < 4; i++)
    b[2 * i] = _mm512_unpacklo_epi64(a[2 * i], a[2 * i + 1]),
          b[2 * i + 1] = _mm512_unpackhi_epi64(a[2 * i], a[2 * i + 1]);
  UN for (int i = 0; i < 2; i++) UN
    for (int j = 0; j < 2; j++)
      c[4 * i + j] = _mm512_shuffle_i64x2(b[4 * i + j], b[4 * i + 2 + j], 0x88),
                c[4 * i + 2 + j] = _mm512_shuffle_i64x2(b[4 * i + j], b[4 * i + 2 + j], 0xdd);
  UN for (int j = 0; j < 4; j++)
    o[j] = _mm512_shuffle_i64x2(c[j], c[4 + j], 0x88), o[4 + j] = _mm512_shuffle_i64x2(c[j], c[4 + j], 0xdd);
}
AI void lin8(const V8 *A, V8 *B) {
  V8 C[5];
  UN for (int x = 0; x < 5; x++)
    C[x] = T3(T3(A[x], A[x + 5], A[x + 10], 0x96), A[x + 15], A[x + 20], 0x96);
  UN for (int x = 0; x < 5; x++) {
    V8 D = _mm512_rol_epi64(C[(x + 1) % 5], 1);
    UN for (int y = 0; y < 5; y++)
      B[y + 5 * ((2 * x + 3 * y) % 5)] = _mm512_rol_epi64(T3(A[x + 5 * y], D, C[(x + 4) % 5], 0x96), RHO[x + 5 * y]);
  }
}
AI void run8(V8 *A, V8 *B, int nl) {
  for (int r = 0; r < nl; r++) {
    lin8(A, B);
    UN for (int i = 0; i < 25; i++)
      A[i] = T3(B[i], B[i / 5 * 5 + (i + 1) % 5], B[i / 5 * 5 + (i + 2) % 5], 0xd2);
    A[0] = _mm512_xor_si512(A[0], _mm512_set1_epi64(RC24[12 + r]));
  }
  lin8(A, B);
}
NI void h8(V8 *O, const u8 *x, size_t xs, int c, int mb, int dom, int nl, int no) {
  V8 A[25], B[25];
  alignas(64) u8 pad[192] = {};
  pad[mb] = dom;
  pad[167] ^= 0x80;
  UN for (int b = 0; b < 3; b++) {
    int m = mb - 64 * b;
    u64 k = m >= 64 ? ~0ULL : m <= 0 ? 0 : (1ULL << m) - 1;
    V8 a[8], p = *(V8 *)(pad + 64 * b);
    UN for (int i = 0; i < 8; i++)
      a[i] = _mm512_mask_loadu_epi8(p, i < c ? k : 0, x + i * xs + 64 * b);
    tq8(a, A + 8 * b);
  }
  A[24] = _mm512_setzero_si512();
  run8(A, B, nl);
  if (no <= 4) {
    UN for (int i = 0; i < 4; i++)
      O[i] = B[i];
  } else {
    UN for (int i = 0; i < 20; i++)
      O[i] = B[i];
  }
}
// first hit among nonces n0..n0+cnt-1 (cnt multiple of 8), or ~0
NI u64 grind8(const u64 *S, int w, int g, int nl, u64 n0, u64 cnt) {
  V8 m = _mm512_set1_epi64((g >= 32 ? ~0ULL : (1ULL << g) - 1) << 32);
  alignas(64) V8 I[25];
  for (int i = 0; i < 25; i++) I[i] = _mm512_set1_epi64(S[i]);
  for (u64 n = n0; n < n0 + cnt; n += 8) {
    I[w] = _mm512_add_epi64(_mm512_set1_epi64(n), _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0));
    V8 A[25], B[25];
    UN for (int i = 0; i < 25; i++)
      A[i] = I[i];
    run8(A, B, nl);
    u32 k = _mm512_testn_epi64_mask(B[12], m);
    if (k) return n + __builtin_ctz(k);
  }
  return ~0ULL;
}
