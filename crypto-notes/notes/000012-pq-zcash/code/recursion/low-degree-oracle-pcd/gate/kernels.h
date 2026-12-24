// kernels.h: byte-sliced round kernels (AVX-512 + GFNI); a vector holds one byte plane of one lane (byte z)
#pragma once
#include "field.h"
typedef __m512i V;
#define ZV _mm512_setzero_si512()
AI V vx(V a, V b) { return _mm512_xor_si512(a, b); }
AI V x3(V a, V b, V c) { return _mm512_ternarylogic_epi64(a, b, c, 0x96); }
AI V gm(V a, V b) { return _mm512_gf2p8mul_epi8(a, b); }
#define AF(a, m) _mm512_gf2p8affine_epi64_epi8(a, m, 0)
AI V af(V a, u64 m) { return AF(a, _mm512_set1_epi64(m)); }
static V ROT[65], RCE[24], RCK[24], VSG, VKA, VS2;
AI V rot(V a, int r) { return r ? _mm512_permutexvar_epi8(ROT[r], a) : a; }
static void ker_init() {
  fld_init();
  u8 t[64];
  for (int r = 0; r < 64; r++) {
    for (int z = 0; z < 64; z++) t[z] = (z - r) & 63;
    ROT[r] = _mm512_loadu_si512(t);
  }
  for (int r = 0; r < 24; r++)
    RCE[r] = _mm512_maskz_set1_epi8(RC24[r], KA), RCK[r] = _mm512_maskz_set1_epi8(RC24[r], 1);
  VSG = _mm512_set1_epi64(MM[SG]);
  VKA = _mm512_set1_epi64(MM[KA]);
  VS2 = _mm512_set1_epi64(MM[GM[SG][SG]]);
}
static const V *NOPF[256];
// generated kernels (emit_kernels.py -> kernels.S)
struct alignas(64) KA_ {
  V tmp[105], cst[3];
};
extern "C" {
V *asmE0(const V *, V *, const V *, int, const V *, const V *, const void *, long, V *alt, long = 0, V * = 0);
V *asmQ0(V *, V *, const V *, int, const V *, const V *, V *, const void *);
void asmQ2(V *, V *, const V *, int, const V *, const V *, V *, const void *, V *, V **, long = 0);
void asmT(const V *, V *, const V *, const V *, int);
const char *asmKQ(V *, V *, V *, const char *, long = 0);
}
static V CQ[2];
static void ka_init(KA_ *w) {
  for (int i = 0; i < 256; i++) NOPF[i] = ROT + 1;
  w->cst[0] = VKA;
  w->cst[1] = VSG;
  w->cst[2] = VS2;
  CQ[0] = VKA;
  CQ[1] = VSG;
}
