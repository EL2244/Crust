// GF(2^256) = K[y]/(y^4 + y^3 + (X+1)y + 1) over K = GF(2)[X]/(X^64 + X^4 + X^3 + X + 1), and the additive NTT on points of K.
#include "../../shared/binary-kernels/field.h"
typedef uint32_t u32;
#include "../../shared/binary-kernels/blake3.h"

typedef struct { u64 w[4]; } E;   // one element: the coefficients of 1, y, y^2, y^3
typedef struct { V w[4]; } E8;    // eight elements, one to a lane
static const E E0 = {{0}}, E1 = {{1}};
static long products;             // counts scalar products in GF(2^256)

AI u64 kred(u64 lo, u64 hi) { u64 h = hi ^ hi >> 63 ^ hi >> 61 ^ hi >> 60; return lo ^ h ^ h << 1 ^ h << 3 ^ h << 4; }
AI u128 clmul(u64 a, u64 b) { return fu(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0)); }
AI u64 kmul(u64 a, u64 b) { u128 c = clmul(a, b); return kred(c, c >> 64); }
AI E eadd(E a, E b) { for (int i = 0; i < 4; i++) a.w[i] ^= b.w[i]; return a; }
AI int eeq(E a, E b) { return !memcmp(&a, &b, 32); }
AI E ek(u64 k) { E r = {{k}}; return r; }
static E emul0(E a, E b) {
  u128 c[7] = {0}; E r;
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) c[i + j] ^= clmul(a.w[i], b.w[j]);
  for (int i = 6; i > 3; i--) c[i - 1] ^= c[i], c[i - 3] ^= c[i] ^ c[i] << 1, c[i - 4] ^= c[i];
  for (int i = 0; i < 4; i++) r.w[i] = kred(c[i], c[i] >> 64);
  return r;
}
AI E emul(E a, E b) { products++; return emul0(a, b); }
AI E esqr(E a) { return emul0(a, a); }   // squaring is linear over GF(2), and is not counted

AI V vkred(V lo, V hi) {
  V h = vx3(vx(hi, _mm512_srli_epi64(hi, 63)), _mm512_srli_epi64(hi, 61), _mm512_srli_epi64(hi, 60));
  return vx3(vx3(lo, h, _mm512_add_epi64(h, h)), _mm512_slli_epi64(h, 3), _mm512_slli_epi64(h, 4));
}
AI V vkmul(V a, V t) {   // eight words times the word in every lane of t
  V e = _mm512_clmulepi64_epi128(a, t, 0), o = _mm512_clmulepi64_epi128(a, t, 1);
  return vkred(_mm512_unpacklo_epi64(e, o), _mm512_unpackhi_epi64(e, o));
}
AI V vshl1(V a) { return vx(_mm512_add_epi64(a, a), _mm512_bslli_epi128(_mm512_srli_epi64(a, 63), 8)); }
#define HALF(c, s) { \
  V p0 = CL(a.w[0], b.w[0], s), p2 = CL(a.w[1], b.w[1], s), p1 = vx3(CL(a01, b01, s), p0, p2); \
  V q0 = CL(a.w[2], b.w[2], s), q2 = CL(a.w[3], b.w[3], s), q1 = vx3(CL(a23, b23, s), q0, q2); \
  V r0 = CL(a02, b02, s), r2 = CL(a13, b13, s), r1 = vx3(CL(aa, bb, s), r0, r2); \
  V c6 = q2, c5 = vx(q1, c6), c4 = vx3(vx3(q0, r2, p2), q2, c5); \
  c[0] = vx(p0, c4); c[1] = vx3(vx(p1, c5), c4, vshl1(c4)); \
  c[2] = vx3(vx3(vx3(p2, r0, p0), q0, c6), c5, vshl1(c5)); \
  c[3] = vx3(vx3(vx3(r1, p1, q1), c4, c6), vshl1(c6), _mm512_setzero_si512()); }
#define CL _mm512_clmulepi64_epi128
AI E8 vmul(E8 a, E8 b) {   // two levels of Karatsuba, for the even lanes and then the odd
  V a01 = vx(a.w[0], a.w[1]), a23 = vx(a.w[2], a.w[3]), a02 = vx(a.w[0], a.w[2]), a13 = vx(a.w[1], a.w[3]), aa = vx(a01, a23);
  V b01 = vx(b.w[0], b.w[1]), b23 = vx(b.w[2], b.w[3]), b02 = vx(b.w[0], b.w[2]), b13 = vx(b.w[1], b.w[3]), bb = vx(b01, b23);
  V e[4], o[4]; E8 r;
  HALF(e, 0) HALF(o, 0x11)
  for (int i = 0; i < 4; i++) r.w[i] = vkred(_mm512_unpacklo_epi64(e[i], o[i]), _mm512_unpackhi_epi64(e[i], o[i]));
  return r;
}
AI E8 vadd(E8 a, E8 b) { for (int i = 0; i < 4; i++) a.w[i] = vx(a.w[i], b.w[i]); return a; }
AI E8 vbc(E a) { E8 r; for (int i = 0; i < 4; i++) r.w[i] = _mm512_set1_epi64(a.w[i]); return r; }
#define STRIDE4 _mm512_setr_epi64(0, 4, 8, 12, 16, 20, 24, 28)
AI E8 vload(const E *p) { E8 r; for (int i = 0; i < 4; i++) r.w[i] = _mm512_i64gather_epi64(STRIDE4, p->w + i, 8); return r; }
AI void vstore(E *p, E8 a) { for (int i = 0; i < 4; i++) _mm512_i64scatter_epi64(p->w + i, STRIDE4, a.w[i], 8); }

// The points are omega(x) = sum x_i b_i for a Cantor basis of K: b_0 = 1 and b_i^2 + b_i = b_{i-1}.
// With s_0(Z) = Z and s_{i+1} = s_i^2 + s_i, we have s_i(omega(x)) = omega(x >> i), and B_r is the product of the s_i over the bits of r.
static u64 cantor[32], om_lo[2048], om_hi[2048];
AI u64 omega(u32 x) { return om_lo[x & 2047] ^ om_hi[x >> 11]; }
static void field_init(void) {
  u64 img[64], pre[64];   // img[b] = pre[b]^2 + pre[b] has top bit b
  memset(img, 0, sizeof img);
  for (int i = 1; i < 64; i++) {
    u64 p = 1ull << i, v = kmul(p, p) ^ p;
    while (v && img[63 - __builtin_clzll(v)]) { int b = 63 - __builtin_clzll(v); v ^= img[b]; p ^= pre[b]; }
    if (v) img[63 - __builtin_clzll(v)] = v, pre[63 - __builtin_clzll(v)] = p;
  }
  cantor[0] = 1;
  for (int i = 1; i < 22; i++) {
    u64 v = cantor[i - 1], p = 0;
    while (v) { int b = 63 - __builtin_clzll(v); if (!img[b]) abort(); v ^= img[b]; p ^= pre[b]; }
    cantor[i] = p;
  }
  for (int x = 1; x < 2048; x++) { int b = __builtin_ctz(x); om_lo[x] = om_lo[x & (x - 1)] ^ cantor[b]; om_hi[x] = om_hi[x & (x - 1)] ^ cantor[11 + b]; }
}
// a holds 2^lk rows of wd words (a multiple of 8): coefficients in the basis B. On return row x holds the values at omega(base + x).
static void ntt(u64 *a, int lk, size_t wd, u32 base) {
  if (!lk) return;
  size_t h = wd << (lk - 1); V t = _mm512_set1_epi64(omega(base >> (lk - 1)));
  for (size_t i = 0; i < h; i += 8) { V hi = VL(a + h + i), lo = vx(VL(a + i), vkmul(hi, t)); VS(a + i, lo); VS(a + h + i, vx(hi, lo)); }
  ntt(a, lk - 1, wd, base); ntt(a + h, lk - 1, wd, base + (1u << (lk - 1)));
}
