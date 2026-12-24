// gates.h: the gates of Part 1, on bytes of GF(256) and on elements of K, and extensions of polynomials from point to point
#pragma once
#include "slot.h"

// ---------------------------------------------------------------- one byte plane: 25 vectors, byte z of vector l is entry 64 l + z
AI V rotate(V a, int r) { return r & 63 ? permb(ROT[r & 63], a) : a; }
#define NEXT(i, d) ((i) / 5 * 5 + ((i) + (d)) % 5)
AI void linear(const V* A, long s, V* B, long t) {                       // L
  V C[5]; UN for (int x = 0; x < 5; x++) C[x] = vx3(vx3(A[x * s], A[(x + 5) * s], A[(x + 10) * s]), A[(x + 15) * s], A[(x + 20) * s]);
  UN for (int x = 0; x < 5; x++) { V D = vx(rotate(C[(x + 1) % 5], 1), C[(x + 4) % 5]); UN for (int y = 0; y < 5; y++) B[PIx(x, y) * t] = rotate(vx(A[(x + 5 * y) * s], D), RHO[x + 5 * y]); }
}
AI void linear_inverse(const V* B, long s, V* A) {                       // L^-1; the inverse of theta is a product of its squares
  V P[5], C[5]; UN for (int x = 0; x < 5; x++) UN for (int y = 0; y < 5; y++) A[x + 5 * y] = rotate(B[PIx(x, y) * s], 64 - RHO[x + 5 * y]);
  UN for (int x = 0; x < 5; x++) P[x] = vx3(vx3(A[x], A[x + 5], A[x + 10]), A[x + 15], A[x + 20]);
  UN for (int x = 0; x < 5; x++) C[x] = vx3(P[x], P[(x + 2) % 5], P[(x + 3) % 5]);
  UN for (int i = 0; i < 6; i++) { V D[5]; UN for (int x = 0; x < 5; x++) D[x] = vx3(C[x], C[(x + 80 - (1 << i)) % 5], rotate(C[(x + (1 << i)) % 5], 1 << i)); UN for (int x = 0; x < 5; x++) C[x] = D[x]; }
  UN for (int l = 0; l < 25; l++) A[l] = vx3(A[l], P[l % 5], C[l % 5]);
}
#define BIT_WEIGHTS _mm512_set1_epi64(0x8040201008040201ULL)
// Byte 8 l + o of the result is the sum over u of 2^u A[l][8 o + u]: on bits, the bytes of eight lanes
AI V pack8(const V* A) {
  V t[8]; UN for (int i = 0; i < 8; i++) t[i] = gm(A[i], BIT_WEIGHTS);
  UN for (int i = 0; i < 4; i++) t[i] = vx(_mm512_shldi_epi64(t[i + 4], t[i], 32), _mm512_mask_blend_epi32(0xaaaa, t[i], t[i + 4]));
  UN for (int i = 0; i < 2; i++) t[i] = vx(_mm512_shldi_epi32(t[i + 2], t[i], 16), _mm512_mask_blend_epi16(0xaaaaaaaa, t[i], t[i + 2]));
  return permb(PT, vx(_mm512_shldi_epi16(t[1], t[0], 8), _mm512_mask_blend_epi8(0xaaaaaaaaaaaaaaaaULL, t[0], t[1])));
}
// o[0], o[1]: lanes 0-15; o[2]: the capacity; o[3]: lane 16, its byte i at byte 8 i
AI void pack(const V* A, V* o) {
  o[0] = pack8(A); o[1] = pack8(A + 8); o[2] = pack8(A + 17);
  V t = gm(A[16], BIT_WEIGHTS); t = vx(t, _mm512_srli_epi64(t, 32)); t = vx(t, _mm512_srli_epi64(t, 16)); o[3] = vx(t, _mm512_srli_epi64(t, 8));
}
AI void chi8(const V* B, V* A) { UN for (int i = 0; i < 25; i++) A[i] = vx3(B[i], B[NEXT(i, 2)], gm(B[NEXT(i, 1)], B[NEXT(i, 2)])); }
// Fw of a row whose round constants are k[0..2]
NI void forward8(const V* __restrict x, const V* k, V* __restrict o) {
  V A[25], B[25]; UN for (int i = 0; i < 25; i++) A[i] = x[i];
  A[0] = vx(A[0], k[0]); linear(A, 1, B, 1); chi8(B, A); A[0] = vx(A[0], k[1]); linear(A, 1, B, 1); chi8(B, A); A[0] = vx(A[0], k[2]);
  UN for (int i = 0; i < 25; i++) o[i] = A[i];
}
// The packs of Bk(y), plus those of f if Join
template <bool Join> NI void back8(const V* __restrict y, const V* __restrict f, V* __restrict o) {
  V X[25], A[25];
  UN for (int r = 0; r < 25; r += 5) { V c[5]; UN for (int i = 0; i < 5; i++) c[i] = vx3(y[r + i], y[NEXT(r + i, 2)], gm(y[NEXT(r + i, 1)], y[NEXT(r + i, 2)]));
    UN for (int i = 0; i < 5; i++) X[r + i] = vx3(y[r + i], c[(i + 2) % 5], gm(y[NEXT(r + i, 1)], c[(i + 2) % 5])); }
  linear_inverse(X, 1, A); if (Join) { UN for (int i = 0; i < 25; i++) A[i] = vx(A[i], f[i]); } pack(A, o);
}
NI void pack_out(const V* __restrict f, V* __restrict o) { V A[25]; UN for (int i = 0; i < 25; i++) A[i] = f[i]; pack(A, o); }

// ---------------------------------------------------------------- over K. KQ is a KV with one vector of padding
static KV BETA[2], TAU16, BETA16;        // beta_z and beta_(64+z); beta_(8 (z mod 16)); beta_(16 (z mod 8))
static V RC_MASK[4][3], EVERY16, EVERY8;
// The gates as four vectors: Bk symbols 0-63, Fw symbols 0-63, the small ones, and the products
enum { S_BK = 0 /* symbols 64-67, capacity */, S_FW = 8, S_SELECT = 16, S_ONE = 20 };
struct GateValues { KV bk, fw, small, product; };
// symbols and packs of a state given by planes; the eight small values go to lanes at .. at + 7 of small
template <bool Forward> NI void pack_wide(KQ* B, const KQ* k, KV* __restrict main, KV* small, int at) {
  KV hi, cap, lo4, hi4, t;
  V place = _mm512_add_epi8(EVERY16, _mm512_set1_epi8(-16 * at)); u64 m = 15ULL << at;
  for (int p = 0; p < 16; p++) {
    V a[25], r[4];
    if (Forward) { UN for (int i = 0; i < 25; i++) a[i] = B[(i + 25) % 30].p[p]; a[0] = vx(a[0], k->p[p]); } else linear_inverse(B->p + p, 17, a);
    pack(a, r); main->p[p] = permb2(r[0], EVEN, r[1]); hi.p[p] = permb2(r[0], ODD, r[1]); cap.p[p] = r[2];
    lo4.p[p] = _mm512_maskz_permutexvar_epi8(m, place, r[3]); hi4.p[p] = _mm512_maskz_permutexvar_epi8(m, place, _mm512_bsrli_epi128(r[3], 8));
  }
  muly<2>(&hi, &t); ka(main, &t); muly<2>(&hi4, &hi); km(&cap, &TAU16, &t); V s = h16(t.p);
  place = _mm512_add_epi8(place, _mm512_set1_epi8(-64));
  UN for (int p = 0; p < 16; p++) small->p[p] = vx(small->p[p], vx3(lo4.p[p], hi.p[p], _mm512_maskz_permutexvar_epi8(m << 4, _mm512_add_epi8(place, _mm512_set1_epi8(p)), s)));
}
static thread_local KQ SCRATCH[30];
template <bool First> NI void linear_wide(const KQ* A, const KQ* k, KQ* B) {
  for (int p = 0; p < 16; p++) { V a[25]; UN for (int i = 0; i < 25; i++) a[i] = A[First ? i : (i + 25) % 30].p[p]; a[0] = vx(a[0], k->p[p]); linear(a, 1, B->p + p, 17); }
}
// chi, writing each row of five one row earlier (cyclically, in 30 places)
static thread_local const char* AHEAD;       // the next row, fetched meanwhile
AI void chi_wide(KQ* B) { for (int r = 0; r < 25; r += 5) for (int i = 0; i < 5; i++) { if (AHEAD) { UN for (int k = 0; k < 9; k++) _mm_prefetch(AHEAD + 64 * k, _MM_HINT_T1); AHEAD += 576; }
  kmuv(B[r + (i + 1) % 5].p, B[r + (i + 2) % 5].p, B[r + i].p, B[(r + 25) % 30 + i].p); } }
NI void forward_wide(const KQ* __restrict x, KV* main, KV* small) {
  KQ *B = SCRATCH, k[3];
  for (int p = 0; p < 16; p++) { V s = x[25].p[p]; UN for (int e = 0; e < 3; e++) { V r = ZV; UN for (int i = 0; i < 4; i++) r = _mm512_ternarylogic_epi64(r, RC_MASK[i][e], permb(_mm512_set1_epi8(i), s), 0x78); k[e].p[p] = r; } }
  linear_wide<true>(x, k, B); chi_wide(B); linear_wide<false>(B, k + 1, B); chi_wide(B); pack_wide<true>(B, k + 2, main, small, S_FW);
}
NI void back_wide(const KQ* __restrict y, KV* main, KV* small) {
  KQ *X = SCRATCH, c;
  for (int r = 0; r < 25; r += 5) for (int i = 0; i < 5; i++) { kmuv(y[r + (i + 3) % 5].p, y[r + (i + 4) % 5].p, y[r + (i + 2) % 5].p, c.p); kmuv(y[r + (i + 1) % 5].p, c.p, y[r + i].p, X[r + i].p); }
  pack_wide<false>(X, 0, main, small, S_BK);
}
// The four packs of (first + second 64 bytes of Bk), times the selector, into lanes S_SELECT ..
inline void select_wide(const KV* bk, K selector, KV* small) {
  KV t, u; UN for (int p = 0; p < 16; p++) t.p[p] = vx(bk->p[p], _mm512_shuffle_i64x2(bk->p[p], bk->p[p], 0x4e));
  km(&t, &BETA16, &u);
  UN for (int p = 0; p < 16; p++) { V y = u.p[p]; y = vx(y, _mm512_srli_epi64(y, 32)); y = vx(y, _mm512_srli_epi64(y, 16)); y = vx(y, _mm512_srli_epi64(y, 8));
    t.p[p] = _mm512_maskz_permutexvar_epi8(15ULL << S_SELECT, EVERY8, y); }
  kms(&t, selector, &u); ka(small, &u);
}
inline void gates_wide(const KQ* x, GateValues& g) {
  k0(&g.small); forward_wide(x, &g.fw, &g.small); back_wide(x, &g.bk, &g.small); select_wide(&g.bk, kget((const KV*)(x + 25), 20), &g.small);
  kset(&g.small, S_ONE, K1); KV t; km((const KV*)x, (const KV*)(x + 1), &t); kmask(&t, (1ULL << 46) - 1, &g.product);
}
// Between the list of the 196 gates and the four vectors
inline void to_list(const GateValues& g, K* o) {
  K s[64]; kv2aos(&g.small, s); o[G_ONE] = s[S_ONE]; kv2aos(&g.bk, o + G_BK); memcpy(o + G_BK + 64, s + S_BK, 128); kv2aos(&g.fw, o + G_FW); memcpy(o + G_FW + 64, s + S_FW, 128);
  from_kv(&g.product, 46, o + G_PRODUCT); memcpy(o + G_SELECT, s + S_SELECT, 64); o[G_ZERO] = K0;
}
inline void from_list(const K* l, GateValues& g) {
  K s[64] = {}; s[S_ONE] = l[G_ONE]; memcpy(s + S_BK, l + G_BK + 64, 128); memcpy(s + S_FW, l + G_FW + 64, 128); memcpy(s + S_SELECT, l + G_SELECT, 64);
  aos2kv(s, &g.small); aos2kv(l + G_BK, &g.bk); aos2kv(l + G_FW, &g.fw); to_kv(l + G_PRODUCT, 46, &g.product);
}
// All gates on a vector of K^1621
inline void gates(const KV* v, K* o) { static thread_local KQ x[LANES]; for (int i = 0; i < LANES; i++) *(KV*)(x + i) = v[i]; GateValues g; gates_wide(x, g); to_list(g, o); }

// ---------------------------------------------------------------- polynomials over B with 64 lanes: entry i is the pair a[2 i], a[2 i + 1]
NI void transform(V* a, int m, int base, bool inverse) {
  for (int j = 0; j < m; j++) { int k = inverse ? j : m - 1 - j;
    for (int s = 0; s < 1 << m; s += 2 << k) { int q = (base + s) >> (k + 1); BM t = TW[q];
      for (V *x = a + 2 * s, *y = x + (2 << k), *e = y; x < e; x += 2, y += 2) { V l = x[0], h = x[1], c = y[0], d = y[1];
        if (inverse) c = vx(c, l), d = vx(d, h);
        if (q < 128) l = vx(l, af(c, t.a)), h = vx(h, af(d, t.a)); else bma(c, d, t, l, h);
        if (!inverse) c = vx(c, l), d = vx(d, h);
        x[0] = l; x[1] = h; y[0] = c; y[1] = d; } } }
}
inline void transform128(V* a, int base, bool inverse) {
  if (inverse && base < 512) return pi128(a, 2, a, base);
  if (!inverse && base < 2048) { V t[256]; up16<0>(a, t, base); return lo8x<0>(t, a, 2, base, 16); }
  transform(a, 7, base, inverse);
}
inline void transform_any(V* a, int m, int base, bool inverse) {
  if (m < 7) return transform(a, m, base, inverse);
  if (inverse) for (int i = 0; i < 1 << m; i += 128) transform128(a + 2 * i, base + i, true);
  for (int j = 7; j < m; j++) { int k = inverse ? j : m + 6 - j;
    for (int s = 0; s < 1 << m; s += 2 << k) { BM t = TW[(base + s) >> (k + 1)];
      for (V *x = a + 2 * s, *y = x + (2 << k), *e = y; x < e; x += 2, y += 2) { V l = x[0], h = x[1], c = y[0], d = y[1];
        if (inverse) c = vx(c, l), d = vx(d, h); bma(c, d, t, l, h); if (!inverse) c = vx(c, l), d = vx(d, h);
        x[0] = l; x[1] = h; y[0] = c; y[1] = d; } } }
  if (!inverse) for (int i = 0; i < 1 << m; i += 128) transform128(a + 2 * i, base + i, false);
}
// The first r values on the 2^k points from base, of a polynomial with 2^k coefficients; t is overwritten
inline void first_values(V* t, int k, int base, int r) {
  for (; k && r <= 1 << (k - 1);) { k--; BM m = TW[base >> (k + 1)]; for (int i = 0; i < 2 << k; i += 2) bma(t[(2 << k) + i], t[(2 << k) + i + 1], m, t[i], t[i + 1]); }
  transform_any(t, k, base, false);
}
// Values at base .. base + n - 1 to coefficients, n <= 512
inline void interpolate(V* a, int n, int base = 0) {
  int k = 31 - __builtin_clz(n), h = 1 << k, r = n - h; transform_any(a, k, base, true); if (!r) return;
  V t[512]; memcpy(t, a, 128 * h); first_values(t, k, base + h, r);
  V* b = a + 2 * h; for (int i = 0; i < 2 * r; i++) b[i] = vx(b[i], t[i]);
  interpolate(b, r, base + h);
  BM m = TW[base >> (k + 1)]; if (base) for (int i = 0; i < 2 * r; i += 2) bma(b[i], b[i + 1], m, a[i], a[i + 1]);
}
// The values at the 128 points from base, of a polynomial with d coefficients c
inline void coset128(const V* c, int d, int base, V* t) {
  for (int i = 0; i < 256; i++) t[i] = i < 2 * d ? c[i] : ZV;
  u16 X[8]; x_basis_b(base >> 7, 8, X);
  for (int g = 1; 128 * g < d; g++) if (X[g]) { BM m = bm(X[g]); for (int i = 0, e = 2 * std::min(128, d - 128 * g); i < e; i += 2) bma(c[256 * g + i], c[256 * g + i + 1], m, t[i], t[i + 1]); }
  transform128(t, base, false);
}
// The pairs s[x stride], x < d, are values of a polynomial of degree below d; fills in those for d <= x < n
inline void extend(V* s, long stride, int d, int n) {
  if (n <= d) return;
  V c[1280], t[256]; for (int x = 0; x < d; x++) c[2 * x] = s[x * stride], c[2 * x + 1] = s[x * stride + 1];
  interpolate(c, d);
  for (int b = d & ~127; b < n; b += 128) { coset128(c, d, b, t); for (int x = std::max(b, d), e = std::min(n, b + 128); x < e; x++) s[x * stride] = t[2 * (x - b)], s[x * stride + 1] = t[2 * (x - b) + 1]; }
}
template <class T> inline void extend_kv(T* a, int d, int n) { for (int p = 0; p < 16; p += 2) extend(a->p + p, sizeof(T) / 64, d, n); }
// The same for plain elements, and the values at 0 .. n - 1 from d coefficients
inline void evaluate(const K* c, int d, int n, K* o) {
  int k = 0; while (1 << k < d) k++;
  Ks t(1 << k); for (int b = 0; b < n; b += 1 << k) { std::fill(t.begin(), t.end(), K0); memcpy(t.data(), c, 16 * d); knb(t.data(), k, b, 0); memcpy(o + b, t.data(), 16 * std::min(1 << k, n - b)); }
}
inline void extend(K* a, int d, int n) { Ks c(a, a + d); interpolate(c.data(), d); evaluate(c.data(), d, n, a); }

// o[k] += the sum over i of w_i (bit k of x_i), k < 128
NI void bit_sums(const KV* x, const KV* w, KV* o) { alignas(64) u64 m[16][8]; for (int p = 0; p < 16; p++) VS(m[p], LinearMap::matrices(w->p[p]));
  for (int h = 0; h < 2; h++) { V a[8], b[8]; UN for (int p = 0; p < 8; p++) a[p] = t8(x->p[8 * h + p]); tq8(a, b);
    for (int q = 0; q < 16; q++) { V s = o[h].p[q]; UN for (int i = 0; i < 8; i += 2) s = vx3(s, af(b[i], m[q][i]), af(b[i + 1], m[q][i + 1])); o[h].p[q] = s; } } }
// The transform on plain elements, four to a vector, at points below 256
NI void transform4(K* a, int m, int base, bool inverse) {
  for (int j = 0; j < m; j++) { int k = inverse ? j : m - 1 - j;
    if (k < 2) { V swap = k ? _mm512_set_epi64(3, 2, 1, 0, 7, 6, 5, 4) : _mm512_set_epi64(5, 4, 7, 6, 1, 0, 3, 2); u8 hi = k ? 0xf0 : 0xcc;
      for (int s = 0; s < 1 << m; s += 4) { V x = VL(a + s), t = k ? _mm512_set1_epi8(WB[(base + s) >> 1]) : _mm512_inserti64x4(_mm512_set1_epi8(WB[base + s]), _mm256_set1_epi8(WB[base + s + 2]), 1);
        if (inverse) x ^= _mm512_maskz_permutexvar_epi64(hi, swap, x); x ^= gm(t, _mm512_maskz_permutexvar_epi64(~hi, swap, x)); if (!inverse) x ^= _mm512_maskz_permutexvar_epi64(hi, swap, x); VS(a + s, x); } }
    else for (int s = 0; s < 1 << m; s += 2 << k) { V t = _mm512_set1_epi8(WB[(base + s) >> k]);
      for (int i = s; i < s + (1 << k); i += 4) { V x = VL(a + i), y = VL(a + i + (1 << k)); if (inverse) y ^= x; x ^= gm(t, y); if (!inverse) y ^= x; VS(a + i, x); VS(a + i + (1 << k), y); } } } }
// 128 coefficients to the values at 256 points
inline void values256(const KV* c, KV* o) { K a[256]; from_kv(c, 128, a); memcpy(a + 128, a, 2048); transform4(a, 7, 0, false); transform4(a + 128, 7, 128, false); to_kv(a, 256, o); }

inline void gates_init() {
  static bool done; if (done) return; done = true; base_init();
  EVERY16 = byte_vector([](int i) { return 16 * i; }); EVERY8 = byte_vector([](int i) { return 8 * (i - S_SELECT) & 63; });
  for (int s = 0; s < 4; s++) for (int e = 0; e < 3; e++) RC_MASK[s][e] = _mm512_movm_epi8(RCi(3 * s + e));
  for (int j = 0; j < 128; j++) kset(BETA + (j >> 6), j & 63, beta(j));
  for (int z = 0; z < 64; z++) kset(&TAU16, z, beta(8 * (z & 15))), kset(&BETA16, z, beta(16 * (z & 7)));
}
