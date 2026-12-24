// Vector kernels of the prover: transposes, maps from bits to words, and sums of products.
#ifdef _OPENMP
#include <omp.h>
#else
#define omp_get_thread_num() 0
#define omp_get_max_threads() 1
#define omp_get_num_threads() 1
#define omp_set_num_threads(n)
#endif
#define BC(x) _mm512_set1_epi64(x)
// the matrix m, read from memory, applied to each byte of x
#define AFM(x, m) ({ V r_; __asm__("vgf2p8affineqb $0, %2%{1to8%}, %1, %0" : "=v"(r_) : "v"(x), "m"(m)); r_; })
static V PBR, PZ;   // byte permutations: for the bit transpose, and for writing 64 words in order
static void kernels_init(void) {
  u8 a[64], b[64], c[64];
  for (int q = 0; q < 8; q++) for (int k = 0; k < 8; k++) a[8 * q + k] = 8 * k + q, b[8 * q + 7 - k] = 8 * k + q, c[8 * q + k] = 8 * k + 4 * (q & 1) + q / 2;
  PM = VL(a); PBR = VL(b); PZ = VL(c);
}
// eight lanes of 64 bits -> 64 bytes: bit i of byte z is bit z of lane i
AI V bit_t(V x) { return AF(BC(0x8040201008040201), _mm512_permutexvar_epi8(PBR, x)); }
// byte (q, b) of p[o] -> byte (q, o) of p[b]
AI void tr8(V *p) {
  V a[8], b[8];
  U_ for (int i = 0; i < 4; i++) a[i] = _mm512_unpacklo_epi8(p[2 * i], p[2 * i + 1]), a[4 + i] = _mm512_unpackhi_epi8(p[2 * i], p[2 * i + 1]);
  U_ for (int h = 0; h < 2; h++) U_ for (int i = 0; i < 2; i++) b[4 * h + i] = _mm512_unpacklo_epi16(a[4 * h + 2 * i], a[4 * h + 2 * i + 1]), b[4 * h + 2 + i] = _mm512_unpackhi_epi16(a[4 * h + 2 * i], a[4 * h + 2 * i + 1]);
  U_ for (int h = 0; h < 2; h++) U_ for (int i = 0; i < 2; i++) a[4 * h + 2 * i] = _mm512_unpacklo_epi32(b[4 * h + 2 * i], b[4 * h + 2 * i + 1]), a[4 * h + 2 * i + 1] = _mm512_unpackhi_epi32(b[4 * h + 2 * i], b[4 * h + 2 * i + 1]);
  U_ for (int i = 0; i < 4; i++) p[2 * i] = UL(a[i], a[4 + i]), p[2 * i + 1] = UH(a[i], a[4 + i]);
}
// the 16 matrices that send a byte to the sum of w[k] over its bits k
AI void mats(u64 M[16], const F w[8]) {
  E e; U_ for (int k = 0; k < 8; k++) ep(&e, k, w[k]);
  const V id = BC(0x0102040810204080);
  VS(M, AF(id, _mm512_permutexvar_epi8(PBR, e.l))); VS(M + 8, AF(id, _mm512_permutexvar_epi8(PBR, e.h)));
}
typedef struct { u64 l, h, x; } K3;   // a constant factor, with the sum of its halves
AI K3 k3(F a) { return (K3){a[0], a[1], a[0] ^ a[1]}; }
AI void mack(Ac *c, E a, K3 k) { V x = vx(a.l, a.h), l = BC(k.l), h = BC(k.h), m = BC(k.x);
  c->l0 = vx(c->l0, CL(a.l, l, 0)); c->l1 = vx(c->l1, CL(a.l, l, 0x11)); c->h0 = vx(c->h0, CL(a.h, h, 0)); c->h1 = vx(c->h1, CL(a.h, h, 0x11)); c->m0 = vx(c->m0, CL(x, m, 0)); c->m1 = vx(c->m1, CL(x, m, 0x11)); }
AI E emk(E a, K3 k) { V x = vx(a.l, a.h), l = BC(k.l), h = BC(k.h), m = BC(k.x); return red((Ac){CL(a.l, l, 0), CL(a.l, l, 0x11), CL(a.h, h, 0), CL(a.h, h, 0x11), CL(x, m, 0), CL(x, m, 0x11)}); }
AI E emk2(E a, K3 k, E b, K3 j) { V x = vx(a.l, a.h), y = vx(b.l, b.h);
  return red((Ac){vx(CL(a.l, BC(k.l), 0), CL(b.l, BC(j.l), 0)), vx(CL(a.l, BC(k.l), 0x11), CL(b.l, BC(j.l), 0x11)), vx(CL(a.h, BC(k.h), 0), CL(b.h, BC(j.h), 0)),
    vx(CL(a.h, BC(k.h), 0x11), CL(b.h, BC(j.h), 0x11)), vx(CL(x, BC(k.x), 0), CL(y, BC(j.x), 0)), vx(CL(x, BC(k.x), 0x11), CL(y, BC(j.x), 0x11))}); }
AI void mac2(Ac *c, E a, E b, E d, E e) { V x = vx(a.l, a.h), y = vx(b.l, b.h), z = vx(d.l, d.h), w = vx(e.l, e.h);
  c->l0 = vx3(c->l0, CL(a.l, b.l, 0), CL(d.l, e.l, 0)); c->l1 = vx3(c->l1, CL(a.l, b.l, 0x11), CL(d.l, e.l, 0x11)); c->h0 = vx3(c->h0, CL(a.h, b.h, 0), CL(d.h, e.h, 0));
  c->h1 = vx3(c->h1, CL(a.h, b.h, 0x11), CL(d.h, e.h, 0x11)); c->m0 = vx3(c->m0, CL(x, y, 0), CL(z, w, 0)); c->m1 = vx3(c->m1, CL(x, y, 0x11), CL(z, w, 0x11)); }
AI E eswap(E a, int d) { V i = vx(_mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0), BC(d)); return (E){_mm512_permutexvar_epi64(i, a.l), _mm512_permutexvar_epi64(i, a.h)}; }
static E eload(const F *w) { E e; for (int k = 0; k < 8; k++) ep(&e, k, w[k]); return e; }
// the new value of a quadratic with values g0, g1 at 0, 1 and leading coefficient q
AI E equad(E g0, E g1, E q, F y) { return ex(g0, emk2(ex(g0, g1), k3(y), q, k3(fx(y, fs(y))))); }

// arrays of words, four at a time; arrays have room for a multiple of four
#define B4(x) _mm512_broadcast_i32x4(x)
typedef struct { V l, h, m; } D3;
AI void dmac(D3 *c, V x, V y) { c->l = vx(c->l, CL(x, y, 0)); c->h = vx(c->h, CL(x, y, 0x11)); c->m = vx3(c->m, CL(x, y, 1), CL(x, y, 0x10)); }
AI V dred(D3 c) { return vred(vx(c.l, _mm512_bslli_epi128(c.m, 8)), vx(c.h, _mm512_bsrli_epi128(c.m, 8))); }
#define D0 ((D3){ZE, ZE, ZE})
#define COLLECT(x, d) { F y_ = vh(dred(d)); _Pragma("omp critical") x = fx(x, y_); }   // a thread's part of a sum
#define MINE(i) ((int)((i) % omp_get_num_threads()) == omp_get_thread_num())
AI V ld4(const F *a, long i, long n) { return i + 4 <= n ? VL(a + i) : _mm512_maskz_loadu_epi64((1 << 2 * (n - i)) - 1, a + i); }
AI void st4(F *a, long i, long n, V x) { if (i + 4 <= n) VS(a + i, x); else _mm512_mask_storeu_epi64(a + i, (1 << 2 * (n - i)) - 1, x); }
static F dot(const F *a, const F *b, long n) { D3 c = D0; for (long i = 0; i < n; i += 4) dmac(&c, ld4(a, i, n), ld4(b, i, n)); return vh(dred(c)); }
static void scale(F *o, const F *a, F x, long n) { V y = B4(x); for (long i = 0; i < n; i += 4) st4(o, i, n, vm(ld4(a, i, n), y)); }
static void axpy(F *o, const F *a, F x, long n) { V y = B4(x); for (long i = 0; i < n; i += 4) st4(o, i, n, vx(ld4(o, i, n), vm(ld4(a, i, n), y))); }
AI void fold2(F *o, const F *a, const F *b, F x, long n) { V y = B4(x); for (long i = 0; i < n; i += 4) { V u = ld4(a, i, n); st4(o, i, n, vx(u, vm(vx(u, ld4(b, i, n)), y))); } }
// the two coefficients of a sum round on halves (u0, u1), (w0, w1)
AI void sum2(D3 *c0, D3 *c2, const F *u0, const F *u1, const F *w0, const F *w1, long n) {
  for (long i = 0; i < n; i += 4) { V a = ld4(u0, i, n), b = ld4(w0, i, n); dmac(c0, a, b); dmac(c2, vx(a, ld4(u1, i, n)), vx(b, ld4(w1, i, n))); } }
static void eqv(const F *r, int n, F *o) { o[0] = F1; for (int t = 0; t < n; t++) { long h = 1l << t; scale(o + h, o, r[t], h); for (long i = 0; i < h; i++) o[i] = fx(o[i], o[h + i]); } }

// T[block][item][group] holds bits of eight slots (bit_t); out[item][z] = sum over slots of eq(r, slot) times bit z
static void fold_slots(const V *T, long items, const Format *f, const F *r, F (*out)[64]) {
  int gpb = f->n < 128 ? f->n / 8 : 16, ng = f->n / 8; u64 (*M)[16] = mem(128 * ng); F *e = mem(16l << f->LN); eqv(r, f->LN, e);
  for (int g = 0; g < ng; g++) mats(M[g], e + 8 * g);
#pragma omp parallel for schedule(static)
  for (long i = 0; i < items; i++) {
    V a[16]; U_ for (int o = 0; o < 16; o++) a[o] = ZE;
    for (int b = 0; b < f->blk; b++) { const V *s = T + (b * items + i) * gpb; u64 (*m)[16] = M + 16 * b;
      if (i + 2 < items) for (int g = 0; g < gpb; g++) __builtin_prefetch(s + 2 * gpb + g);
      for (int g = 0; g < gpb; g += 2) { V x = s[g], y = s[g + 1]; U_ for (int o = 0; o < 16; o++) a[o] = vx3(a[o], AFM(x, m[g][o]), AFM(y, m[g + 1][o])); } }
    U_ for (int o = 0; o < 16; o++) a[o] = _mm512_permutexvar_epi8(PZ, a[o]);
    tr8(a); tr8(a + 8);
    U_ for (int k = 0; k < 8; k++) VS(out[i] + 8 * k, UL(a[k], a[8 + k])), VS(out[i] + 8 * k + 4, UH(a[k], a[8 + k]));
  }
  free(M); free(e);
}
