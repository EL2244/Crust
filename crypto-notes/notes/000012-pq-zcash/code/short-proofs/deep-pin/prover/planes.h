// planes.h: vectors over F in byte planes. A product of 64 symbols by one constant is P*P GFNI instructions.
#pragma once
#include "field.h"
struct alignas(64) Mat { u64 m[16]; };  // m[o*P+p]: the 8x8 matrix from input plane p to output plane o
inline int NP;                          // planes in use, 3 or 4
inline Mat mat_tab[8][16];
inline void planes_init() {
  NP = (fl->L + 7) / 8; memset(mat_tab, 0, sizeof mat_tab);
  for (int b = 0; b < fl->L; b++) { Mat a{};
    for (int j = 0; j < fl->L; j++) { u32 c = fl->mul(1u << b, 1u << j);
      for (int i = 0; i < fl->L; i++) if (c >> i & 1) a.m[(i / 8) * NP + j / 8] |= 1ULL << (8 * (7 - i % 8) + j % 8); }
    for (int x = 0; x < 16; x++) if (x >> (b % 4) & 1) for (int i = 0; i < 16; i++) mat_tab[b / 4][x].m[i] ^= a.m[i]; }
}
static inline void mat_xor(Mat& o, const Mat& a, const Mat& b) {
  _mm512_store_si512(o.m, _mm512_xor_si512(_mm512_load_si512(a.m), _mm512_load_si512(b.m)));
  _mm512_store_si512(o.m + 8, _mm512_xor_si512(_mm512_load_si512(a.m + 8), _mm512_load_si512(b.m + 8)));
}
static inline void mat_of(Mat& o, u32 c) { V a = _mm512_setzero_si512(), b = a;
  for (int i = 0; i < 8; i++) { const u64* t = mat_tab[i][c >> (4 * i) & 15].m; a = _mm512_xor_si512(a, _mm512_load_si512(t)); b = _mm512_xor_si512(b, _mm512_load_si512(t + 8)); }
  _mm512_store_si512(o.m, a); _mm512_store_si512(o.m + 8, b);
}
inline void mats_of(vec<Mat>& o, const u32* c, size_t n, size_t stride = 1) { o.resize(n); for (size_t i = 0; i < n; i++) mat_of(o[i], c[i * stride]); }
#define AFF(x, q) _mm512_gf2p8affine_epi64_epi8(x, _mm512_set1_epi64(q), 0)
template <int P> static inline __attribute__((always_inline)) void mac(V* a, const Mat& m, const V* x) {  // a += m x
#pragma GCC unroll 4
  for (int o = 0; o < P; o++) {
    a[o] = _mm512_ternarylogic_epi64(a[o], AFF(x[0], m.m[o * P]), AFF(x[1], m.m[o * P + 1]), 0x96);
    if (P == 3) a[o] = _mm512_xor_si512(a[o], AFF(x[2], m.m[o * P + 2]));
    else a[o] = _mm512_ternarylogic_epi64(a[o], AFF(x[2], m.m[o * P + 2]), AFF(x[3], m.m[o * P + 3]), 0x96); }
}
// out[0..63] += sum_i m[i] * src_i[0..63], where src_i starts at src + i*step; sp and op are the distances between planes.
template <int P> static void combine_p(u8* out, size_t op, const Mat* m, long n, const u8* src, long step, size_t sp) {
  V a[P], x[P]; for (int p = 0; p < P; p++) a[p] = _mm512_loadu_si512(out + p * op);
  for (long i = 0; i < n; i++, src += step) { for (int p = 0; p < P; p++) x[p] = _mm512_loadu_si512(src + p * sp); mac<P>(a, m[i], x); }
  for (int p = 0; p < P; p++) _mm512_storeu_si512(out + p * op, a[p]);
}
inline void combine(u8* out, size_t op, const Mat* m, long n, const u8* src, long step, size_t sp) { (NP == 3 ? combine_p<3> : combine_p<4>)(out, op, m, n, src, step, sp); }

struct Planes {  // n symbols, with 64 zero symbols of margin before and after
  size_t n = 0, sp = 0; vec<u8> d;
  Planes() {}
  explicit Planes(size_t n_) : n(n_), sp((n_ + 63) / 64 * 64 + 128), d(sp * NP, 0) {}
  Planes(const u32* s, size_t n_, size_t stride = 1) : Planes(n_) { for (size_t i = 0; i < n; i++) set(i, s[i * stride]); }
  u8* at(long i) { return d.data() + 64 + i; }
  const u8* at(long i) const { return d.data() + 64 + i; }
  void set(size_t i, u32 x) { for (int p = 0; p < NP; p++) at(i)[p * sp] = x >> (8 * p); }
  u32 get(size_t i) const { u32 x = 0; for (int p = 0; p < NP; p++) x |= (u32)at(i)[p * sp] << (8 * p); return x; }
  vec<u32> syms(size_t c) const { vec<u32> s(c); for (size_t i = 0; i < c; i++) s[i] = get(i); return s; }
  void add(const Planes& b, size_t shift, size_t from, size_t c) { for (int p = 0; p < NP; p++) { u8* x = at(shift) + p * sp; const u8* y = b.at(from) + p * b.sp; for (size_t i = 0; i < c; i++) x[i] ^= y[i]; } }
};
// out += a * b for polynomials, a given by its matrices; out has room for the product.
inline void convolve(Planes& out, const vec<Mat>& a, const Planes& b) {
  long na = a.size(), nb = b.n;
  for (long o = 0; o < na + nb - 1; o += 64) { long lo = std::max(0L, o - (nb - 1)), hi = std::min(na - 1, o + 63);
    combine(out.at(o), out.sp, &a[lo], hi - lo + 1, b.at(o - lo), -1, b.sp); }
}
// A table of r vectors of n symbols, and the combinations sum_i c_i row_i.
struct Table { size_t r, n, np; vec<u8> d;
  Table(size_t r_, size_t n_) : r(r_), n(n_), np((n_ + 63) / 64 * 64), d(r_ * np * NP, 0) {}
  void set(size_t i, size_t j, u32 x) { u8* q = &d[((j / 64) * r + i) * 64 * NP + j % 64]; for (int p = 0; p < NP; p++) q[64 * p] = x >> (8 * p); }
  Planes mix(const vec<Mat>& c) const { Planes o(n); for (size_t j = 0; j < np; j += 64) combine(o.at(j), o.sp, c.data(), r, &d[j * r * NP], 64 * NP, 64); return o; }
};

// The pin's field K0 = F[X]/(a sparse polynomial over GF(2) of degree t, coprime to L).
struct BigField { int t; vec<int> low;
  explicit BigField(int t_) : t(t_), low(gf2::sparse_irreducible(t_, t_ / 4)) { assert(std::__gcd(t, fl->L) == 1); }
  Planes mul(const vec<Mat>& a, const Planes& b) const { Planes w(2 * t), h(t), o(t); convolve(w, a, b);
    for (int pass = 0; pass < 2; pass++) { h = Planes(t); h.add(w, 0, t, t); w.add(h, t, 0, t); for (int e : low) w.add(h, e, 0, t); }
    o.add(w, 0, 0, t); return o; }
  Planes mul(const Planes& a, const Planes& b) const { vec<Mat> m; vec<u32> s = a.syms(t); mats_of(m, s.data(), t); return mul(m, b); }
  Planes inv(const Planes& x) const {  // extended Euclid; x is not zero
    Planes a(t + 65), b(t + 65), u(t + 65), v(t + 65); a.set(t, 1); for (int e : low) a.set(e, 1); b.add(x, 0, 0, t); v.set(0, 1);
    int da = t, db = t - 1, lu = 0, lv = 1; while (db >= 0 && !b.get(db)) db--;
    while (db > 0) { u32 lead = fl->inv(b.get(db));
      for (; da >= db; da--) { u32 c = a.get(da); if (!c) continue; Mat m; mat_of(m, fl->mul(c, lead)); int s = da - db;
        for (int j = 0; j <= db; j += 64) combine(a.at(s + j), a.sp, &m, 1, b.at(j), 0, b.sp);
        for (int j = 0; j < lv; j += 64) combine(u.at(s + j), u.sp, &m, 1, v.at(j), 0, v.sp);
        lu = std::max(lu, s + lv); }
      while (da >= 0 && !a.get(da)) da--;
      std::swap(a, b); std::swap(u, v); std::swap(da, db); std::swap(lu, lv); }
    Planes o(t); Mat m; mat_of(m, fl->inv(b.get(0))); for (int j = 0; j < t; j += 64) combine(o.at(j), o.sp, &m, 1, v.at(j), 0, v.sp); return o; }
};
