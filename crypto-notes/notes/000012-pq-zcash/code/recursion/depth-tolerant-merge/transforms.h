// Products of ring elements over the integers, eight rows at a time. Provers use Float, a
// transform in double precision; deciders use Exact, a transform modulo a 50-bit prime.
// Both take rows of 128 coefficients and give the product modulo X^256 + 1, that is, unreduced.
#pragma once

struct Float {
  static const int LEN = 256, LIMBS = 2, SHIFT = 24;  // 48-bit entries are cut into limbs
  typedef double Word;
  struct alignas(64) Spec {
    __m512d v[256];
  };
  typedef Spec Acc;
  static void forward(const __m512i* x, Spec& s) {
    __m512d y[128];
    for (int l = 0; l < D; l++) y[l] = _mm512_cvtepi64_pd(x[l]);
    fft<1>(y, s.v, 2), fft<2>(y, s.v + 128, 2);
  }
  static void cells(const i16* w, int i, int end, Spec& s) {  // rows i to i+7, below end
    alignas(64) __m128i x[128];
    rows8(w, i, end, x);
    fft<1>(x, s.v, 2), fft<2>(x, s.v + 128, 2);
  }
  static inline void mac(Acc& acc, const Spec& a, const Spec& b) {
    for (int f = 0; f < 256; f += 2) cmac(acc.v[f], acc.v[f + 1], a.v[f], a.v[f + 1], b.v[f], b.v[f + 1]);
  }
  static void times_conjugate(Acc& s, const Spec& a, const Spec& b) {
    for (int f = 0; f < 256; f += 2) {
      __m512d ar = a.v[f], ai = a.v[f + 1], br = b.v[f], bi = b.v[f + 1];
      s.v[f] = ar * br + ai * bi, s.v[f + 1] = ai * br - ar * bi;
    }
  }
  // acc[t] = sum_b s[b] * (eight values of x[t] from 9b on), where point f of x[t] is at x[t] + f * stride
  static void shifted(Acc* acc, const Word* const* x, int stride, const Spec* s, int nb) {
    for (int f = 0; f < 256; f += 2) {
      __m512d re[8], im[8];
      for (int t = 0; t < 8; t++) re[t] = im[t] = _mm512_setzero_pd();
      for (int b = 0; b < nb; b++)
        for (int t = 0; t < 8; t++)
          cmac(re[t], im[t], _mm512_loadu_pd(x[t] + f * stride + 9 * b),
               _mm512_loadu_pd(x[t] + (f + 1) * stride + 9 * b), s[b].v[f], s[b].v[f + 1]);
      for (int t = 0; t < 8; t++) acc[t].v[f] = re[t], acc[t].v[f + 1] = im[t];
    }
  }
  static void inverse(Acc& a, __m512i* out) {
    __m512d o[256];
    inv256(a.v, a.v + 128, o);
    for (int k = 0; k < 256; k++) out[k] = _mm512_cvtpd_epi64(o[k]);
  }
  static void sum_lanes(Acc* acc, int n, Acc& s) {  // lane t of s is the sum of the lanes of acc[t]
    for (int f = 0; f < 256; f++) {
      __m512i x[8];
      for (int t = 0; t < 8; t++) x[t] = t < n ? (__m512i)acc[t].v[f] : _mm512_setzero_si512();
      t88(x);
      s.v[f] = (((__m512d)x[0] + (__m512d)x[1]) + ((__m512d)x[2] + (__m512d)x[3])) +
               (((__m512d)x[4] + (__m512d)x[5]) + ((__m512d)x[6] + (__m512d)x[7]));
    }
  }
};

// With n = 128 the product is reduced modulo X^128 + 1. Results are exact while they stay
// below 2^48 in size, which the deciders' norm tests ensure for limbs of 16 bits.
template <int n> struct Exact {
  static const int LEN = n, LIMBS = 3, SHIFT = 16;
  static const u64 p = (1ULL << 50) - 16383;  // prime, 1 modulo 512
  typedef u64 Word;
  struct alignas(64) Spec {
    __m512i v[n];
  };
  struct alignas(64) Acc {
    __m512i lo[n], hi[n];
  };
  struct Tw {
    u64 w, s;
  };
  static u64 mulp(u64 a, u64 b) { return (U)a * b % p; }
  static u64 powp(u64 a, u64 e) {
    u64 r = 1;
    for (; e; e >>= 1, a = mulp(a, a))
      if (e & 1) r = mulp(r, a);
    return r;
  }
  static Tw tw(u64 w) { return {w, (u64)(((U)w << 52) / p)}; }
  static const Tw* roots() {  // roots in bit-reversed order, their inverses, 2^52 and 1/n
    static Tw t[2 * n + 2];
    if (!t[0].w) {
      u64 g = 2;
      while (powp(g, (p - 1) / 2) == 1) g++;
      u64 psi = powp(g, (p - 1) / (2 * n));
      for (int i = 0; i < n; i++)
        t[i] = tw(powp(psi, brv(i, n))), t[n + i] = tw(powp(psi, 2 * n - brv(i, n)));
      t[2 * n] = tw((1ULL << 52) % p), t[2 * n + 1] = tw(powp(n, p - 2));
    }
    return t;
  }
  static inline __m512i set(u64 x) { return _mm512_set1_epi64(x); }
  static inline __m512i below(__m512i x, u64 m) { return _mm512_min_epu64(x, _mm512_sub_epi64(x, set(m))); }
  static inline __m512i mul(__m512i a, const Tw& t) {  // a below 2^52; the result is below 2p
    __m512i z = _mm512_setzero_si512(), h = _mm512_madd52hi_epu64(z, a, set(t.s));
    return _mm512_and_si512(
        _mm512_madd52lo_epu64(_mm512_madd52lo_epu64(z, a, set(t.w)), h, set((1ULL << 52) - p)),
        set((1ULL << 52) - 1));
  }
  static void forward(const __m512i* x, Spec& s) {
    const Tw* t = roots();
    for (int l = 0; l < D; l++) {
      s.v[l] = _mm512_min_epu64(x[l], _mm512_add_epi64(x[l], set(p)));
      if (n > D) s.v[l + D] = s.v[l];  // the upper half is zero, so the first layer copies
    }
    for (int len = 64, k = n / D; len; len /= 2)
      for (int j = 0; j < n; j += 2 * len, k++)
        for (int i = j; i < j + len; i++) {
          __m512i a = below(s.v[i], 2 * p), b = mul(s.v[i + len], t[k]);
          s.v[i] = _mm512_add_epi64(a, b),
          s.v[i + len] = _mm512_sub_epi64(_mm512_add_epi64(a, set(2 * p)), b);
        }
    for (auto& v : s.v) v = below(below(v, 2 * p), p);
  }
  static void cells(const i16* w, int i, int end, Spec& s) {
    alignas(64) __m128i x[128];
    __m512i y[128];
    rows8(w, i, end, x);
    for (int l = 0; l < D; l++) y[l] = _mm512_cvtepi16_epi64(x[l]);
    forward(y, s);
  }
  static inline void mac(Acc& acc, const Spec& a, const Spec& b) {
    for (int f = 0; f < n; f++) ::mac(acc.lo[f], acc.hi[f], a.v[f], b.v[f]);
  }
  static void times_conjugate(Acc& s, const Spec& a, const Spec& b) {
    for (int f = 0; f < n; f++)
      s.lo[f] = s.hi[f] = _mm512_setzero_si512(), ::mac(s.lo[f], s.hi[f], a.v[f], b.v[n - 1 - f]);
  }
  static void shifted(Acc* acc, const Word* const* x, int stride, const Spec* s, int nb) {
    for (int f = 0; f < n; f++) {
      __m512i lo[8], hi[8];
      for (int t = 0; t < 8; t++) lo[t] = hi[t] = _mm512_setzero_si512();
      for (int b = 0; b < nb; b++)
        for (int t = 0; t < 8; t++)
          ::mac(lo[t], hi[t], _mm512_loadu_si512(x[t] + f * stride + 9 * b), s[b].v[f]);
      for (int t = 0; t < 8; t++) acc[t].lo[f] = lo[t], acc[t].hi[f] = hi[t];
    }
  }
  static inline __m512i reduce(__m512i lo, __m512i hi) {  // lo + 2^52 hi, for at most 2^11 products
    hi = _mm512_add_epi64(hi, _mm512_srli_epi64(lo, 52));
    lo = _mm512_and_si512(lo, set((1ULL << 52) - 1));
    __m512i top = mul(mul(_mm512_srli_epi64(hi, 52), roots()[2 * n]), roots()[2 * n]);
    __m512i mid = mul(_mm512_and_si512(hi, set((1ULL << 52) - 1)), roots()[2 * n]);
    return below(_mm512_add_epi64(below(_mm512_add_epi64(top, mid), 2 * p), mul(lo, tw1())), 2 * p);
  }
  static const Tw& tw1() {
    static Tw t = tw(1);
    return t;
  }
  static void reduce(const Acc& a, Spec& s) {
    for (int f = 0; f < n; f++) s.v[f] = below(reduce(a.lo[f], a.hi[f]), p);
  }
  static void inverse(Acc& a, __m512i* v) {
    const Tw* t = roots() + n;
    for (int f = 0; f < n; f++) v[f] = reduce(a.lo[f], a.hi[f]);
    for (int len = 1; len < n; len *= 2)
      for (int j = 0, k = n / (2 * len); j < n; j += 2 * len, k++)
        for (int i = j; i < j + len; i++) {
          __m512i x = v[i], y = v[i + len];
          v[i] = below(_mm512_add_epi64(x, y), 2 * p);
          v[i + len] = mul(_mm512_sub_epi64(_mm512_add_epi64(x, set(2 * p)), y), t[k]);
        }
    for (int f = 0; f < n; f++) {
      __m512i x = below(mul(v[f], roots()[2 * n + 1]), p);
      v[f] = _mm512_mask_sub_epi64(x, _mm512_cmpgt_epu64_mask(x, set(p / 2)), x, set(p));
    }
  }
  static void sum_lanes(Acc* acc, int cnt, Acc& s) {
    for (int f = 0; f < n; f++) {
      __m512i x[8], sum = _mm512_setzero_si512();
      for (int t = 0; t < 8; t++) x[t] = t < cnt ? reduce(acc[t].lo[f], acc[t].hi[f]) : sum;
      t88(x);
      for (int t = 0; t < 8; t++) sum = _mm512_add_epi64(sum, x[t]);
      s.lo[f] = sum, s.hi[f] = _mm512_setzero_si512();
    }
  }
};
template <class A> static void clear(A& a) { memset((void*)&a, 0, sizeof a); }
// out[t][k]: coefficient k of the sum over the lanes of acc[t], for t < n <= 8
template <class T> static void lane_sums(typename T::Acc* acc, int n, i64 (*out)[T::LEN]) {
  static typename T::Acc s;
  __m512i o[T::LEN];
  T::sum_lanes(acc, n, s), T::inverse(s, o);
  for (int k = 0; k < T::LEN; k++)
    for (int t = 0; t < n; t++) out[t][k] = o[k][t];
}
// Transforms of public rows with centered entries, whole or cut into limbs.
template <class T> struct RowSpectra {
  int limbs = 1;
  typename T::Spec* s = 0;  // s[block * limbs + limb]
  void init(const i64* a, int rows, bool cut) {
    limbs = cut ? T::LIMBS : 1;
    int nb = (rows + 7) / 8;
    s = alc<typename T::Spec>((size_t)nb * limbs);
    for (int b = 0; b < nb; b++) {
      __m512i x[3][128];
      for (int l = 0; l < D; l++)
        for (int t = 0; t < 8; t++) {
          i64 v = 8 * b + t < rows ? a[(size_t)(8 * b + t) * D + l] : 0, half = 1LL << (T::SHIFT - 1);
          for (int L = 0; L < limbs; L++) {
            i64 lo = L + 1 < limbs ? ((v + half) & (2 * half - 1)) - half : v;
            x[L][l][t] = lo, v = (v - lo) >> T::SHIFT;
          }
        }
      for (int L = 0; L < limbs; L++) T::forward(x[L], s[b * limbs + L]);
    }
  }
  void init_field(const u64* a, int rows) {
    vector<i64> c((size_t)rows * D);
    for (size_t i = 0; i < c.size(); i++) c[i] = ce(a[i]);
    init(c.data(), rows, true);
  }
};
// out[r] = sum_b A[r].block(b) * s[b] modulo q
template <class T> static void matrix_times(const RowSpectra<T>* A, int rows, const typename T::Spec* s,
                                            int nb, u64 (*out)[T::LEN]) {
  static typename T::Acc acc[8];
  const int L = T::LIMBS, per = 8 / L;
  for (int r0 = 0; r0 < rows; r0 += per) {
    int n = std::min(per, rows - r0);
    for (int t = 0; t < L * n; t++) clear(acc[t]);
    for (int b = 0; b < nb; b++)
      for (int t = 0; t < L * n; t++) T::mac(acc[t], s[b], A[r0 + t / L].s[L * b + t % L]);
    i64 o[8][T::LEN];
    lane_sums<T>(acc, L * n, o);
    for (int r = 0; r < n; r++)
      for (int k = 0; k < T::LEN; k++) {
        __int128 v = 0;
        for (int t = L - 1; t >= 0; t--) v = (v << T::SHIFT) + o[L * r + t][k];
        out[r0 + r][k] = red((U)(v + ((__int128)q << 40)));
      }
  }
}
