// encode_words.h: kernels of encode.h for 128-bit units: a plane is 8 plain words, products by 64-bit carry-less multiplication
#define VC_ "+x"
#define WORDS
typedef VQ Y;
typedef __m128i F;
enum { SV = 16 / NL };
static void init() {}
AI void top(V *) {}
#define NT_ _mm_stream_si128
struct U {
  F e, o;
};
AI U operator^(U a, U b) { return {a.e ^ b.e, a.o ^ b.o}; }
template <int i> AI U ml(F x, F t) { return {_mm_clmulepi64_si128(x, t, 16 * i), _mm_clmulepi64_si128(x, t, 16 * i + 1)}; }
AI F rd(U p, F a) {
#if defined __aarch64__ && !defined NEON_NO_CLMUL // the high words times x^4 + x^3 + x + 1, twice
  F r = _mm_set1_epi64x(27), x = _mm_clmulepi64_si128(p.e, r, 17), y = _mm_clmulepi64_si128(p.o, r, 17);
  x ^= p.e ^ _mm_clmulepi64_si128(x, r, 17);
  y ^= p.o ^ _mm_clmulepi64_si128(y, r, 17);
  asm("" : "+w"(x), "+w"(y));
  return _mm_unpacklo_epi64(x, y) ^ a;
#endif
  typedef u64 W __attribute__((vector_size(16)));
  W l = (W)_mm_unpacklo_epi64(p.e, p.o) ^ (W)a, h = (W)_mm_unpackhi_epi64(p.e, p.o), g = h >> 60;
  h ^= g ^ g >> 1;
  h ^= h + h;
  return (F)(l ^ h ^ h << 3);
}
AI void cp(V *d, const V *s) { UN for (int i = 0; i < SV; i++) NT_((VI *)d + i, ((VI *)s)[i]); }
NOI void tp2(V *d_, const V *s_, long n, int L, long v) {
  F *d = (F *)d_, *s = (F *)s_, t = _mm_set_epi64x(OMT[0][v / 2], OMT[0][v]);
  n *= 4;
  for (long i = 0; i < n; i++, s++)
    d[i] = L < 2 ? rd(ml<0>(s[n], t), *s) : rd(ml<1>(s[2 * n], t) ^ ml<0>(rd(ml<1>(s[3 * n], t), s[n]), t), *s);
}
#ifdef __aarch64__
// A constant t with mu = floor(t X^64 / P): the high word of x mu is the quotient of x t (Barrett's method)
struct K {
  F a, b; // (t, mu) and (mu, t)
  inline __attribute__((always_inline)) void bf(F &l, F &h) const {
    F r = _mm_set1_epi64x(27), x = _mm_clmulepi64_si128(h, a, 0) ^ _mm_clmulepi64_si128(_mm_clmulepi64_si128(h, b, 0), r, 17),
      y = _mm_clmulepi64_si128(h, b, 17) ^ _mm_clmulepi64_si128(_mm_clmulepi64_si128(h, a, 17), r, 17);
    asm("" : "+w"(x), "+w"(y));
    l ^= _mm_unpacklo_epi64(x, y);
    h ^= l;
  }
};
AI void two(K *k, F t) {
  F u = t ^ _mm_srli_epi64(t, 60) ^ _mm_srli_epi64(t, 61) ^ _mm_srli_epi64(t, 63);
  k[0] = {_mm_unpacklo_epi64(t, u), _mm_unpacklo_epi64(u, t)};
  k[1] = {_mm_unpackhi_epi64(t, u), _mm_unpackhi_epi64(u, t)};
  asm("" : "+w"(k[0].a), "+w"(k[0].b), "+w"(k[1].a), "+w"(k[1].b));
}
template <int R> AI void levels(F *d, const F *s, long n, long q, long ds, const K *k) {
  enum { A = 8 >> R };
  for (long i = 0; i < n; i += A) {
    F a[8];
    UN for (int j = 0; j < 8; j++) a[j] = s[i + j / A * q + j % A];
    if (R > 2) UN for (int j = 0; j < 4; j++) k[6].bf(a[j], a[j + 4]);
    if (R > 2) UN for (int j = 0; j < 4; j++) k[4 + j / 2].bf(a[j / 2 * 4 + j % 2], a[j / 2 * 4 + j % 2 + 2]);
    if (R > 2) UN for (int j = 0; j < 4; j++) k[j].bf(a[2 * j], a[2 * j + 1]);
    if (R == 2) UN for (int j = 0; j < 4; j++) k[4].bf(a[j], a[j + 4]);
    if (R == 2) UN for (int j = 0; j < 4; j++) k[j / 2].bf(a[j / 2 * 4 + j % 2], a[j / 2 * 4 + j % 2 + 2]);
    if (R == 1) UN for (int j = 0; j < 4; j++) k[0].bf(a[j], a[j + 4]);
    UN for (int j = 0; j < 8; j++) d[i + j / A * ds + j % A] = a[j];
  }
}
#endif
// R levels; sums of products are reduced once (8 reductions for 12 products)
template <int R> NOI void lv(F *d, const F *s, int n, int l, long ps, long y, long ds, const u8 *k, long nv) {
  long q = ps << l;
  int m = 1 << l;
  if (!ds) ds = q;
  if (!k) m = 1, nv = ps = q;
  const u64 *o = OMT[0];
  F c0 = _mm_set1_epi64x(omf(y)), c1 = _mm_set1_epi64x(omf(y >> 1)), c2 = _mm_set1_epi64x(omf(y >> 2)), e = _mm_set_epi64x(o[2], 0),
    f = _mm_set1_epi64x(o[4]);
  for (int b = 0; b < n << R; b += 1 << R, d += (ds << R) - q, s += (q << R) - q) {
    F t[4] = {c0 ^ e ^ _mm_set1_epi64x(o[b]), t[0] ^ f, c1 ^ e ^ _mm_set1_epi64x(o[b / 2]), c2 ^ _mm_set1_epi64x(o[b / 4])};
#if defined __aarch64__ && !defined NEON_NO_CLMUL
    K w[8];
    two(w, t[0]);
    if (R > 2) two(w + 2, t[1]), two(w + 6, t[3]);
    if (R > 1) two(w + 4, t[2]);
#endif
    for (int i = 0; i < m; i++, d += ps - nv, s += ps - nv)
      if (k && !k[m + i]) {
        if (d != s)
          for (int j = 0; j < 1 << R; j++) memset(d + j * q, 0, 16 * nv);
        d += nv;
        s += nv;
      } else
#if defined __aarch64__ && !defined NEON_NO_CLMUL
        levels<R>(d, s, nv, q, ds, w), d += nv, s += nv;
#else
        for (F *z = d + nv; d < z; d++, s++) {
          if (R > 2) asm("" : "+m"(t));
          if (R == 1) {
            F b = s[q], a = rd(ml<0>(b, t[0]), *s);
            *d = a;
            d[ds] = a ^ b;
          }
          if (R == 2) {
            F x = s[3 * q], c = s[2 * q], a = *s, b = rd(ml<0>(x, t[2]), s[q]);
            U u = ml<0>(c, t[2]);
            x ^= b;
            c = rd(u ^ ml<1>(x, t[0]), a ^ c);
            a = rd(u ^ ml<0>(b, t[0]), a);
            *d = a;
            d[ds] = a ^ b;
            d[2 * ds] = c;
            d[3 * ds] = c ^ x;
          }
          if (R == 3) {
            F a7 = s[7 * q], a6 = s[6 * q], a3 = rd(ml<0>(a7, t[3]), s[3 * q]), a2 = rd(ml<0>(a6, t[3]), s[2 * q]), a5 = s[5 * q],
              a1 = s[q];
            U u = ml<0>(a5, t[3]);
            a7 ^= a3;
            a6 ^= a2;
            a5 = rd(u ^ ml<1>(a7, t[2]), a1 ^ a5);
            a1 = rd(u ^ ml<0>(a3, t[2]), a1);
            a3 ^= a1;
            a7 ^= a5;
            F a4 = s[4 * q], a0 = *s;
            u = ml<0>(a4, t[3]);
            U p = u ^ ml<0>(a2, t[2]);
            a4 ^= a0;
            a2 = rd(p ^ ml<1>(a3, t[0]), a0 ^ a2);
            a0 = rd(p ^ ml<0>(a1, t[0]), a0);
            *d = a0;
            d[ds] = a0 ^ a1;
            d[2 * ds] = a2;
            d[3 * ds] = a2 ^ a3;
            u = u ^ ml<1>(a6, t[2]);
            a6 = rd(u ^ ml<1>(a7, t[1]), a4 ^ a6);
            a4 = rd(u ^ ml<0>(a5, t[1]), a4);
            d[4 * ds] = a4;
            d[5 * ds] = a4 ^ a5;
            d[6 * ds] = a6;
            d[7 * ds] = a6 ^ a7;
          }
        }
#endif
  }
}
static void run(V *d, const V *s, V *t, long np, int n, long y, long ds = 0, int X = 0, const u8 *k = 0, int nv = 0) {
  if (X > 1) {
    run(t, s, t, 2, n, y);
    for (int i = 0; i < 2 << n; i++) cp(d + i / 2 * ds + i % 2, t + i);
    return;
  }
  for (int l = n; l; s = t) {
    int R = l == 4 ? 2 : std::min(l, 3);
    l -= R;
    (R > 2 ? lv<3> : R > 1 ? lv<2> : lv<1>)((F *)(l ? t : d), (F *)s, 1 << n - l - R, l, 4 * np, y >> l, l ? 0 : 4 * ds, k, 4 * nv);
  }
}
#ifdef __aarch64__
// sixteen compressions at once (shared/neon/blake3.s), on rows of sixteen lanes
extern "C" void b3_half(V *o, const V *key, const V *message, const V *counter, u32 length, u32 flags);
NOI void msg16(V *M, const V *a, const V *b, int ng) {
  for (int g = 0; g < 4; g++)
    for (int c = 0; c < 2 * ng; c++) {
      const u64 *p[4];
      VU o[8];
      UN for (int i = 0; i < 4; i++) p[i] = (u64 *)(a + 16 * g + 4 * i);
      tr8(o, p, c < 8 ? 4 * c : 8 * (b - a) + 4 * c - 32);
      UN for (int i = 0; i < 8; i++)((VU *)(M + 8 * c + i))[g] = o[i];
    }
}
#endif
NOI void msg(V *M, V *, const V *a, const V *b, int ng) {
  const u64 *p[NL];
  for (int i = 0; i < NL; i++) p[i] = (u64 *)(a + 4 * i);
  for (int c = 0; c < 2 * ng; c++) tr8((VU *)M + 8 * c, p, c < 8 ? 4 * c : 8 * (b - a) + 4 * c - 32);
}
