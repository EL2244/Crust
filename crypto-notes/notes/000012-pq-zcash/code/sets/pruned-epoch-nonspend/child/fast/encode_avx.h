// encode_avx.h: AVX2 kernels of encode.h; a byte map is two 4-bit shuffles; words lie in their own order in a plane
#define VC_ "+x"
typedef VI Y;
typedef __m128i F;
enum { SV = 16 / NL, LS_ = 2 + SV / 2 };
static F N8[256][2], N16[256][8], N32[128][32], NC_[128], NI_T[128];
#define BC(f) _mm256_broadcastsi128_si256(f)
#define NT_ _mm256_stream_si256
#define PS_(t, x) IN_(shuffle_epi8)(t, x)
#define UP(n, a, b) IN_(unpack##n)(a, b)
#define SP(l, h, x) Y l = (x) & k, h = IN_(srli_epi16)(x, 4) & k;
static void init() {
  u64 b[64], a[64], v[64], c[64];
  for (int z = 0; z < 64; z++) a[z] = b[z] = z ? km(b[z & z - 1], CB[z & -z]) : 1, v[z] = 1ull << z;
  for (int z = 0; z < 64; z++) {
    int p = z;
    while (!(a[p] >> z & 1)) p++;
    std::swap(a[p], a[z]);
    std::swap(v[p], v[z]);
    for (int i = 0; i < 64; i++)
      if (i != z && a[i] >> z & 1) a[i] ^= a[z], v[i] ^= v[z];
  }
  nb(NI_T, v, 8);
  nb(NC_, b, 8);
  for (int e = 0; e < 23; e++) {
    int n = 1 << e / 8, m = 2 * n * n;
    F *t = e < 8 ? N8[0] : e < 16 ? N16[0] : N32[0], f[32];
    for (int z = 0; z < 32; z++) {
      u64 x = km(CB[e], b[z]);
      for (c[z] = 0; x; x &= x - 1) c[z] ^= v[__builtin_ctzll(x)];
    }
    nb(f, c, n);
    for (int i = 0; i < m << e % 8; i++) t[i + (m << e % 8)] = t[i] ^ f[i % m];
  }
}
AI void top(V *r) {
  F o[32], *p = (F *)r;
  for (int c = 0; c < 2; c++, p += 16) {
    Y x[8];
    UN for (int i = 0; i < 8; i++) x[i] = _mm256_set_m128i(p[8 + i], p[i]);
    lmp(x, NI_T);
    UN for (int i = 0; i < 8; i++) memcpy(o + 4 * i + 2 * c, x + i, 32);
  }
  memcpy(r, o, 512);
}
template <int X> AI void st(Y *d, Y a) {
  if (X > 1) NT_(d, a);
  else *d = a;
}
AI void cp(V *d, const V *s) { UN for (int i = 0; i < SV; i++) st<2>((Y *)d + i, ((Y *)s)[i]); }
#define ZK(n, m)                                                                                                                           \
  if (z_ && !z_[3 * q + i >> LS_]) {                                                                                                       \
    if (z_[q + i >> LS_] || d != s) UN for (int j = 0; j < n; j++) d[q + j] = d[j] = s[j];                                                 \
    d += m;                                                                                                                                \
    s += m;                                                                                                                                \
    continue;                                                                                                                              \
  }
#define AC_(a, t, x)                                                                                                                       \
  {                                                                                                                                        \
    a ^= PS_(t, x);                                                                                                                        \
    asm("" : "+x"(a));                                                                                                                     \
  }
template <int W, int X> NOI void lv(Y *d, const Y *s, int n, long q, long y, long ds, const u8 *z_) {
  const F *b = N16[y >> 8], *t = N8[y & 255];
  Y k = IN_(set1_epi8)(15), c1 = BC(b[1]), c3 = BC(b[3]), c4 = BC(b[4]), c6 = BC(b[6]);
  if (!X) ds = q;
  for (; n--; t += 4, d += 2 * ds - q, s += q) {
    Y e = BC(t[0]), f = BC(t[1]);
    if (W == 1)
      for (long i = 0; i < q; i += 2, d += 2, s += 2) {
        ZK(2, 0) Y x[2];
        UN for (int j = 0; j < 2; j++) { SP(l, h, s[q + j]) x[j] = s[j] ^ PS_(e, l) ^ PS_(f, h); }
        Y u = x[0] ^ s[q], v = x[1] ^ s[q + 1];
        st<X>(d, x[0]);
        st<X>(d + 1, x[1]);
        st<X>(d + ds, u);
        st<X>(d + ds + 1, v);
      }
    else {
      Y c0 = e ^ BC(b[0]), c2 = f ^ BC(b[2]), c5 = e ^ BC(b[5]), c7 = f ^ BC(b[7]);
      for (long i = 0; i < q; i += 2 * SV, d += SV, s += SV) {
        ZK(2 * SV, SV) UN for (int j = 0; j < SV; j++, d++, s++) {
          SP(l, h, s[q]) Y u = s[0] ^ PS_(c0, l), v = s[SV] ^ PS_(c1, l);
          AC_(u, c2, h) AC_(v, c3, h) asm("" : "+r"(s), "+x"(v));
          SP(g, m, s[q + SV]) AC_(u, c4, g) AC_(v, c5, g) AC_(u, c6, m) AC_(v, c7, m) Y w = u ^ s[q], z = v ^ s[q + SV];
          st<X>(d, u);
          st<X>(d + SV, v);
          st<X>(d + ds, w);
          st<X>(d + ds + SV, z);
        }
      }
    }
  }
}
#define M8(x, e) (PS_(e[0], (x) & k) ^ PS_(e[1], IN_(srli_epi16)(x, 4) & k))
NOI void l8(Y *d, const Y *s, int n, long q, long y) {
  Y k = IN_(set1_epi8)(15);
  for (; n--; y += 4, d += 3 * q, s += 3 * q) {
    Y t[2] = {BC(N8[y / 2][0]), BC(N8[y / 2][1])}, u[2] = {BC(N8[y][0]), BC(N8[y][1])}, v[2] = {BC(N8[y + 2][0]), BC(N8[y + 2][1])};
    for (long i = 0; i < q; i++, d++, s++) {
      Y c = s[2 * q], e = s[3 * q], a = *s ^ M8(c, t), b = s[q] ^ M8(e, t);
      e ^= b;
      c ^= a ^ M8(e, v);
      a ^= M8(b, u);
      *d = a;
      d[q] = a ^ b;
      d[2 * q] = c;
      d[3 * q] = c ^ e;
    }
  }
} // two levels
NOI void tp2(V *d_, const V *s_, long n, int L, long v) {
  Y *d = (Y *)d_, *s = (Y *)s_, k = IN_(set1_epi8)(15), a[2] = {BC(N8[v][0]), BC(N8[v][1])}, b[2] = {BC(N8[v / 2][0]), BC(N8[v / 2][1])};
  n *= SV;
  for (long i = 0; i < n; i++, s++) {
    Y x = *s, y = s[n];
    if (L > 1) x ^= M8(s[2 * n], b), y ^= M8(s[3 * n], b);
    d[i] = x ^ M8(y, a);
  }
}
NOI void l32(Y *d, const Y *s, int n, long q, long y, const u8 *z_) {
  F m[32];
  Y k = IN_(set1_epi8)(15);
  for (int j = 0; j < 32; j++) m[j] = N32[y >> 16][j] ^ (j / 16 == j % 4 / 2 ? N16[y >> 8 & 255][j / 4 % 4 * 2 + j % 2] : F{});
  const F *t = N8[y & 255];
  for (; n--; t += 4, d += q, s += q) {
    Y e = BC(t[0]), f = BC(t[1]);
    for (long i = 0; i < q; i += 4 * SV, d += 3 * SV, s += 3 * SV) {
      ZK(4 * SV, SV) for (int c = 0; c < SV; c++, d++, s++) {
        Y a[4];
        asm("" : "+m"(m));
        UN for (int j = 0; j < 4; j++) a[j] = s[SV * j];
        UN for (int j = 0; j < 4; j++) {
          SP(l, h, s[q + SV * j]) UN for (int o = 0; o < 4; o++) {
            Y u = BC(m[8 * j + o]), v = BC(m[8 * j + 4 + o]);
            if (o == j) u ^= e, v ^= f;
            AC_(a[o], u, l) AC_(a[o], v, h)
          }
          asm("" : "+m"(m), "+x"(a[3]));
        }
        UN for (int j = 0; j < 4; j++) {
          Y z = a[j] ^ s[q + SV * j];
          d[SV * j] = a[j];
          d[q + SV * j] = z;
        }
      }
    }
  }
}
static void run(V *d, const V *s, V *t, long np, int n, long y, long ds = 0, int X = 0, const u8 *k = 0) {
  static void (*const f[4])(Y *, const Y *, int, long, long, long, const u8 *) = {lv<1, 0>, lv<2, 0>, lv<1, 1>, lv<2, 1>};
  if (!t) t = d;
  if (X > 1) {
    run(t, s, t, 2, n, y);
    for (int i = 0; i < 2 << n; i++) cp(d + i / 2 * ds + i % 2, t + i);
    return;
  }
  if (!k && n > 2 && !(y >> n + 6) && np < 5) {
    n -= 2;
    l8((Y *)t, (Y *)s, 1, SV * np << n, y >> n);
    for (int i = 0; i < 4; i++, t += np << n) run(d + ((X ? ds : np) * i << n), t, t, np, n, y + (i << n), ds, X);
    return;
  }
  if (np < 5 && np << n > 256 && !(y >> n + 15)) {
    n--;
    f[!!(y >> n + 8)]((Y *)t, (Y *)s, 1, SV * np << n, y >> n, 0, k);
    for (int i = 0; i < 2; i++, t += np << n) run(d + ((X ? ds : np) * i << n), t, t, np, n, y + (i << n), ds, X, k);
    return;
  }
  for (int l = n; l--; s = t)
    if (y >> l + 16) l32((Y *)(l ? t : d), (Y *)s, 1 << n - l - 1, 4 * SV << l, y >> l, k);
    else f[2 * X * !l + !!(y >> l + 8)]((Y *)(l ? t : d), (Y *)s, 1 << n - l - 1, SV * np << l, y >> l, SV * ds, k);
}
NOI void msg(V *M_, V *T_, const V *a_, const V *b_, int ng) {
  Y k = IN_(set1_epi8)(15), *T = (Y *)T_;
  for (int c = 0; NQ * c < ng; c++) {
    const Y *a = (Y *)a_ + c, *b = (Y *)b_ + c;
    for (int p = 0; p < NL; p++, a += 4 * SV, b += 4 * SV) {
      Y x[8] = {}, e[8];
      const F *m = NC_;
      for (int j = 0; j < 8; j++, m += 16) {
        Y z = j < 4 ? a[SV * j] : b[SV * (j - 4)];
        SP(l, h, z) UN for (int o = 0; o < 8; o++) x[o] ^= PS_(BC(m[o]), l) ^ PS_(BC(m[8 + o]), h);
      }
      UN for (int i = 0; i < 8; i += 2) e[i] = UP(lo_epi8, x[i], x[i + 1]), e[i + 1] = UP(hi_epi8, x[i], x[i + 1]);
      UN for (int i = 0; i < 4; i++) {
        int u = i / 2 * 4 + i % 2;
        T[2 * NL * i + p] = UP(lo_epi16, e[u], e[u + 2]);
        T[2 * NL * i + NL + p] = UP(hi_epi16, e[u], e[u + 2]);
      }
    }
    for (int g = 0; g < 2 * NL; g++) {
      Y *r = T + 4 * g, u = UP(lo_epi32, r[0], r[1]), v = UP(hi_epi32, r[0], r[1]), w = UP(lo_epi32, r[2], r[3]),
        z = UP(hi_epi32, r[2], r[3]), o[4] = {UP(lo_epi64, u, w), UP(hi_epi64, u, w), UP(lo_epi64, v, z), UP(hi_epi64, v, z)};
      F *M = (F *)M_ + 128 * c + g / 2 % 4 * 16 + g / 8 * 2 + g % 2;
      UN for (int i = 0; i < 4; i++) M[4 * i] = _mm256_castsi256_si128(o[i]), M[64 + 4 * i] = _mm256_extracti128_si256(o[i], 1);
    }
  }
}
