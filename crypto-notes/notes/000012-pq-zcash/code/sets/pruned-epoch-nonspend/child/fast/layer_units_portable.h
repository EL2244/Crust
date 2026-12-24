// layer_units_portable.h: portable kernels of layer_units.h (AVX2, or SSE4 with -DW16): 4-bit shuffles only, no address depends on the
// witness
typedef __m128i F16;
#ifdef W16
enum { W = 16 };
typedef VV V;
#define PS(t, x) (V) _mm_shuffle_epi8((F16)(t), (F16)(x))
#define UP(h, n, a, b) (V) _mm_unpack##h##_epi##n((F16)(a), (F16)(b))
AI VV hv(V a) { return a; }
AI V l2(const void *a, const void *) { return *(V *)a; }
AI VV ln(V a, int) { return a; }
AI V br(const VV *p) { return *p; }
#else
enum { W = 32 };
typedef u64 V __attribute__((vector_size(32)));
#define PS(t, x) (V) _mm256_shuffle_epi8((__m256i)(t), (__m256i)(x))
#define UP(h, n, a, b) (V) _mm256_unpack##h##_epi##n((__m256i)(a), (__m256i)(b))
AI V l2(const void *a, const void *b) { return (V)_mm256_inserti128_si256(_mm256_castsi128_si256(*(F16 *)a), *(F16 *)b, 1); }
AI VV ln(V a, int i) { return (VV)(i ? _mm256_extracti128_si256((__m256i)a, 1) : _mm256_castsi256_si128((__m256i)a)); }
AI V br(const VV *p) { return (V)_mm256_broadcastsi128_si256((F16)*p); }
AI VV hv(V a) { return (VV)(_mm256_castsi256_si128((__m256i)a) ^ _mm256_extracti128_si256((__m256i)a, 1)); }
#endif
// XS: block (group, y, 2 position bytes), row i, slot u, lane x, byte b; a word holds the 8 rows e
enum { WL = W / 16, WE = W / 8, SI = 88, SB = 64 * SI, RBY = 32 * SB, SY = 82 / WL, NN = 20 / WL, SCB = 1 << 20 };
static u64 *XS;
static WS wi;
static VV T2[81 * 48], TF[16 * 48];
static const u8 TP[10] = {0, 1, 3, 4, 2, 5, 6, 7, 8, 8};
#define XB(j, k) (XS + (4l * (j) + (k)) * SB)
#define NM 0x0f0f0f0f0f0f0f0f
AI void t88(VV *o, const VV *p) {
  F16 a = _mm_unpacklo_epi8((F16)p[0], (F16)p[2]), b = _mm_unpackhi_epi8((F16)p[0], (F16)p[2]), c = _mm_unpacklo_epi8((F16)p[1], (F16)p[3]),
      d = _mm_unpackhi_epi8((F16)p[1], (F16)p[3]), f = _mm_unpacklo_epi8(a, c), g = _mm_unpackhi_epi8(a, c), h = _mm_unpacklo_epi8(b, d),
      k = _mm_unpackhi_epi8(b, d);
  o[0] = (VV)_mm_unpacklo_epi8(f, h);
  o[1] = (VV)_mm_unpackhi_epi8(f, h);
  o[2] = (VV)_mm_unpacklo_epi8(g, k);
  o[3] = (VV)_mm_unpackhi_epi8(g, k);
}
template <int tb> NI_ void xrun(int r0, int r1, int g, int u, int mk, int i0 = 0, int i1 = 64) {
  for (int i = i0; i < i1; i++) {
    V8 t[25], *p = src(t, r0 / 4, g, u, i);
    for (int e = 0; e < 8; e += WE) {
      V a[25], b[25];
      U_ for (int c = 0; c < 25; c++) a[c] = *(V *)((u64 *)(p + c) + e);
      for (int r = r0; r < r1; r++) klin(a, b), kchi(b, a), a[0] ^= RC[24 - NRD + r];
      if (tb) {
        klin(a, b);
        U_ for (int c = 0; c < 25; c++) * (V *)((u64 *)(t + c) + e) = b[c];
      } else U_ for (int c = 0; c < 25; c++) * (V *)((u64 *)(XC(r1 / 4, g, u, i) + c) + e) = a[c];
    }
    if (tb)
      for (int l = 0; l < 25; l++)
        if (mk >> l / 5 & 1) {
          VV o[4];
          t88(o, (VV *)(t + l));
          U_ for (int j = 0; j < 4; j++) * (VV *)(XB(5 * g + l / 5, j) + i * SI + (5 * u + l % 5) * 2) = o[j];
        }
  }
}
#ifdef __aarch64__
// rows i0..i1 of a group for all units, so that whole lines are written, and not fetched first
static void xrows(int r, int g, int i0, int i1) {
  for (int i = i0; i < i1; i++) {
    for (int l = 0; l < 20; l++) U_ for (int z = 0; z < 10; z++) asm volatile("dc zva,%0" ::"r"(XB(5 * g, l) + i * SI + 8 * z) : "memory");
    for (int u = 0; u < 8; u++)
      if (gr[g].m >> u & 1) xrun<1>(r & ~3, r, g, u, 31, i, i + 1);
  }
}
#endif
static void gat(V8 *A, const u64 **p) {
  for (int e = 0; e < 8; e += 2) {
    U_ for (int l = 0; l < 24; l += 2) {
      VV a, b;
      memcpy(&a, p[e] + l, 16);
      memcpy(&b, p[e + 1] + l, 16);
      ((VV *)(A + l))[e / 2] = UL(a, b);
      ((VV *)(A + l + 1))[e / 2] = UH(a, b);
    }
    ((VV *)(A + 24))[e / 2] = VV{p[e][24], p[e + 1][24]};
  }
}
AI void t8b(V *z) {
  U_ for (int l = 0; l < 3; l++) {
    V b[8];
    U_ for (int i = 0; i < 4; i++) b[2 * i] = UP(lo, 8, z[i], z[i + 4]), b[2 * i + 1] = UP(hi, 8, z[i], z[i + 4]);
    U_ for (int i = 0; i < 8; i++) z[i] = b[i];
  }
}
static void nt(VV *t, const E *c) {
  for (int h = 0; h < 3; h++) {
    VV a[8], p[4], q[4];
    a[0] = VV{0, c[0].a[h]};
    U_ for (int k = 1; k < 4; k++) U_ for (int i = 0; i < 1 << k - 1; i++) a[(1 << k - 1) + i] = a[i] ^ c[k].a[h];
    t88(p, a);
    t88(q, a + 4);
    U_ for (int j = 0; j < 4; j++) t[8 * h + 2 * j] = UL(p[j], q[j]), t[8 * h + 2 * j + 1] = UH(p[j], q[j]);
  }
} // t[o][n] = byte o of the sum over the bits of n
static void mkn(VV *t, const E *c) {
  for (int n = 0; n < 2; n++) {
    VV a[24];
    nt(a, c + 4 * n);
    for (int i = 0; i < 24; i++) t[i / 8 * 16 + 8 * n + i % 8] = a[i];
  }
}
// n split inputs x[2a], x[2a+1]; o[(8 l + i) * os] = elements 2i, 2i+1 of 16-byte lane l
AI void nib(EV *o, int os, const V *x, int n, const VV *t) {
  for (int h = 0; h < 3; h++) {
    V z[8] = {};
    const VV *m = t + 16 * h;
    for (int a = 0; a < n; a++, m += 48) {
      V l = x[2 * a], g = x[2 * a + 1];
      U_ for (int i = 0; i < 8; i++) z[i] ^= PS(br(m + i), l) ^ PS(br(m + 8 + i), g);
    }
    t8b(z);
    U_ for (int i = 0; i < 8 * WL; i++) o[i * os].a[h] = ln(z[i % 8], i / 8);
  }
}
// the same for two inputs, which share the loads of the tables; the rows that spl(next, d) will read are prefetched
AI void nib2(EV *o, int os, const V *x, EV *o2, int os2, const V *x2, int n, const VV *t, const u64 *next, int d) {
#ifdef __aarch64__
  for (int h = 0; h < 3; h++) {
    V z[8] = {}, y[8] = {};
    const VV *m = t + 16 * h;
    for (int a = 0; a < n; a++, m += 48) {
      V l = x[2 * a], g = x[2 * a + 1], l2 = x2[2 * a], g2 = x2[2 * a + 1];
      __builtin_prefetch(next + (a % 8 * 8 + a / 8 + h % 2 * d) * SI);
      U_ for (int i = 0; i < 8; i++) {
        V p = m[i], q = m[8 + i];
        if (i & 1) asm volatile("" ::: "memory");
        z[i] ^= PS(p, l) ^ PS(q, g);
        y[i] ^= PS(p, l2) ^ PS(q, g2);
      }
    }
    t8b(z);
    U_ for (int i = 0; i < 8; i++) o[i * os].a[h] = z[i];
    t8b(y);
    U_ for (int i = 0; i < 8; i++) o2[i * os2].a[h] = y[i];
  }
#else
  nib(o, os, x, n, t);
  nib(o2, os2, x2, n, t);
#endif
}
template <int t, int u> static void xs1(VV *o, const VV *x, int n) {
  for (int i = 0; i < 16; i++, x += SI / 2, o += 82)
    for (int j = 0; j < n; j++) {
      VV a = xt(x + j, 8 * SI, t % 3, t / 3), b = xt(x + j, 8 * SI, u % 3, u / 3);
      o[2 * j] = UL(a, b);
      o[2 * j + 1] = UH(a, b);
    }
}
static void (*const XS1[5])(VV *, const VV *, int) = {xs1<0, 1>, xs1<3, 4>, xs1<2, 5>, xs1<6, 7>, xs1<8, 8>};
template <int t> static void xs2(V *o, const V *x, int n) {
  for (int i = 0; i < 4; i++, x += SY, o += SY)
    for (int j = 0; j < n; j++) o[j] = xt(x + j, 4 * SY, t % 3, t / 3);
}
static void (*const XS2[9])(V *, const V *, int) = {xs2<0>, xs2<1>, xs2<2>, xs2<3>, xs2<4>, xs2<5>, xs2<6>, xs2<7>, xs2<8>};
template <int t, int cu> static void pr1(V *p, const V *x, int m, const V *c) {
  for (int u = 0; u < 8; u++)
    if (m >> u & 1) U_ for (int b = 0; b < 2 / WL; b++) {
        V a[5];
        U_ for (int y = 0; y < 5; y++) a[y] = xt(x + (u * 5 + y) * (2 / WL) + b, SY, t % 3, t / 3);
        U_ for (int y = 0; y < 5; y++) {
          V z = cu ? a[y] ^ ~a[(y + 1) % 5] & a[(y + 2) % 5] ^ c[y * (2 / WL) + b] : a[(y + 1) % 5] & a[(y + 2) % 5],
            *o = p + 16 * (y * (2 / WL) + b) + u;
          o[0] = z & NM;
          o[8] = z >> 4 & NM;
        }
      }
}
#define C(t) pr1<t, 0>, pr1 < t, t % 3 < 2 && t<6>,
static void (*const PR[18])(V *, const V *, int, const V *) = {C(0) C(1) C(2) C(3) C(4) C(5) C(6) C(7) C(8)};
#undef C
#ifdef __aarch64__
enum { BK = 2 }; // blocks of positions that are summed before the sums in memory are touched
#else
enum { BK = 1 };
#endif
template <int k> AI void kb(VV *o, const V *p, const V *m, u32 lv) {
  if (lv >> 3 * k & 7) {
    V z[9] = {};
    const V *q = p, *w = m + 9 * BK * NN * k;
    for (int n = 0; n < BK * NN; n++, q += 8, w += 9) {
      V f = xt(q, 2, k % 3, k / 3), g = xt(q + 1, 2, k % 3, k / 3);
      U_ for (int i = 0; i < 3; i++) z[i] ^= PS(w[i], f);
      U_ for (int i = 3; i < 6; i++) z[i] ^= PS(w[i], g);
      f ^= g;
      U_ for (int i = 6; i < 9; i++) z[i] ^= PS(w[i], f);
    }
    U_ for (int i = 0; i < 9; i++) o[9 * k + i] ^= hv(z[i]);
  }
  if constexpr (k < 8) kb<k + 1>(o, p, m, lv);
}
NI_ void ka(VV *o, const V *p, const V *m, u32 lv) { kb<0>(o, p, m, lv); }
#ifdef __aarch64__
// two inputs, p and p + 16 NN, share the loads of the tables; each is for two blocks of positions
#define FENCE asm volatile("" ::: "memory");
template <int k> AI void kb2(VV *o, const V *p, const V *m, u32 lv) {
  if (lv >> 3 * k & 7) {
    V z[9] = {}, y[9] = {};
    U_ for (int i = 0; i < 9; i += 4) __builtin_prefetch(o + 9 * k + i, 1), __builtin_prefetch(o + 81 + 9 * k + i, 1);
    const V *q = p, *w = m + 18 * NN * k;
    for (int n = 0; n < 2 * NN; n++, q += 8, w += 9) {
      V f = xt(q, 2, k % 3, k / 3), F = xt(q + 16 * NN, 2, k % 3, k / 3), a = w[0], b = w[1], c = w[2];
      FENCE V g = xt(q + 1, 2, k % 3, k / 3), G = xt(q + 16 * NN + 1, 2, k % 3, k / 3);
      z[0] ^= PS(a, f), y[0] ^= PS(a, F), z[1] ^= PS(b, f), y[1] ^= PS(b, F), z[2] ^= PS(c, f), y[2] ^= PS(c, F);
      a = w[3], b = w[4], c = w[5];
      FENCE f ^= g, F ^= G;
      V d = w[6], e = w[7], h = w[8];
      z[3] ^= PS(a, g), y[3] ^= PS(a, G), z[4] ^= PS(b, g), y[4] ^= PS(b, G), z[5] ^= PS(c, g), y[5] ^= PS(c, G);
      z[6] ^= PS(d, f), y[6] ^= PS(d, F), z[7] ^= PS(e, f), y[7] ^= PS(e, F), z[8] ^= PS(h, f), y[8] ^= PS(h, F);
    }
    U_ for (int i = 0; i < 9; i++) o[9 * k + i] ^= z[i], o[81 + 9 * k + i] ^= y[i];
  }
  if constexpr (k < 8) kb2<k + 1>(o, p, m, lv);
}
NI_ void ka2(VV *o, const V *p, const V *m, u32 lv) { kb2<0>(o, p, m, lv); }
#endif
static void prep(const E *iv, const E *c) {
  wi.need(3);
  for (int k = 0; k < 3; k++) wi.mk(k, iv + 64 * k);
  for (int k = 0; k < 81; k++) mkn(T2 + 48 * k, c + 8 * k);
}
#ifdef __aarch64__
#define AHEAD (NT > 1) // threads get the rounds from a loop of its own, and take single rows, the last ones by halves
#endif
#ifndef AHEAD
#define AHEAD 0
#endif
NI_ void tr(int, int = 0, int = 4);
AI int row(int k, int &a, int &b, int &b0, int &b1) {
  b0 = 0, b1 = 4;
  if (!AHEAD) return nxt(k, a, b);
  int whole = 5 * NG - std::min(2 * NT, 5 * NG), c = get_(k, 10 * NG - whole, NT);
  if (c >= whole) b0 = (c - whole) % 2 * 2, b1 = b0 + 2, a = whole + (c - whole) / 2;
  else a = c;
  a = a % NG * 5 + a / NG, b = a + 1;
  return c >= 0;
}
static void grid(int k, int r, int ym, const EV *U) {
  V *Y = (V *)(SC + (long)SCB * k), *Y4 = Y + 16 * BK * SY, *p = Y4 + 4 * BK * SY, *KM = p + 16 * BK * NN, c[BK][10];
  VV *AC_ = (VV *)(KM + 81 * BK * NN);
  memset(AC_, 0, 16 * 81 * (81 * (2 * JB - 7) + 1));
  for (int j, je, ja, dn, b0, b1; row(k, j, je, b0, b1) && (ja = j, dn = -1);)
    for (; j < je; j++) {
      Gr &g = gr[j / 5];
      if (j / 5 != dn) {
        dn = j / 5;
#ifdef __aarch64__
        if (!AHEAD) xrows(r, dn, 0, 64);
#else
        for (int u = 0; u < 8; u++)
          if (g.m >> u & 1) xrun<1>(r & ~3, r, dn, u, rmk(ja, je, dn));
#endif
        memset(p, 0, W * 16 * BK * NN);
      }
      if (!(ym >> j % 5 & 1)) {
        tr(j, b0, b1);
        continue;
      }
      EV co[160];
      {
        V8 x[120];
        EV w = bc(g.tg);
        for (int i = 0; i < 160; i++) {
          EV a = vmul(U[j % 5 * 160 + i], w);
          U_ for (int h = 0; h < 3; h++)((VV *)(x + i / 4 * 3 + h))[i % 4] = a.a[h];
        }
        wi.run(co, x, 40, 3, 8);
      }
      int nu = 5 * (32 - __builtin_clz(g.m));
      for (int bk = b0; bk < b1; bk++) {
        for (int n = 0; n < 20; n++) {
          int x = n / 4, b = n / 2 % 2;
          E e[4];
          VV a[24];
          for (int i = 0; i < 4; i++) e[i] = get(co, 64 * x + 16 * bk + n % 4 * 4 + i);
          nt(a, e);
          U_ for (int l = 1; l < 8; l *= 2) U_ for (int i = 0; i < 24; i++) if (i / 3 & l) a[i] ^= a[i - 3 * l];
          VV *o = (VV *)(KM + 9 * (bk % BK * NN + 2 * (x * (2 / WL) + b / WL) + n % 2)) + b % WL;
          U_ for (int q = 0; q < 27; q++) {
            VV f = xt(a + q % 3, 6, q / 3 % 3, q / 9), h = xt(a + 3 + q % 3, 6, q / 3 % 3, q / 9), *z = o + (q / 3 * 9 * BK * NN + q % 3) * WL;
            z[0] = f;
            z[3 * WL] = h;
            z[6 * WL] = f ^ h;
          }
          ((VV *)c[bk % BK])[n / 2] = VV{} + (C0[j % 5 * 5 + x] >> 16 * bk + 8 * b & 255) * 0x0101010101010101;
        }
        for (int t3 = 0; t3 < 2 * JB - 7 && bk % BK == BK - 1; t3++) {
          for (int e = 0; e < BK; e++) XS1[t3]((VV *)(Y + 16 * SY * e), (VV *)XB(j, bk - BK + 1 + e), nu);
          for (int t2 = 0; t2 < 9; t2++) {
            for (int e = 0; e < BK; e++) XS2[t2](Y4 + 4 * SY * e, Y + 16 * SY * e, 2 * nu / WL);
            int cu = t3 < 2 && t2 % 3 < 2 && t2 < 6;
            for (int t1 = 0; t1 < 9; t1++) {
              int i = 81 * t3 + 9 * t2 + t1;
#ifdef __aarch64__
              for (int e = 0; e < BK; e++) PR[2 * t1 + cu](p + (i % 2 * 2 + e) * 8 * NN, Y4 + 4 * SY * e, g.m, c[e]);
              if (i % 2) ka2(AC_ + 81 * (i - 1), p, KM, g.lv);
              else if (i == 81 * (2 * JB - 7) - 1) ka(AC_ + 81 * i, p, KM, g.lv);
#else
              PR[2 * t1 + cu](p, Y4, g.m, c[0]), ka(AC_ + 81 * i, p, KM, g.lv);
#endif
            }
          }
        }
      }
      tr(j, b0, b1);
    }
  for (int g = 0; g < 81 * (2 * JB - 7); g += WL) {
    V x[162];
    EV o[16];
    for (int a = 0; a < 81; a++) {
      V v = l2(AC_ + 81 * g + a, AC_ + 81 * g + 81 + a);
      x[2 * a] = v & NM;
      x[2 * a + 1] = v >> 4 & NM;
    }
    nib(o, 1, x, 81, T2);
    for (int i = 0; i < 8 * WL; i++) {
      int q = g + i / 8;
      if (q < 81 * (2 * JB - 7)) LG[(732 * k + 81 * TP[q / 81 * 2 + i / 4 % 2] + q % 81) * 4 + i % 4] = o[i];
    }
  }
}
static EV *N2;
static X6 x7;
static void mkf(int md, const E *r) {
  if (KS > 2) md -= md > 1;
  N2 = ND + 16l * NG * NV;
  if (md > 1) {
    x7 = x6(bc(r[7]));
    return;
  }
  E w[128];
  eql(r, 6 + md, w);
  for (int a = 0; a < 4 << md + 1; a++) mkn(TF + 48 * a, w + 8 * a);
}
#define SM(a, b, n, m)                                                                                                                     \
  {                                                                                                                                        \
    V t = (a >> n ^ b) & m;                                                                                                                \
    b ^= t;                                                                                                                                \
    a ^= t << n;                                                                                                                           \
  }
// after the first pass, row 8 a + e holds for each (u, x) 16 bytes: positions of the block, bits = rows 8 a..
AI V ld(const u64 *p) { return l2(p, p + SB); }
AI void spl(V *s, const u64 *p, int n, int d) {
  for (int a = 0; a < n; a++) {
    const u64 *r = p + (a % 8 * 8 + a / 8) * SI;
    V v = d ? ld(r) ^ ld(r + d * SI) : ld(r);
    s[2 * a] = v & NM;
    s[2 * a + 1] = v >> 4 & NM;
  }
}
NI_ void fold(int md, EV *z, int g, int y, int u, int, int y2, int u2, int) {
  long o = (16l * g + 2 * u) * NV + 160 * y;
  if (md > 1) {
    for (int j = 0; j < 320; j++) z[j] = ND[o + j % 2 * NV + j / 2] ^ m1(x7, x6(N2[o + j % 2 * NV + j / 2]));
    return;
  } // md 1 keeps rows i5 = 0 and differences; md 2 folds them in E
  for (int bk = 0; bk < 4; bk += WL)
    for (int x = 0; x < 5; x++) {
      u64 *p = XB(5 * g + y, bk) + (5 * u + x) * 2;
      V s[64];
      if (x < 4)
        for (int i = 0; i < 32 * WL; i++)
          _mm_prefetch((char *)(XB(5 * g + y2, bk + i / 32) + 10 * u2 + x % 2 * 9 + (x / 2 * 32 + i % 32) * SI), _MM_HINT_T1);
      for (int q = 0, j = 32 * x + 8 * bk; q < 2; q++) {
        spl(s, p + 4 * q * SI, 16, 0);
        spl(s + 32, p + 4 * q * SI, 16, 2);
        nib2(ND + o + q * NV + j, 1, s, z + 2 * j + q, 2, s + 32, 16, TF, q ? p + 2 : p + 4 * SI, 2);
        for (int i = j; i < j + 8 * WL; i++) N2[o + q * NV + i] = z[2 * i + q];
      }
    }
}
NI_ void f3(EV *o, int g, int y, int u) {
  for (int bk = 0; bk < 4; bk += WL)
    for (int j = 0; j < 20; j++) {
      V s[32];
      spl(s, XB(5 * g + y, bk) + (5 * u + j / 4) * 2 + j % 4 * 2 * SI, 16, 0);
      nib(o + j % 4 * NV + j / 4 * 32 + 8 * bk, 1, s, 16, TF);
    }
}
NI_ void tr(int r, int b0, int b1) {
  for (int bk = b0, y = r % 5; bk < b1; bk += WL)
    for (int j = 0; j < 40; j++)
      if (gr[r / 5].m >> j / 5 & 1) {
        u64 *p = XB(r, bk) + 2 * j;
        V c;
        for (int i = 0; i < WE; i++) c[i] = (B0[5 * y + j % 5] >> 16 * bk + 8 * i & 255) * 0x0101010101010101;
        for (int a = 0; a < 8; a++) {
          V v[8], w[8];
          U_ for (int i = 0; i < 8; i++) v[i] = ld(p + (8 * a + i) * SI) ^ c;
          U_ for (int i = 0; i < 4; i++) SM(v[2 * i], v[2 * i + 1], 1, 0x5555555555555555) U_ for (int i = 0; i < 4; i++)
              SM(v[i / 2 * 4 + i % 2], v[i / 2 * 4 + i % 2 + 2], 2, 0x3333333333333333) U_ for (int i = 0; i < 4; i++)
                  SM(v[i], v[i + 4], 4, NM) t8b(v);
          U_ for (int i = 0; i < 4; i++) w[2 * i] = UP(lo, 64, v[i], v[i + 4]), w[2 * i + 1] = UP(hi, 64, v[i], v[i + 4]);
          U_ for (int i = 0; i < 8 * WL; i++) * (VV *)(p + (8 * a + i % 8) * SI + i / 8 * SB) = ln(w[i % 8], i / 8);
        }
      }
}
// md < 1: differences carry sqrt w(u), so products are summed over u before U
enum { RQ = 1 };
NI_ void rq(int md, int g, int mk, int ym, const E *r, AC *tt, u8 *sc) {
  int n = 8 >> md + 1, na = 4 << md + 1, nu = 0, us[8];
  VV *T = (VV *)sc;
  X6 *z = (X6 *)(T + 3072);
  for (int u = 0; u < 8; u++)
    if (gr[g].m >> u & 1) {
      E w[64];
      eql(r, 6 + md, w, gr[g].q[u]);
      for (int a = 0; a < na; a++) mkn(T + 48 * (na * nu + a), w + 8 * a);
      us[nu++] = u;
    }
  for (int y = 0; y < 5; y++)
    if (mk >> y & 1)
      for (int bk = 0; bk < 4; bk += WL) {
        u64 *b = XB(5 * g + y, bk);
        if (ym >> y & 1)
          for (int q = 0; q < n; q++) {
            EV *e = (EV *)z;
            V s[2][16];
            for (int j = 0; j < 5 * nu; j++) {
              V *x = s[j % 5 & 1];
              for (int i = 0; i < 18 * WL / n + 1; i++)
                _mm_prefetch((char *)(b + WL * SB + 8 * ((q * 40 + j) * (18 * WL / n + 1) + i)), _MM_HINT_T1);
              spl(x, b + (5 * us[j / 5] + j % 5) * 2 + 8 / n * q * SI, na, md < 0 ? 32 : 1);
              EV *o = e + j % 5 * 8 + j / 5;
              if (j % 5 == 4) nib(o, 41, x, na, T + 48 * na * (j / 5));
              else if (j % 5 & 1) nib2(o - 8, 41, s[0], o, 41, x, na, T + 48 * na * (j / 5), b + (5 * us[j / 5] + j % 5) * 2 + 8 / n * q * SI + 6, md < 0 ? 32 : 1);
            }
            X6 a = {};
            for (int i = 0; i < 8 * WL; i++, e += 41)
              for (int x = 0; x < 5; x++) {
                const EV *c = e + (x + 1) % 5 * 8, *d = e + (x + 2) % 5 * 8;
                AC s;
                U_ for (int h = 0; h < 2; h++) {
                  VV p[6] = {};
                  for (int u = 0; u < nu; u++) {
                    X6 f = x6(c[u]), k = x6(d[u]);
                    U_ for (int l = 0; l < 6; l++) p[l] ^= h ? CLM(f.a[l], k.a[l], 0x11) : CLM(f.a[l], k.a[l], 0);
                  }
                  k6(h ? s.o : s.e, p);
                }
                ms6(a, x6(red(s)), U6[5 * (y * LV + 8 * bk + i) + x]);
              }
            AC f = ac6(a);
            for (int h = 0; h < 3; h++) tt[q].e[h] ^= f.e[h];
          }
      }
}
enum { SWB = 96, NL = (24 + WE) / WE, SAB = NL * 192 * W };
static void smk(u8 *m, const E *w) { mkn((VV *)m, w); }
NI_ void sac(u8 *ac, const u64 *x, int n, const u8 *M, u8 *sc) {
  V(*s)[33] = (V(*)[33])sc;
  for (int l = 0; l < NL; l++) {
    V o = {};
    for (int a = 0; a < n; a++) {
      V v[8];
      U_ for (int i = 0; i < 8; i++) memcpy(v + i, x + 200 * a + 25 * i + (l < NL - 1 ? WE * l : 25 - WE), W), o |= v[i];
      U_ for (int i = 0; i < 4; i++) SM(v[2 * i], v[2 * i + 1], 1, 0x5555555555555555) U_ for (int i = 0; i < 4; i++)
          SM(v[i / 2 * 4 + i % 2], v[i / 2 * 4 + i % 2 + 2], 2, 0x3333333333333333) U_ for (int i = 0; i < 4; i++) SM(v[i], v[i + 4], 4, NM)
              U_ for (int i = 0; i < 8; i++) s[i][2 * a] = v[i] & NM,
                                                      s[i][2 * a + 1] = v[i] >> 4 & NM;
    }
    u64 q = WE * l < 21;
    for (int i = 0; i < WE; i++) q |= o[i];
    if (q)
      for (int k = 0; k < 24; k++) {
        V z[8], *p = (V *)ac + 192 * l + 8 * k;
        const VV *m = (VV *)M + k % 3 * 16;
        U_ for (int i = 0; i < 8; i++) z[i] = p[i];
        for (int a = 0; a < n; a++, m += 48) {
          V f = s[k / 3][2 * a], g = s[k / 3][2 * a + 1];
          U_ for (int i = 0; i < 8; i++) z[i] ^= PS(br(m + i), f) ^ PS(br(m + 8 + i), g);
        }
        U_ for (int i = 0; i < 8; i++) p[i] = z[i];
      }
  }
}
static void sfin(u8 *ac, E *o) {
  for (int l = 0; l < NL; l++)
    for (int k = 0; k < 24; k++) {
      V *p = (V *)ac + 192 * l + 8 * k;
      t8b(p);
      E *q = o + 64 * (l < NL - 1 ? WE * l : 25 - WE) + k / 3;
      for (int j = 0; j < W; j++) q[8 * j].a[k % 3] = p[j % 16 / 2][j / 16 * 2 + j % 2];
    }
}
AI void nac(V *p, const V *s, int n, const VV *m, int ad) {
  V z[8];
  U_ for (int i = 0; i < 8; i++) z[i] = ad ? p[i] : V{};
  for (int a = 0; a < n; a++, m += 48) {
    V f = s[2 * a], g = s[2 * a + 1];
    U_ for (int i = 0; i < 8; i++) z[i] ^= PS(br(m + i), f) ^ PS(br(m + 8 + i), g);
  }
  U_ for (int i = 0; i < 8; i++) p[i] = z[i];
}
enum { BW = WE };
NI_ void bf(EV *o, const u64 *x, long st, int n, const u8 *M) {
  V s[8][33], ac[24][8];
  for (int i = 0; i < n; i += 128) {
    int m = std::min(128, n - i) / 8;
    for (int a = 0; a < m; a++) {
      V v[8];
      U_ for (int e = 0; e < 8; e++) memcpy(v + e, x + (i + 8 * a + e) * st, W),
          _mm_prefetch((char *)(x + (i + 8 * a + e) * st + 8), _MM_HINT_T1);
      U_ for (int i = 0; i < 4; i++) SM(v[2 * i], v[2 * i + 1], 1, 0x5555555555555555) U_ for (int i = 0; i < 4; i++)
          SM(v[i / 2 * 4 + i % 2], v[i / 2 * 4 + i % 2 + 2], 2, 0x3333333333333333) U_ for (int i = 0; i < 4; i++) SM(v[i], v[i + 4], 4, NM)
              U_ for (int i = 0; i < 8; i++) s[i][2 * a] = v[i] & NM,
                                                      s[i][2 * a + 1] = v[i] >> 4 & NM;
    }
    for (int k = 0; k < 24; k++) nac(ac[k], s[k / 3], m, (VV *)M + 6 * i + k % 3 * 16, i);
  }
  for (int k = 0; k < 12; k++) {
    V *p = ac[k / 3 * 6 + k % 3], *q = p + 24;
    t8b(p);
    t8b(q);
    U_ for (int i = 0; i < 8; i++) {
      V a = UP(lo, 64, p[i], q[i]), b = UP(hi, 64, p[i], q[i]);
      U_ for (int l = 0; l < WL; l++) o[64 * l + 8 * i + k / 3].a[k % 3] = ln(a, l), o[64 * l + 8 * i + 4 + k / 3].a[k % 3] = ln(b, l);
    }
  }
}
struct WB {
  VV *T = 0;
  int cap = 0;
  void mk(int nk, const E *c) {
    if (nk > cap) T = (VV *)big(6144l * (cap = nk));
    for (int k = 0; k < 8 * nk; k++) mkn(T + 48 * k, c + 8 * k);
  }
  enum { N = W };
  void run(EV *o, const u64 *x, const long *of, int nk, int n) {
    V ac[3][8], s[64];
    for (int k = 0; k < nk; k += 4) {
      int m = std::min(4, nk - k);
      for (int j = 0; j < m; j++) {
        V v[8];
        const u64 *p = x + of[k + j];
        U_ for (int i = 0; i < 8; i++) {
          VV a, b;
          memcpy(&a, p + 2 * i, 16);
          memcpy(&b, p + 2 * i + (n > 16 ? 16 : 0), 16);
          v[i] = l2(&a, &b);
        }
        U_ for (int l = 0; l < 4; l++) {
          V b[8];
          U_ for (int i = 0; i < 4; i++) b[2 * i] = UP(lo, 8, v[i], v[i + 4]), b[2 * i + 1] = UP(hi, 8, v[i], v[i + 4]);
          U_ for (int i = 0; i < 8; i++) v[i] = b[i];
        }
        U_ for (int i = 0; i < 8; i++) s[16 * j + 2 * i] = v[i] & NM, s[16 * j + 2 * i + 1] = v[i] >> 4 & NM;
      }
      for (int h = 0; h < 3; h++) nac(ac[h], s, 8 * m, T + 384 * k + 16 * h, k);
    }
    for (int h = 0; h < 3; h++) {
      t8b(ac[h]);
      U_ for (int i = 0; i < 8 * WL; i++) o[i].a[h] = ln(ac[h][i % 8], i / 8);
    }
  }
};
// the plain path of layers.h without byte tables
struct WS2 {
  VV *T = 0;
  void need(int n) { T = (VV *)big(6144l * n); }
  void mk(int k, const E *w) {
    for (int j = 0; j < 8; j++) mkn(T + 384 * k + 48 * j, w + 8 * j);
  }
  void run(EV *o, const V8 *x, int n, int nk, int) {
    enum { GC = W / 8 };
    V ac[248 / GC][24], s[16];
    for (int k = 0; k < nk; k++)
      for (int g = 0; g < n; g += GC) {
        V v[8];
        U_ for (int i = 0; i < 8; i++) v[i] =
            l2((VV *)(x + std::min(g + i / 4, n - 1) * nk + k) + i % 4, (VV *)(x + std::min(g + 2 + i / 4, n - 1) * nk + k) + i % 4);
        U_ for (int l = 0; l < 4; l++) {
          V b[8];
          U_ for (int i = 0; i < 4; i++) b[2 * i] = UP(lo, 8, v[i], v[i + 4]), b[2 * i + 1] = UP(hi, 8, v[i], v[i + 4]);
          U_ for (int i = 0; i < 8; i++) v[i] = b[i];
        }
        U_ for (int i = 0; i < 8; i++) s[2 * i] = v[i] & NM, s[2 * i + 1] = v[i] >> 4 & NM;
        for (int h = 0; h < 3; h++) nac(ac[g / GC] + 8 * h, s, 8, T + 384 * k + 16 * h, k);
      }
    for (int g = 0; g < n; g += GC)
      for (int h = 0; h < 3; h++) {
        V *p = ac[g / GC] + 8 * h;
        if (!nk) memset(p, 0, 8 * W);
        t8b(p);
        U_ for (int i = 0; i < 8 * WL; i++) if (g + i / 4 < n) o[4 * g + i].a[h] = ln(p[i % 8], i / 8);
      }
  }
};
struct FD2 {
  VV T[768];
  int n;
  void mk(const E *w, int n_) {
    n = n_;
    for (int a = 0; a < n / 8; a++) mkn(T + 48 * a, w + 8 * a);
  }
  void run(EV **o, int k, const V8 *x, const V8 *x2, int s2, int ne) const {
    V y[128 * 64 / W];
    EV t[32 * BW];
    for (int i = 0; i < n; i++) U_ for (int j = 0; j < 64 / W; j++) y[i * 64 / W + j] = ((V *)(x + i))[j] ^ ((V *)(x2 + i * s2))[j];
    for (int e = 0; e < ne; e += BW) {
      bf(t, (u64 *)y + e, 8, n, (u8 *)T);
      for (int j = 0; j < BW && e + j < ne; j++) memcpy(o[e + j] + 32 * k, t + 32 * j, 1536);
    }
  }
};
