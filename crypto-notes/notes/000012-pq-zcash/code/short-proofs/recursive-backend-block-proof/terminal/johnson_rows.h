// Encoder and tree of the first level, at the Johnson radius (Section 3.4). Rows are over K = GF(2^128), in the
// polynomial basis of Lin, Chung and Han, and are evaluated at points of GF(2^32) in Cantor's basis.
#define BC(x) _mm512_broadcast_i32x4(toX(x))
struct JF {
  const GF &g = field(128);
  F be[32], TB[132];
  Map crd;
  typedef __m256i Y;
  alignas(64) u64 MT[32][16];
  alignas(64) u8 pm[2][64]; // points om(y) = sum y_b be_b, be_(b+1)^2 + be_(b+1) = be_b, low bit 0; bit 32d + 8p + a of
                            // a hashed word is the coordinate at be_a be_8^(p&1) be_16^(p>>1) X^d
  static void inv(F *B, F *I) {
    for (int i = 0; i < 128; i++) I[i] = (F)1 << i;
    for (int c = 0; c < 128; c++) {
      int q = c;
      while (!(B[q] >> c & 1))
        if (++q > 127) exit(2);
      swap(B[q], B[c]);
      swap(I[q], I[c]);
      for (int i = 0; i < 128; i++)
        if (i != c && B[i] >> c & 1) B[i] ^= B[c], I[i] ^= I[c];
    }
  }
  JF() {
    F B[128], I[128];
    for (int i = 0; i < 128; i++) B[i] = i ? g.FB[128 + i] ^ (F)1 << i : g.bs[0];
    inv(B, I);
    crd.build(I, 128, 0);
    be[0] = 1;
    for (int i = 1; i < 32; i++)
      if ((be[i] = crd(be[i - 1])) & 1) exit(2);
    for (int i = 0; i < 128; i++)
      B[i] = TB[i] = g.mul(g.mul(be[i & 7], (F)1 << i / 32), g.mul(i & 8 ? be[8] : 1, i & 16 ? be[16] : 1));
    inv(B, I);
    crd.build(I, 128, 0);
    crd.gfni();
    memset(MT, 0, sizeof MT);
    for (int b = 0; b < 32; b++)
      for (int j = 0; j < 32; j++) {
        F v = crd(g.mul(be[b], TB[j]));
        if (v >> 32) exit(2);
        for (int o = 0; o < 32; o++)
          if (v >> o & 1) MT[b][(o / 8 ^ j / 8) * 4 + o / 8] |= 1ULL << 8 * (7 - o % 8) + j % 8;
      }
    for (int i = 0; i < 64; i++) pm[1][pm[0][i] = i / 32 * 32 + i % 8 * 4 + i / 8 % 4] = i;
  }
  F om(u64 y) const {
    F r = 0;
    for (; y; y &= y - 1) r ^= be[__builtin_ctzll(y)];
    return r;
  }
  void ten(F x, F c, size_t k, F *lo, F *hi, int st = 1) const {
    lo[0] = 1;
    hi[0] = c;
    for (int i = 0; i < 8 || 256ULL << (i - 8) < k; i++) {
      if (i < 8)
        for (int j = 0; j < 1 << i; j++) lo[j + (1 << i)] = g.mul(lo[j], x);
      else
        for (int j = 0, h = 1 << i - 8; j < h; j++) hi[st * (j + h)] = g.mul(hi[st * j], x);
      x = g.mul(x, x ^ 1);
    }
  } // c X_I(x) = lo[I & 255] hi[I >> 8]
  static size_t nh(size_t k) {
    size_t h = 1;
    while (256 * h < k) h *= 2;
    return h;
  }
  void tw(int i, u64 y, Z *o) const {
    o[0] = o[1] = _mm512_setzero_si512();
    for (y = y >> i + 1 << 1; y; y &= y - 1) o[0] ^= LD(MT[__builtin_ctzll(y)]), o[1] ^= LD(MT[__builtin_ctzll(y)] + 8);
  }
#define AF(x, m) _mm512_gf2p8affine_epi64_epi8(x, m, 0)
  template <int N> static inline __attribute__((always_inline)) void bf(Z &a, Z &b, const Z *m) {
    if (N < 2)
      a ^= AF(b, m[0]);
    else
      a = X3(a, AF(b, m[0]), AF(_mm512_shuffle_epi32(b, (_MM_PERM_ENUM)0x4e), m[1]));
    if (N > 2) a = X3(a, AF(_mm512_permutex_epi64(b, 0x4e), m[2]), AF(_mm512_permutex_epi64(b, 0x1b), m[3]));
    b ^= a;
  }
  struct Cx {
    const Z *LT, *cb;
    int E, c2, c4;
    template <int N> inline void T(int i, int c, Z *m) const {
      for (int e = 0; e < N; e++)
        m[e] = _mm512_broadcast_i64x4(((Y *)(LT + 2 * (c + (1 << i))))[e] ^ ((Y *)(cb + 2 * i))[e]);
    }
  }; // levels below c2 (c4) have twiddles outside GF(2^8) (GF(2^16))
  template <int A> static void r2(Z *a, const Z *s, int i, int c, const Cx &x) {
    Z m[A];
    x.T<A>(i, c, m);
    for (int z = 0, n = x.E << i; z < n; z++) {
      Z u = s[z], w = s[z + n];
      bf<A>(u, w, m);
      a[z] = u;
      a[z + n] = w;
    }
  }
  template <int A, int B> static void r4(Z *a, const Z *s, int i, int c, const Cx &x) {
    Z m[A], p[B], q[B];
    x.T<A>(i, c, m);
    x.T<B>(i - 1, c, p);
    x.T<B>(i - 1, c + (1 << i), q);
    for (int z = 0, n = x.E << i - 1; z < n; z++) {
      Z u = s[z], y = s[z + n], v = s[z + 2 * n], w = s[z + 3 * n];
      bf<A>(u, v, m);
      bf<A>(y, w, m);
      bf<B>(u, y, p);
      bf<B>(v, w, q);
      a[z] = u;
      a[z + n] = y;
      a[z + 2 * n] = v;
      a[z + 3 * n] = w;
    }
  }
  template <class Fn> static void go(Z *a, const Z *s, int i, int c, const Cx &x, Fn &fn) {
    int o = i & 1, h = 1 << i - o;
    if (!o)
      (i < x.c4 ? r2<4> : i < x.c2 ? r2<2> : r2<1>)(a, s, i, c, x);
    else
      (i < x.c4    ? r4<4, 4>
       : i == x.c4 ? r4<2, 4>
       : i < x.c2  ? r4<2, 2>
       : i == x.c2 ? r4<1, 2>
                   : r4<1, 1>)(a, s, i, c, x);
    if (i > 1)
      for (int e = 0; e < 2 << o; e++) go(a + e * h * x.E, a + e * h * x.E, i - 1 - o, c + e * h, x, fn);
    if (i == 3) fn(a, c);
  }
  // co: k columns of 4 E words (rp are hashed), zero up to 2^K columns
  void tree(KTree &t, const Z *c_, size_t k, int E, int rp) const {
    int K = 6, P = 4, nb = nblk(16 * rp, t.iv);
    while (1ULL << K < k) K++;
    while (P < K - 1 && E << P + 7 <= 500000) P++;
    int T = K - P, G = max(1, min(E, 2048 >> T)), ng = (E + G - 1) / G, kh = (k - 1 >> P) + 1;
    G = (E + ng - 1) / ng;
    u64 n = t.F_.n, nc = (n - 1 >> K) + 1, B = max<u64>(1, min<u64>(nc, (3 << 20) / ((u64)E << K)));
    t.lv.resize(t.F_.dep[0] + 1);
    t.lv[0].resize(n + 72);
    UV<Z> L1(2 << T), L2(2 << P), co((size_t)kh * E << P);
    for (int i = 0; i < K; i++)
      for (int q = 0, j = i < P ? i : i - P; q < 1 << (i < P ? P : T); q += 2 << j)
        tw(i, i < P ? q : (u64)q << P, &(i < P ? L2 : L1)[2 * (q + (1 << j))]);
    Z *bu = amalloc<Z>((B * E << K) + 8), p0 = LD(pm[0]), p1 = LD(pm[1]);
    _Pragma("omp parallel")
    {
      Z *s = amalloc<Z>((2 * G << T) + (E << P) + 16 * E), *w = s + (G << T), *b2 = w + (G << T), cb[64];
      auto no = [](Z *, int) {};
      _Pragma("omp for")
      for (size_t i = 0; i < (size_t)kh << P; i += 16) {
        crd.many((F *)(c_ + i * E), (F *)b2, 64 * E);
        for (int j = 0; j < 16 * E; j++) {
          int z = j % E, z0 = z / G * G, e = min(G, E - z0);
          co[((i + j / E & (1 << P) - 1) * E + z0) * kh + (i >> P) * e + z - z0] = _mm512_permutexvar_epi8(p0, b2[j]);
        }
      }
      for (u64 c0 = 0; c0 < nc; c0 += B) {
        u64 m = min(B, nc - c0);
        int lg = 64 - __builtin_clzll((c0 + m << K) - 1);
        _Pragma("omp for schedule(dynamic,4)")
        for (int v = 0; v < ng << P; v++) {
          int lo = v / ng, z0 = v % ng * G, e = min(G, E - z0);
          memcpy(s, &co[((size_t)lo * E + z0) * kh], 64 * e * kh);
          memset(s + e * kh, 0, 64 * e * ((1 << T) - kh));
          for (u64 c = 0; c < m; c++) {
            for (int i = 0; i < T; i++) tw(P + i, c0 + c << K, cb + 2 * i);
            go(w, s, T - 1, 0, {&L1[0], cb, e, lg - 8 - P, lg - 16 - P}, no);
            Z *o = bu + ((c << K) + lo) * E + z0;
            for (int h = 0; h < 1 << T; h++)
              for (int z = 0; z < e; z++) _mm512_stream_si512(o + ((size_t)h << P) * E + z, w[h * e + z]);
          }
        }
        _Pragma("omp for schedule(dynamic)")
        for (u64 v = 0; v < m << T; v++) {
          u64 y = (c0 << K) + (v << P);
          if (y >= n) continue;
          for (int i = 0; i < P; i++) tw(i, y, cb + 2 * i);
          auto fn = [&](Z *p, int c) {
            for (int i = 0; i < 16 * E; i++) p[i] = _mm512_permutexvar_epi8(p1, p[i]);
            for (int i = 0; i < 16 && y + c + i < n; i += 8) {
              Z a[32];
              u8 *q = (u8 *)(p + i * E);
              for (int b = 0, l = 16 * rp; b < nb; b++) {
                if (!SP_ || !b)
                  for (int j = 4 * !!b; j < 32; j++) a[j] = _mm512_set1_epi64(j < 4 && t.iv ? t.iv[j] : 0);
                int o = (b ? SP_ : !t.iv) ? 0 : 4, u = min(l, 160 + 7 * SP_ - 8 * o);
                Z &e = a[o + u / 8], z = e;
                kabs(a + o, q, 64 * E, u + 7 >> 3);
                e = z ^ (e ^ z) & _mm512_set1_epi64((1ULL << u % 8 * 8) - 1);
                q += u;
                l -= u;
                if (!SP_ || b == nb - 1)
                  a[TL] ^=
                      _mm512_set1_epi64(ktag(t.ly, 2, t.jo + b, y + c + i)) + _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);
                else
                  a[TL] ^= _mm512_set1_epi64(4ULL + t.ly << 56);
                (SP_ && b < nb - 1 ? kx_a : kx_d)(a, a, RC + 24 - t.R);
              }
              dg8(a, &t.lv[0][y + c + i]);
            }
          };
          go(b2, bu + (v << P) * E, P - 1, 0, {&L2[0], cb, E, lg - 8, lg - 16}, fn);
        }
      }
      free(s);
    }
    free(bu);
    cntKec += n * nb;
    t.upper();
  }
  // values of all rows at m points: o[s 4E + row]
  UV<F> eval(const Z *co, size_t k, int E, const vector<F> &x) const {
    size_t m = x.size(), H = nh(k);
    UV<F> lo(256 * m), hi(H * m), o(4 * E * m);
    memset(&o[0], 0, 64 * E * m);
    for (size_t s = 0; s < m; s++) ten(x[s], 1, k, &lo[256 * s], &hi[H * s]);
    _Pragma("omp parallel")
    {
      UV<Z> a(E * m);
      memset(&a[0], 0, 64 * E * m);
      _Pragma("omp for schedule(dynamic)")
      for (size_t h = 0; h < (k + 255) / 256; h++)
        for (int z = 0; z < E; z += 2)
          for (size_t s = 0; s < m; s++) {
            const Z *p = co + 256 * h * E + z;
            Z l[6] = {};
            for (int i = 0; i < 256; i++, p += E) {
              Z y = BC(lo[256 * s + i]);
              for (int e = 0; e < 2; e++)
                l[3 * e] ^= CZ(y, p[e], 0), l[3 * e + 1] = X3(l[3 * e + 1], CZ(y, p[e], 1), CZ(y, p[e], 16)),
                                                      l[3 * e + 2] ^= CZ(y, p[e], 17);
            }
            for (int e = 0; e < 2 && z + e < E; e++)
              a[s * E + z + e] ^= g.mulX(BC(hi[H * s + h]), g.red(l[3 * e], l[3 * e + 1], l[3 * e + 2]));
          }
      _Pragma("omp critical")
      for (size_t i = 0; i < E * m; i++) STO(&o[4 * i], LD(&o[4 * i]) ^ a[i]);
    }
    return o;
  }
  // A[I] += sum_s c_s X_I(x_s), I < k; A has room for a multiple of 256
  void add(F *A, size_t k, const vector<F> &x, const vector<F> &c) const {
    size_t m = x.size(), H = nh(k);
    UV<F> lo(512 * m), hi(2 * H * m);
    for (size_t s = 0; s < m; s++) {
      F t[256];
      ten(x[s], c[s], k, t, &hi[2 * s], 2 * m);
      for (int i = 0; i < 256; i++)
        lo[(i / 4 * m + s) * 8 + i % 4] = t[i], lo[(i / 4 * m + s) * 8 + 4 + i % 4] = t[i] ^ t[i] >> 64;
    }
    for (size_t i = 0; i < H * m; i++) hi[2 * i + 1] = hi[2 * i] ^ hi[2 * i] >> 64;
    _Pragma("omp parallel for")
    for (size_t h = 0; h < (k + 255) / 256; h++)
      for (int i = 0; i < 64; i += 2) {
        Z l[6] = {};
        const F *p = &lo[8 * m * i], *y = &hi[2 * m * h];
        for (size_t s = 0; s < m; s++, p += 8, y += 2) {
          Z a = BC(y[0]), b = BC(y[1]);
          for (int e = 0; e < 2; e++) {
            Z u = LD(p + 8 * m * e);
            l[3 * e] ^= CZ(a, u, 0);
            l[3 * e + 2] ^= CZ(a, u, 17);
            l[3 * e + 1] ^= CZ(b, LD(p + 8 * m * e + 4), 0);
          }
        }
        for (int e = 0; e < 2; e++) {
          F *o = A + 256 * h + 4 * i + 4 * e;
          STO(o, LD(o) ^ g.red(l[3 * e], X3(l[3 * e], l[3 * e + 1], l[3 * e + 2]), l[3 * e + 2]));
        }
      }
    memset(A + k, 0, 16 * (-k & 255));
  }
};
// shape of the level: tensor place t = client + kc rho; data rows rho < r1 in rising order of the places not spare; the
// first spare place of client 0 is R
struct JS {
  int kc, jc, r1, R, rp, E, zk, T, b0, q, np;
  size_t k;
  VI ar, at, rho; // at[t] = row in a column or -1; rho[j] = place of data row j
  JS(const LP &p, int kc, int m, int nb, int ny) : kc(kc) {
    jc = p.I("jc");
    ar = p.V("ja");
    zk = p.I("zk", 0);
    q = p.I("jq");
    np = p.I("jnp");
    BAD(jc < 1 || jc > 64 || q > 99 || np > 32 || ar.empty())
    r1 = (m + jc - 1) / jc;
    R
      = 1;
    int s0 = p.I("js", 1);
    for (int w : ar) {
      BAD(w < 2 || w > 16 || R < kc && (kc % R || (R * w <= kc ? kc % (R * w) : R * w % kc)))
      if (R <= kc && &w != &ar.back()) s0 = max(1, R * w / kc);
      R
        *= w;
      BAD(R > 512)
    }
    int n = R / kc, sp = n - r1;
    BAD(R % kc || sp < zk || s0 < 1 || s0 + sp >= n + !zk)
    at.assign(R, -1);
    rp = 0;
    for (int i = 0; i < n; i++) {
      bool d = i < s0 || i >= s0 + sp;
      if (d) rho.push_back(i);
      for (int c = 0; c < kc; c++)
        if (d || zk && i == s0 && !c) at[c + kc * i] = rp++;
    }
    rR = zk ? at[kc * s0] : -1;
    if (zk)
      for (int i = 0, P = 1; i < ar.size(); P *= ar[i++])
        for (int u = 0; u < 2 * ar[i]; u++) {
          int f = 0;
          for (int x = 0; x < P; x++) f |= ~at[x + P * (u / 2) + u % 2 * (R - P * ar[i])];
          BAD(!f)
        } // each cross term has its mask cell
    E = (rp + 3) / 4;
    T = zk * (q + np + 1);
    b0 = T + 2 * zk + ny;
    k = b0 + (size_t)jc * nb;
    BAD(at[0] || at[R - 1] != rp - 1 || rp < 4 || ar.size() < 2 || k != p.I("jk") || nblk(16 * rp, 1) > 99)
  }
  int rR;
};
static const JF &jf() {
  static JF x;
  return x;
}
