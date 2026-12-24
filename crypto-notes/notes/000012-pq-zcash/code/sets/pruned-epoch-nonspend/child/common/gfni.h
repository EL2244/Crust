// gfni.h: GFNI butterflies in the tower basis. Unit = 16 words; a[q], b[q] = byte planes 2(q&3), 2(q&3)+1 of words 8(q>>2)..
struct Un {
  VQ a, b;
};
AI Un operator^(Un x, Un y) { return {x.a ^ y.a, x.b ^ y.b}; }
#define GA(x, m) (VQ) _mm512_gf2p8affine_epi64_epi8((VI)(x), (VI)(m), 0)
static u64 GT[4][256][16] __attribute__((aligned(64)));
static VQ GC[2][16], GP[4];
static u64 gmat(const u64 *c, int o, int i) {
  u64 m = 0;
  for (int r = 0; r < 8; r++)
    for (int k = 0; k < 8; k++) m |= (c[8 * i + k] >> 8 * o + r & 1) << 8 * (7 - r) + k;
  return m;
} // c[z] = image of bit z
static void gf_init(const u64 *BT) {
  u64 a[64], v[64], c[64];
  for (int i = 0; i < 64; i++) a[i] = BT[i], v[i] = 1ull << i;
  for (int z = 0; z < 64; z++) {
    int p = z;
    while (!(a[p] >> z & 1)) p++;
    std::swap(a[p], a[z]);
    std::swap(v[p], v[z]);
    for (int i = 0; i < 64; i++)
      if (i != z && a[i] >> z & 1) a[i] ^= a[z], v[i] ^= v[z];
  }
  static const u8 O[16][2] = {{0, 0}, {2, 2}, {0, 1}, {2, 3}, {1, 0}, {3, 2}, {1, 1}, {3, 3},
                              {0, 2}, {2, 0}, {0, 3}, {2, 1}, {1, 2}, {3, 0}, {1, 3}, {3, 1}};
  for (int b = 0; b < 32; b++) {
    for (int z = 0; z < 32; z++) {
      u64 x = km(CB[b], BT[z]);
      c[z] = 0;
      for (; x; x &= x - 1) c[z] ^= v[__builtin_ctzll(x)];
    }
    for (int j = 0; j < 16; j++) {
      u64 m = gmat(c, O[j][0], O[j][1]);
      for (int i = 0; i < 1 << b % 8; i++) GT[b / 8][i + (1 << b % 8)][j] = GT[b / 8][i][j] ^ m;
    }
  }
  for (int u = 0; u < 2; u++)
    for (int j = 0; j < 16; j++)
      for (int q = 0; q < 8; q++) GC[u][j][q] = gmat(u ? v : BT, 2 * (q & 3) + j / 8, 2 * (q & 3 ^ j / 2 % 4) + j % 2);
  for (int i = 0; i < 128; i++) {
    int h = i / 64, q = i / 8 % 8, e = i % 8, s = 64 * (q >> 2) + 8 * e + 2 * (q & 3) + h;
    ((u8 *)GP)[i] = s;
    ((u8 *)(GP + 2))[s] = i;
  }
}
AI Un gper(Un x, const VQ *p) {
  return {(VQ)_mm512_permutex2var_epi8((VI)x.a, (VI)p[0], (VI)x.b), (VQ)_mm512_permutex2var_epi8((VI)x.a, (VI)p[1], (VI)x.b)};
}
#define SW(x) (VQ) _mm512_shuffle_epi32((VI)(x), (_MM_PERM_ENUM)0x4e)
AI Un gcv(Un x, const VQ *m) {
  VQ s[8] = {x.a,
             x.b,
             SW(x.a),
             SW(x.b),
             (VQ)_mm512_permutex_epi64((VI)x.a, 0x4e),
             (VQ)_mm512_permutex_epi64((VI)x.b, 0x4e),
             (VQ)_mm512_permutex_epi64((VI)x.a, 0x1b),
             (VQ)_mm512_permutex_epi64((VI)x.b, 0x1b)},
     a = {}, b = {};
  UN for (int j = 0; j < 8; j += 2) a ^= GA(s[j], m[j]) ^ GA(s[j + 1], m[j + 1]), b ^= GA(s[j], m[8 + j]) ^ GA(s[j + 1], m[9 + j]);
  return {a, b};
}
template <int W> struct GW;
template <> struct GW<0> {
  u64 m[4];
  void set(u64 y) { UN for (int j = 0; j < 4; j++) m[j] = GT[0][y & 255][2 * j] ^ GT[1][y >> 8][2 * j]; }
  __attribute__((always_inline)) Un mac(Un s, Un x, u64 d = 0) const {
    VQ z = {};
    return {s.a ^ GA(x.a, z + (m[0] ^ d)) ^ GA(x.b, z + m[1]), s.b ^ GA(x.a, z + m[2]) ^ GA(x.b, z + (m[3] ^ d))};
  }
};
template <> struct GW<1> {
  VQ m[8];
  void set(u64 y) {
    VQ t[2];
    UN for (int j = 0; j < 2; j++) t[j] =
        ((VQ *)GT[0][y & 255])[j] ^ ((VQ *)GT[1][y >> 8 & 255])[j] ^ ((VQ *)GT[2][y >> 16 & 255])[j] ^ ((VQ *)GT[3][y >> 24])[j];
    UN for (int j = 0; j < 8; j++) m[j] = (VQ)_mm512_broadcast_i32x4(((__m128i *)t)[j]);
  }
  __attribute__((always_inline)) Un mac(Un s, Un x, u64 d = 0) const {
    VQ p = SW(x.a), q = SW(x.b);
    return {(s.a ^ GA(x.a, m[0] ^ d) ^ GA(x.b, m[1])) ^ GA(p, m[4]) ^ GA(q, m[5]),
            (s.b ^ GA(x.a, m[2]) ^ GA(x.b, m[3] ^ d)) ^ GA(p, m[6]) ^ GA(q, m[7])};
  }
}; // d: matrix of an added element of GF(256)
template <int W> static void g1(Un *d, const Un *s, long h, long val, u64 y) {
  GW<W> T;
  T.set(y);
  long n = std::max(0L, std::min(h, val - h));
  for (long i = 0; i < n; i++) {
    Un b = s[i + h], a = T.mac(s[i], b);
    d[i] = a;
    d[i + h] = a ^ b;
  }
  for (long i = n; i < h; i++) d[i] = d[i + h] = i < val ? s[i] : Un{};
}
template <int W, int C> static void g3(Un *d, const Un *s, long q, long val, long y) {
  GW<W> T[3];
  for (int j = 0; j < 3; j++) T[j].set(y >> 2 - j);
  u64 e[4];
  for (int j = 0; j < 4; j++) e[j] = GT[0][2 * j][0];
  for (long i = 0; i < q; i++) {
    Un a[8];
    UN for (int j = 0; j < 4; j++) {
      a[j] = s[i + j * q];
      if (!C || i + (j + 4) * q < val) a[j + 4] = s[i + (j + 4) * q], a[j] = T[0].mac(a[j], a[j + 4]), a[j + 4] = a[j + 4] ^ a[j];
      else a[j + 4] = a[j];
    }
    UN for (int j = 0; j < 4; j++) {
      int u = j / 2 * 4 + j % 2;
      a[u] = T[1].mac(a[u], a[u + 2], e[j / 2]);
      a[u + 2] = a[u + 2] ^ a[u];
    }
    UN for (int j = 0; j < 4; j++) {
      a[2 * j] = T[2].mac(a[2 * j], a[2 * j + 1], e[j]);
      d[i + 2 * j * q] = a[2 * j];
      d[i + (2 * j + 1) * q] = a[2 * j] ^ a[2 * j + 1];
    }
  }
}
template <int W, int F> AI void g2(Un *d, int q, int n, long y) {
  GW<W> T, A;
  T.set(y >> 1);
  A.set(y);
  for (int k = 0; k < n; k++, d += 4 * q) {
    u64 t = GT[0][2 * k][0], u = GT[0][4 * k][0], v = GT[0][4 * k + 2][0];
    for (int i = 0; i < q; i++) {
      Un c = d[i + 2 * q], e = d[i + 3 * q], a = T.mac(d[i], c, t), b = T.mac(d[i + q], e, t);
      c = c ^ a;
      e = e ^ b;
      a = A.mac(a, b, u);
      c = A.mac(c, e, v);
      d[i] = a;
      d[i + q] = a ^ b;
      d[i + 2 * q] = c;
      d[i + 3 * q] = c ^ e;
    }
  }
} // n blocks of two levels, y = x >> lower level
static void gb1(VQ *d, const VQ *s, long h, long val, u64 y) { (y >> 16 ? g1<1> : g1<0>)((Un *)d, (Un *)s, h / 2, val / 2, y); }
static void gb2(VQ *d, int q, int n, long y) {
  if (y >> 16) g2<1, 0>((Un *)d, q / 2, n, y);
  else g2<0, 0>((Un *)d, q / 2, n, y);
}
template <int C> static void gb3(VQ *d, const VQ *s, long q, long val, long y) {
  (y >> 16 ? g3<1, C> : g3<0, C>)((Un *)d, (Un *)s, q / 2, val / 2, y);
}
static void gfs(VQ *d, int lv, long x, int nv) {
  int l = lv;
  if (l & 1) gb1(d, d, nv << l - 1, nv << l, x >> l - 1), l--;
  for (; l; l -= 2) gb2(d, nv << l - 2, 1 << lv - l, x >> l - 2);
  Un *u = (Un *)d;
  for (int i = 0; i < nv / 2 << lv; i++) u[i] = gper(gcv(u[i], GC[0]), GP + 2);
} // last levels, then back to words
