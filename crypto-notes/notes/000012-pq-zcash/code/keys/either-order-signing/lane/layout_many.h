// The same for the many-message scheme. Included by layout.h if MANY is defined.
enum { DEL = 512, GAM = 32736, T1 = 67800, S_TOP = 2 * T1 + 1 - (1 << 17), C_OFF = 1024 };
static const i64 B2 = 793865263698;
enum { FILE_ROW = 1824, TOP_ROW = 1856, CONSTANTS = 144, SLOT_BITS = 7, LAYOUT = 0x65646977, LANES_AT = 69696 };
// x: z1 (ten polynomials), then rho (six); w: w1; t: t1; z: z0; s: the shifted forms; n: the slack of the norm
struct Layout {
  int x16, x17, w, t, z, slo, shi, n, stride, words;
  long row(int r, int word) const { return 64l * (stride * r + word); }
  long x(int r, int j, int i, int q) const { return q < 16 ? row(r, 0) + 4096 * j + 16 * i + q : q == 16 ? row(r, x16) + 256 * j + i : row(r, x17) + 256 * (j - 10) + i; }
  long w1(int r, int k, int i, int q) const { return row(r, w) + 2048 * k + 8 * i + q; }
  long t1(int r, int k, int i, int q) const { return row(r, t) + 2048 * ((6 * q + k) / 8) + 8 * i + (6 * q + k) % 8; }
  long z0(int r, int i, int q) const { return row(r, z) + 256 * q + i; }
  long s(int r, int a, int i, int q) const { return q < 16 ? row(r, slo) + 4096 * a + 16 * i + q : row(r, shi) + 512 * (q - 16) + 256 * a + i; }
  long slack(int r, int q) const { return row(r, n) + q; }
  long a(int d, int q) const { return row(ROWS, 0) + (q < 16 ? 16 * d + q : 4096 + 8 * d + q - 16); }
  long c(int d, int q) const { return row(ROWS, 96 + 12 * (d / 64) + q) + d % 64; }
};
static const Layout LAY[2] = {{1024, 1088, 1112, 1304, 1656, 1672, 1800, 1816, FILE_ROW, FILE_ROW * ROWS},
                              {1696, 1760, 1504, 1152, 1784, 1024, 1800, 1816, TOP_ROW, TOP_ROW * ROWS + CONSTANTS}};
static int file_word(Form f, int i) {
  if (f == PLAIN) return i % FILE_ROW > 1816 ? -1 : i;
  int s = i / TOP_ROW, j = i % TOP_ROW;
  if (s >= ROWS || j > 1816) return -1;
  return FILE_ROW * s + (j < 1024 || j >= 1800 ? j : j < 1152 ? j + 648 : j < 1504 ? j + 152 : j < 1696 ? j - 392 : j < 1784 ? j - 672 : j - 128);
}
// (A | b0), centered, and the table of the linear forms: form 128 t + a is the sum of z0[u] cs[(u + 64 t)(2 a + 1) mod 512].
// Slot number 8 j + k modulo 128 holds column j of row k, and slot number a the numbers cs[u (2 a + 1) mod 512], u < 256.
struct Matrix {
  int32_t a[66][256], cs[512];
  const int32_t *at(int k, int j) const { return a[11 * k + j]; }
  int held(int p, int d) const { return p % 8 < 6 && p < 88 ? at(p % 8, p / 8)[d] : 0; }
  int wave(int p, int d) const { return cs[d * (2 * p + 1) % 512]; }
  u64 word(int p, int i) const {
    u64 w = 0;
    if (i < 64) for (int e = 0; e < 4; e++) w |= (u64)((held(p, 4 * i + e) + A_OFF) & 65535) << 16 * e;
    else if (i < 96) for (int e = 0; e < 8; e++) w |= (u64)((held(p, 8 * i - 512 + e) + A_OFF) >> 16) << 8 * e;
    else for (int e = 0; e < 64; e++) w |= (u64)((wave(p, (i - 96) / 12 * 64 + e) + C_OFF) >> (i - 96) % 12 & 1) << e;
    return w;
  }
  // slots with the same words, in the order of the words
  std::vector<Held> held() const {
    std::map<std::vector<u64>, Held> g;
    for (int p = 0; p < 128; p++) for (int h = 0; h < 2; h++) {
      std::vector<u64> w;
      for (int i = 96 * h; i < 96 + 48 * h; i++) w.push_back(word(p, i));
      g[w].first = 96 * h, g[w].words = w, g[w].slots.push_back(p);
    }
    std::vector<Held> o;
    for (auto &x : g) o.push_back(x.second);
    return o;
  }
  void read(const u32 *s) { memcpy(a, s + 16, sizeof a), memcpy(cs, s + 67648 / 4, sizeof cs); }
  bool fits(Form f) const {
    for (int k = 0; k < 6; k++) {
      u64 s = 0, b = 0;
      for (int j = 0; j < 11; j++) for (int i = 0; i < 256; i++) { if (abs(at(k, j)[i]) > A_OFF) return 0; (j < 10 ? s : b) += abs(at(k, j)[i]); }
      if (s + b >> 34 || (s << 16) + 8 * b + (1ul << 35) >= 7ul << 48) return 0;
    }
    for (int i = 0; i < 512; i++) if (abs(cs[i]) > C_OFF || cs[i] != -cs[i ^ 256]) return 0;
    return 1;
  }
};
static void encode_row(const int32_t *x, const int32_t *w, const int32_t *t, const int32_t *z, const int32_t *forms, u64 *o) {
  const Layout &y = LAY[PLAIN];
  memset(o, 0, 8 * FILE_ROW);
  auto put = [&](long p, int b) { o[p >> 6] |= (u64)(b & 1) << (p & 63); };
  i64 n = B2;
  for (int i = 0; i < 256; i++) {
    for (int j = 0; j < 16; j++) { int v = x[256 * j + i], m = j < 10 ? 17 : 18; n -= (i64)v * v; for (int q = 0; q < m; q++) put(y.x(0, j, i, q), v + (1 << m - 1) >> q); }
    for (int k = 0; k < 6; k++) { for (int q = 0; q < 8; q++) put(y.w1(0, k, i, q), w[256 * k + i] >> q); for (int q = 0; q < 14; q++) put(y.t1(0, k, i, q), t[256 * k + i] >> q); }
    for (int q = 0; q < 4; q++) put(y.z0(0, i, q), z[i] >> q);
    for (int a = 0; a < 2; a++) { int v = forms[256 * a + i] + T1; if (v >> 17) v = (v - S_TOP) | 1 << 17; for (int q = 0; q < 18; q++) put(y.s(0, a, i, q), v >> q); }
  }
  o[y.n] = n;
}
enum { P_X = 0, P_Z = 16, P_ZTOP, P_T, P_W = P_T + 6, P_S = P_W + 6, P_STOP = P_S + 2, P_N = P_STOP + 2, P_ROW, P_A = P_ROW * ROWS, P_C, POLYS };
enum { AT_2, AT_M, AT_D }; // the bits of the slack are read with the weights 2^i
static int point_of(int p) { int r = p % P_ROW; return p >= P_A || (r >= P_T && r < P_W) ? AT_D : r == P_N ? AT_2 : AT_M; }
static int planes_of(int p) { int r = p % P_ROW; return p == P_A ? 23 : p == P_C ? 12 : r < 10 ? 17 : r < P_Z ? 18 : r == P_Z ? 3 : r == P_ZTOP ? 1 : r < P_W ? 14 : r < P_S ? 8 : r < P_STOP ? 17 : 1; }
static int entries_of(int p) { return p < P_A && p % P_ROW == P_N ? 64 : 256; }
static long bit_of(int p, int i, int q) {
  const Layout &y = LAY[TOP];
  int s = p / P_ROW, r = p % P_ROW;
  return p == P_A ? y.a(i, q) : p == P_C ? y.c(i, q) : r < P_Z ? y.x(s, r, i, q) : r == P_Z ? y.z0(s, i, q) : r == P_ZTOP ? y.z0(s, i, 3) : r < P_W ? y.t1(s, r - P_T, i, q)
       : r < P_S ? y.w1(s, r - P_W, i, q) : r < P_STOP ? y.s(s, r - P_S, i, q) : r < P_N ? y.s(s, r - P_STOP, i, 17) : y.slack(s, i);
}
