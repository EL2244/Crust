// weights as byte planes (a lane of 64 places = n registers), carried as R(v) = the first 8n bits of v/f in 1/X. Symbol
// 8g + a of a layer holds octet a of lanes g s8 .. g s8 + s8 - 1, left bits in the dual basis
#define AF(x, m) _mm512_gf2p8affine_epi64_epi8(x, m, 0)
#define UN _Pragma("GCC unroll 17")
#ifdef AVX2_BUILD
#define KEEP_IN_REGISTER(...)
#define AFFINE_BROADCAST(r, x, m) r = _mm512_gf2p8affine_epi64_epi8(x, _mm512_set1_epi64(m), 0)
#else
#define KEEP_IN_REGISTER(...) asm("" : __VA_ARGS__)
#define AFFINE_BROADCAST(r, x, m) asm("vgf2p8affineqb $0,%2%{1to8%},%1,%0" : "=v"(r) : "v"(x), "m"(m))
#endif
constexpr int tsz(int H) { return H > 1 ? 3 * tsz(H / 2) : 1; }
template <int H> static AI void tpre(const Z *t, Z *o) {
  if constexpr (H == 1)
    *o = *t;
  else {
    Z a[H], b[H];
    tpre<H / 2>(t + H / 2, o);
    UN
    for (int i = 0; i < H - 1; i++) a[i] = t[i] ^ t[H / 2 + i];
    tpre<H / 2>(a, o + tsz(H / 2));
    UN
    for (int i = 0; i < H - 1; i++) b[i] = t[H + i] ^ t[H / 2 + i];
    tpre<H / 2>(b, o + 2 * tsz(H / 2));
  }
}
// y[0..O) = [A] y + T x[0..I), T block Toeplitz of size H, by Karatsuba
template <int H, int O, int I, int A> static AI void tmv(const Z *t, const Z *x, Z *y) {
  constexpr int h = H / 2, o1 = min(O, h), i1 = min(I, h);
  if constexpr (H == 2) {
    Z p = AF(I > 1 ? x[0] ^ x[1] : x[0], t[0]);
    if (O > 1) y[1] = A ? X3(y[1], p, AF(x[0], t[2])) : p ^ AF(x[0], t[2]);
    y[0] = I > 1 ? A ? X3(y[0], p, AF(x[1], t[1])) : p ^ AF(x[1], t[1]) : A ? y[0] ^ p : p;
  } else {
    Z s[h], p[h];
    UN
    for (int i = 0; i < i1; i++) s[i] = i + h < I ? x[i] ^ x[i + h] : x[i];
    if (A) UN
    for (int i = 0; i < o1; i++) p[i] = y[i];
    tmv<h, o1, i1, A>(t, s, y);
    if constexpr (O > h) {
      UN
      for (int i = 0; i < O - h; i++) y[h + i] = A ? X3(y[h + i], y[i], p[i]) : y[i];
      tmv<h, O - h, i1, 1>(t + 2 * tsz(h), x, y + h);
    }
    if constexpr (I > h) tmv<h, o1, I - h, 1>(t + tsz(h), x + h, y);
  }
}
template <int n> struct VP {
  KBatch &B;
  const GF &f;
  vector<And> &E;
  int s8, no, pl, nh;
  vector<int> of;
  UV<u64> PM, RM, acc;
  u64 fx[9];
  alignas(64) F ri[128];
  alignas(64) u8 io[128];
  struct Gr {
    Z t[tsz(16) + 16], c[64];
  };
  enum { CH = 8, DS = 60 * CH + 3 };
  struct W {
    Z *q, *j, a[25 * n], b[60 * n], c[6 * n], r[26 * n], k[276 * n], o[DS * n];
    Gr g[30];
    int id[30];
    F t[ST + 8];
    u32 z;
  };
  Z ix[64], cm[8];
  int tp[8][2], nt = 0, S;
  static constexpr int RO[25] = {0,  1,  62, 28, 27, 36, 44, 6,  55, 20, 3,  10, 43,
                                 25, 39, 41, 45, 15, 21, 8,  18, 2,  61, 56, 14};
  static constexpr int PF(int l) { return (l % 5 * 2 + l / 5 * 3) % 5 * 5 + l / 5; }
  F rinv(F a) { return (a ^ toF(CL(toX(a), f.LX, 1)) >> 64) & f.hiM; }
  VP(KBatch &b, vector<And> &e, const GF &K, const Map &ph, const vector<F> &uw, bool P)
      : B(b), f(*b.f), E(e), s8(b.s8), no(K.s + 15 >> 4), pl(b.pl), nh(b.nu / b.up) {
    alignas(64) F t[160] = {}, w[136];
    Z M[32];
    for (int i = 0; i < 128; i++)
      io[i] = i, ri[i] = i < 128 - 8 * n ? 0 : rinv((F)1 << i), t[i] = toF(CL(toX((F)1 << i), f.LX, 1)) >> 192 - 8 * n;
    gmat(t, 16, M);
    if (B.J > 9 || pl < 8 || f.low >> 16) exit(2);
    S = pl + 7 >> 3;
    for (int i = 0; i < 2 * B.J + 2; i++)
      for (int k = 0, s = 0; k <= B.C; s += B.lanes(i / 2, i % 2 * B.m31 * B.nu * B.C + k++)) of.push_back(s);
    for (int i = 0; i < 64; i++) ix[i] = LD(io + i);
    for (int i = 0; i < 2; i++)
      for (int u = 8 * i + 1; u < 16; u++)
        if (f.low >> u & 1)
          cm[nt] = _mm512_set1_epi64(~0ULL >> 64 - 8 * min(8, u - 8 * i)), tp[nt][0] = i,
          tp[nt++][1] = 321 - 8 * n - u + 8 * i;
    for (int i = 0; i < 9; i++) fx[i] = ((u64 *)M)[16 * (15 - i % 3) + i / 3];
    if (!P) {
      PM.resize(256 * s8 * (B.J + 1));
      Z rv = LD(io) ^ _mm512_set1_epi8(7);
      for (int d = 1; d <= B.J; d++) {
        E[d].phi.many(ri, t, 128);
        for (int i = 0; i < 128; i++) w[i] = t[i] << f.SH;
        for (int i = 0; i < s8; i++) {
          gmat(t + 128 - 8 * n, n, M);
          for (int j = 0; j < 2 * n; j++) STO(&PM[256 * (d * s8 + i) + 8 * j], _mm512_shuffle_epi8(M[j], rv));
          for (int j = 0; j < 128; j += 4) STO(w + j, f.x4(f.x4(LD(w + j))));
          shrS(f, w, t, 128);
        }
      }
    }
    RM.assign((size_t)nh * S * n * 128, 0);
    acc.assign(B.W / K.s * 2 + 16, 0);
    _Pragma("omp parallel for collapse(2)")
    for (int h = 0; h < nh; h++)
      for (int v0 = 0; v0 < pl; v0 += 32) {
        int g = B.up;
        UV<F> e(128 * g + 136);
        F *w = &e[128 * g];
        for (int i = 0; i < g; i++) f.tabm(uw[h * g + i], ri, w, 128), ph.many(w, &e[128 * i], 128);
        for (int v = v0; v < min(pl, v0 + 32); v++) {
          Z M[32];
          for (int z = 128 - 8 * n; z < 128; z += 4) {
            Z a = _mm512_setzero_si512(), b = a, c = a;
            for (int i = 0; i < g; i++) {
              Z x = _mm512_broadcast_i32x4(toX(K.bsS[i * pl + v])), y = LD(&e[128 * i + z]);
              a ^= CZ(x, y, 0);
              b = X3(b, CZ(x, y, 1), CZ(x, y, 16));
              c ^= CZ(x, y, 17);
            }
            STO(w + z, K.red(a, b, c));
          }
          shrS(K, w, w, 128);
          gmat(w + 128 - 8 * n, n, M);
          for (int o = 0; o < 16; o++)
            for (int j = 0; j < n; j++)
              RM[((((h * 2 + o / 8) * S + v / 8) * n + j) * 8 + o % 8) * 8 + v % 8] = ((u64 *)M)[16 * j + o];
        }
      }
  }
  void cv(const F *s, Z *o, int m) {
    static const struct PT {
      alignas(64) u8 a[2][64];
      PT() {
        for (int j = 0; j < 64; j++) a[0][j] = j % 8 * 16 + j / 8, a[1][j] = a[0][j] + 8;
      }
    } pt;
    for (; m--; s += 64, o += n) {
      Z t[16];
      UN
      for (int h = 0; h < 2; h++) {
        UN
        for (int a = 0; a < 8; a++)
          t[8 * h + a] = _mm512_permutex2var_epi8(LD(s + 8 * a), LD(pt.a[h]), LD(s + 8 * a + 4));
        tr8(t + 8 * h);
      }
      UN
      for (int i = 0; i < 9; i++)
        if (i / 3 + i % 3 < 3) t[16 - n + i / 3] ^= GA(t[15 - i % 3], fx[i]);
      UN
      for (int j = 0; j < n; j++) o[j] = t[16 - n + j];
    }
  }
  AI void seq(Z a, Z b, Z *v) {
    Z e = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), l = _mm512_permutex2var_epi64(a, e, b),
      h = _mm512_permutex2var_epi64(a, e + _mm512_set1_epi64(1), b), L = _mm512_broadcast_i32x4(f.LX);
    v[8] = h;
    v[9] = _mm512_srli_epi64(h, 32);
    UN
    for (int i = 6; i >= 0; i -= 2) {
      a = CZ(h, L, 0);
      b = CZ(h, L, 1);
      v[i] = h = l ^ _mm512_unpackhi_epi64(a, b);
      l = _mm512_unpacklo_epi64(a, b);
      v[i + 1] = _mm512_shrdi_epi64(h, v[i + 2], 32);
    }
  } // v[c] = bits 32c.. of the first 320 bits of w/f
  static AI Z win(const Z *v, u64 k, int o) {
    return _mm512_multishift_epi64_epi8(_mm512_set1_epi64(k + o % 32 * 0x0101010101010101ULL), v[o / 32]);
  }
  __attribute__((noinline)) void grp(int d, long g, Gr &G) {
    Z v[13] = {}, t[32], y = _mm512_broadcast_i32x4(toX(f.bs[f.s - 1]));
    const F *p = &E[d].wu[8 * g];
    seq(LD(p), LD(p + 4), v);
    _Pragma("GCC unroll 32")
    for (int i = 0; i < 32; i++)
      t[i] =
          i < 16 - n || i > 15 + n ? _mm512_setzero_si512() : win(v, 0x0001020304050607ULL, 8 * (i - 15) + 305 - 8 * n);
    tpre<16>(t, G.t);
    if (n > 15) memcpy(G.t + tsz(16), t + 16, 1024);
    p = &E[d].wy[8 * g];
    seq(f.mulX(y, LD(p)), f.mulX(y, LD(p + 4)), v);
    int o = 321 - 8 * n - f.s;
    Z k = _mm512_set1_epi64(0x0706050403020100ULL), e = _mm512_set1_epi8(8);
    UN
    for (int i = 0; i < 9; i++) t[i] = _mm512_shrdv_epi64(v[i + 2], v[i + 4], _mm512_set1_epi64(o - 64));
    UN
    for (int i = 0; i < 4; i++) t[12 + i] = k, k += e;
    _Pragma("GCC unroll 32")
    for (int j = 0; j < 2 * n - 1; j++) G.c[32 + j] = _mm512_multishift_epi64_epi8(t[12 + j % 4], t[j / 4]);
    for (int i = 0, u = 0; i < 2; i++) {
      Z x[n];
      UN
      for (int j = 0; j < n; j++) x[j] = G.c[32 + i + j];
      for (; u < nt && tp[u][0] == i; u++) {
        const Z *z = v + tp[u][1] / 32;
        Z h = _mm512_set1_epi64(tp[u][1] % 32);
        UN
        for (int j = 0; j < n; j += 4) {
          Z s = _mm512_shrdv_epi64(z[j / 4], z[j / 4 + 2], h);
          UN
          for (int a = j; a < min(n, j + 4); a++)
            x[a] = _mm512_ternarylogic_epi64(x[a], _mm512_multishift_epi64_epi8(t[12 + a % 4], s), cm[u], 0x78);
        }
      }
      UN
      for (int j = 0; j < n; j++) G.c[16 * i + j] = x[j];
    }
  }
  static AI Z ga(Z x, const u64 &m) {
    Z r;
    AFFINE_BROADCAST(r, x, m);
    return r;
  }
  // r = t^e w (m c [+ m' c2]), m' the next map
  static __attribute__((noinline)) void tm(Z *r, const Z *c, const u64 *m, const Z *t, const Z *c2 = 0) {
    Z x[n], y[17];
    {
      Z a = *c, b = c[1];
      UN
      for (int o = 0; o < n; o++) x[o] = n % 2 ? ga(a, m[o]) : ga(a, m[o]) ^ ga(b, m[16 + o]);
    }
    for (int j = 2 - n % 2;;) {
      _Pragma("GCC unroll 1")
      for (; j < n; j += 2) {
        Z a = c[j], b = c[j + 1];
        const u64 *p = m + 16 * j;
        UN
        for (int o = 0; o < n; o++) x[o] = X3(x[o], ga(a, p[o]), ga(b, p[16 + o]));
      }
      if (!c2) break;
      c = c2;
      c2 = 0;
      m += 256;
      if (j = n % 2) {
        Z a = *c;
        UN
        for (int o = 0; o < n; o++) x[o] ^= ga(a, m[o]);
      }
    }
    if (n > 15) {
      y[16] = AF(x[0], t[96]) ^ AF(x[1], t[95]);
      UN
      for (int j = 2; j < 16; j += 2) y[16] = X3(y[16], AF(x[j], t[96 - j]), AF(x[j + 1], t[95 - j]));
    }
    tmv<16, min(16, n + 1), n, 0>(t, x, y);
    Z p = _mm512_set1_epi64(0x312a231c150e0700ULL), q = _mm512_set1_epi64(0x39322b241d160f08ULL),
      k = _mm512_set1_epi64(0x7f3f1f0f07030100ULL);
    UN
    for (int j = 0; j < n; j++)
      r[j] = _mm512_ternarylogic_epi64(_mm512_multishift_epi64_epi8(q, y[j]), _mm512_multishift_epi64_epi8(p, y[j + 1]),
                                       k, 0xE4);
  }
#define U5 _Pragma("GCC unroll 25")
  AI Z rot(Z x, int r) {
    r &= 63;
    return !r        ? x
           : r == 8  ? _mm512_alignr_epi64(x, x, 1)
           : r == 16 ? _mm512_alignr_epi64(x, x, 2)
           : r == 32 ? _mm512_alignr_epi64(x, x, 4)
           : r == 56 ? _mm512_alignr_epi64(x, x, 7)
                     : _mm512_permutexvar_epi8(ix[r], x);
  }
  __attribute__((noinline)) void fend(Z *a, const Z *r, const Z **Y) {
    for (int j = 0; j < n; j++, a++, r++) {
      Z b[25], s[5];
      U5
      for (int l = 0; l < 25; l++) {
        int m = PF(l), u = m % 5, y = m - u;
        Z x = X3(a[m * n], a[(y + (u + 3) % 5) * n], u & 1 ? Y[y / 5 * 3 + u / 2][j] : r[m * n]);
        b[l] = rot(u ? x : x ^ Y[y / 5 * 3 + 2][j], RO[l]);
      }
      U5
      for (int x = 0; x < 5; x++) s[x] = X3(X3(b[x], b[x + 5], b[x + 10]), b[x + 15], b[x + 20]);
      U5
      for (int x = 0; x < 5; x++) {
        Z t = rot(s[(x + 4) % 5], 1);
        U5
        for (int y = x; y < 25; y += 5) a[y * n] = X3(b[y], s[(x + 1) % 5], t);
      }
    }
  }
  template <int m, int th> __attribute__((noinline)) void bend(Z *z, const Z *r, const Z **Y, Z *k, u64 rc) {
    for (int j = 0; j < n; j++, z++, r++) {
      Z b[25], s[5], t[5], u[5];
      U5
      for (int l = 0; l < 25; l++) {
        int x = l % 5;
        const Z **y = Y + l / 5 * 3;
        b[l] = z[l * n];
        if (m == 1) b[l] = !x ? X3(b[l], r[l * n], y[1][j]) : x > 3 ? b[l] : b[l] ^ (x > 1 ? r[l * n] : y[0][j]);
        if (m == 2) b[l] = x && x < 3 ? X3(b[l], r[l * n], y[x][j]) : b[l] ^ (x ? r[l * n] : y[0][j]);
        if (!th) z[l * n] = b[l];
      }
      if (m) k[j] ^= _mm512_maskz_mov_epi8(rc, *b);
      if (!th) continue;
      U5
      for (int x = 0; x < 5; x++) t[x] = s[x] = X3(X3(b[x], b[x + 5], b[x + 10]), b[x + 15], b[x + 20]);
      U5
      for (int l = 0; l < 7; l++) {
        int e = l < 6 ? 1 << l : 128;
        U5
        for (int x = 0; x < 5; x++) u[x] = X3(t[x], t[(x + e) % 5], rot(t[(x + 5 - e % 5) % 5], e));
        U5
        for (int x = 0; x < 5; x++) t[x] = u[x];
      }
      U5
      for (int l = 0; l < 25; l++) z[PF(l) * n] = b[l] = rot(X3(b[l], s[l % 5], t[l % 5]), 64 - RO[l]);
      if (m < 2) U5
      for (int l = 5; l < 10; l++) z[(25 + PF(l) / 5) * n] = b[l] ^ b[20 + (l + 3) % 5];
    }
  }
  // both layers of chi^-1 run row by row; the result goes to octets w0.. of w.o, S octets of eight a group
  void state(int c, int i, W &w, int w0) {
    int fw = B.fw[i];
    Z *ka = w.k + n * (c == B.mm - 1), *r, *L;
    const Z *T[3], *Ys[18], **Y;
    const u64 *M[3];
    struct C {
      int d, g, e;
    } c0, c1;
    auto at = [&](int d, int o) {
      int m = min(c, B.m31), *q = &of[2 * d * (B.C + 1)],
          p = m * q[B.C] + (c - m) * q[2 * B.C + 1] + q[i + (c >= B.m31) * (B.C + 1)] + o;
      return C{d, p / s8, p % s8};
    };
    auto ln = [&](C &c, int m, int y) {
      Y = Ys + 3 * y;
      for (int u = 0; u < m; u++) {
        int h = 3 * c.d + c.g % 3;
        if (w.id[h] != c.g) grp(c.d, w.id[h] = c.g, w.g[h]);
        T[u] = w.g[h].t;
        Y[u] = w.g[h].c + (c.e < 2 ? 16 * c.e : 32 + c.e);
        M[u] = &PM[256 * (c.d * s8 + c.e)];
        if (++c.e == s8) c.e = 0, c.g++;
      }
    };
    auto t1 = [&](int o, int l, int u) { tm(r + o * n, L + l * n, M[u], T[u]); };
    auto t2 = [&](int o, int l, int u, int e) {
      if (T[u] == T[u + 1]) return tm(r + o * n, L + l * n, M[u], T[u], L + e * n);
      t1(o, l, u);
      tm(w.r + 25 * n, L + e * n, M[u + 1], T[u + 1]);
      for (int j = 0; j < n; j++) r[o * n + j] ^= w.r[25 * n + j];
    };
    for (int d = fw; d; d--) {
      c0 = at(d, 0);
      for (int j = 0; j < n; j++) ka[2 * n * d + j] ^= _mm512_maskz_mov_epi8(RC[B.cr[i] + d - 1], w.a[j]);
      for (int y = 0; y < 5; y++, w.z >>= 5) {
        L = w.a + 5 * y * n;
        r = w.r + 5 * y * n;
        ln(c0, 3, y);
        if (w.z & 31)
          t1(0, 4, 0), t2(2, 0, 0, 1), t2(4, 2, 1, 3);
        else
          memset(r, 0, 320 * n);
      }
      fend(w.a, w.r, Ys);
      w.z = -1;
    }
    if (B.bw[i]) bend<0, 1>(w.q, 0, 0, 0, 0);
    for (int d = 2 * B.bw[i], m3 = c < B.m31; d; d -= 2) {
      c0 = at(d, 15 * (d <= fw));
      c1 = at(d - 1, 15 * (d - 1 <= fw));
      for (int y = 0; y < 5; y++) {
        Z *z = L = w.q + 5 * y * n, *c = w.c;
        r = w.r + 5 * y * n;
        ln(c0, 2 - m3, 5);
        if (m3) {
          for (int u = 0; u < 5; u++) t1(u, u, 0);
          for (int j = 0; j < n; j++, z++, c++) {
            Z c0 = *z, c1 = z[n], c2 = z[2 * n], c3 = z[3 * n], c4 = z[4 * n], t = X3(c0, c2, c4) ^ Y[0][j], m0 = r[j],
              m = X3(r[3 * n + j], c0, c3), h = X3(t, c1, m0);
            *z = X3(c0, c1, c3) ^ r[4 * n + j];
            z[n] = h;
            z[2 * n] = c2 ^ m;
            z[3 * n] = X3(h, c3, r[2 * n + j]);
            *c = z[4 * n] = t;
            c[n] = c1 ^ r[n + j];
            c[2 * n] = X3(c1, c3, c4);
            c[3 * n] = m;
            c[4 * n] = m0;
            c[5 * n] = t ^ c1;
          }
          L = w.c;
          ln(c1, 3, y);
          t1(1, 0, 0);
          t2(2, 1, 0, 3);
          t2(3, 4, 1, 5);
          t1(4, 2, 0);
        } else {
          t1(0, 0, 0);
          t1(3, 3, 0);
          t2(1, 1, 0, 4);
          t1(2, 2, 1);
          t1(4, 25 - 4 * y, 1);
          for (int j = 0; j < n; j++, z++, c++) {
            Z c0 = *z, c1 = z[n], c2 = z[2 * n], c3 = z[3 * n], c4 = z[4 * n], m0 = r[j], h = X3(c1, c4, m0),
              m1 = c1 ^ r[n + j], m = X3(c0, c3, r[3 * n + j]), g = X3(c2, c4, r[2 * n + j]);
            *z = m ^ m1;
            z[n] = h ^ c2;
            z[2 * n] = X3(m, c2, r[4 * n + j]);
            z[3 * n] = X3(h, c3, Y[1][j]);
            z[4 * n] = X3(g, c0, Y[0][j]);
            *c = c2 ^ m0;
            c[n] = m1;
            c[2 * n] = m;
            c[3 * n] = g;
          }
          L = w.c;
          ln(c1, 2, y);
          t1(3, 0, 0);
          t2(2, 2, 0, 1);
          t1(0, 3, 0);
        }
      }
      (this->*(m3      ? d > 2 ? &VP::bend<2, 1> : &VP::bend<2, 0>
                    : d > 2 ? &VP::bend<1, 1>
                       : &VP::bend<1, 0>))(w.q, w.r, Ys, ka + 2 * n * (d - 2), RC[B.cb(i) - d / 2]);
    }
    if (B.ht && !i) {
      for (int u = 0; u < B.nu && c * B.nu + u < B.N; u++)
        for (int j = 0; j < n; j++)
          w.k[(20 + u) * n + j] ^= _mm512_maskz_mov_epi8(B.tgs[c * B.nu + u], w.a[20 * n + j]);
      memcpy(w.a + 20 * n, w.q, 320 * n);
      if (top(c, 0, w.q, w.t) >> 20 | top(c, 1, w.r, w.t) >> 4) exit(2);
      memcpy(w.q + 20 * n, w.r, 320 * n);
    }
    put(w, w0, w.a);
  }
  void put(W &w, int w0, const Z *a) {
    const Z *q = w.q;
    for (int g = w0 / pl, v = w0 - g * pl; q < w.q + 25 * n;) {
      u64 *o = (u64 *)(w.o + g * S) + v;
      v += 8;
      if (v <= pl || pl % 8 == 0)
        for (int j = 0; j < n; j++, o += 8 * DS) STO(o, a ? *q++ ^ *a++ : *q++);
      else
        for (int j = 0, k = 255 >> v - pl; j < n; j++, o += 8 * DS) {
          Z x = a ? *q++ ^ *a++ : *q++;
          _mm512_mask_storeu_epi64(o, k, x);
          _mm512_mask_storeu_epi64(o + 8 * S - pl, ~k, x);
        }
      if (v >= pl) v -= pl, g++;
    }
  }
  // symbol so[h] + 8 (w div pl) + e holds, at bit u pl + w mod pl, bit e of octet w (counted along c', state, lane) of
  // unit h up + u. Groups g0..g0 + ng - 1, two at a time
  void ring(int c, int g0, int ng, W &w) {
    for (int h = 0; h < 2 * nh && c * B.nu + h / 2 * B.up < B.N; h++)
      for (int g = 0; g < ng; g += 2) {
        Z a[16] = {};
        const Z *m = (Z *)&RM[(size_t)h * S * n * 64];
        for (const Z *x = w.o + g * S, *e = x + S; x < e; x++) {
          const Z *y = x;
          if (n & 1) {
            Z p = *y, q = y[S];
            UN
            for (int o = 0; o < 8; o++) {
              Z t = m[o];
              KEEP_IN_REGISTER("+v"(t));
              a[o] ^= AF(p, t);
              a[8 + o] ^= AF(q, t);
            }
            m += 8;
            y += DS;
          }
          _Pragma("GCC unroll 1")
          for (int j = 1; j < n; j += 2, m += 16, y += 2 * DS) {
            Z p = *y, q = y[S], r = y[DS], s = y[DS + S];
            UN
            for (int o = 0; o < 8; o++) {
              Z t = m[o], u = m[8 + o];
              KEEP_IN_REGISTER("+v"(t), "+v"(u));
              a[o] = X3(a[o], AF(p, t), AF(r, u));
              a[8 + o] = X3(a[8 + o], AF(q, t), AF(s, u));
            }
          }
        }
        UN
        for (int e = 0; e < 2; e++)
          if (g + e < ng) {
            Z *u = a + 8 * e, b[4];
            UN
            for (int j = 0; j < 4; j++)
              b[j] = _mm512_unpacklo_epi64(u[2 * j], u[2 * j + 1]) ^ _mm512_unpackhi_epi64(u[2 * j], u[2 * j + 1]);
            UN
            for (int j = 0; j < 3; j++) {
              Z &x = b[j % 2 * 2], &y = b[j * 2 % 3 + 1];
              x = _mm512_shuffle_i64x2(x, y, 0x88) ^ _mm512_shuffle_i64x2(x, y, 0xdd);
            }
            u64 *d = &acc[2 * B.so[h / 2] + 16 * (g0 + g + e) + h % 2 * 8];
            if (g + e && g + e < ng - 1)
              STO(d, *b);
            else
              for (int j = 0; j < 8; j++) __atomic_xor_fetch(d + j, (*b)[j], 0);
          }
      }
  }
  // the generated system on In (y = 0) or Out (1) of unit call c, from the list made by late(); returns the lanes
  // touched
  u32 top(int c, int y, Z *o, F *t) {
    u32 a = 0;
    alignas(64) F u[136];
    for (auto &x : B.op[2 * c + y])
      if (x.k < 2) {
        u32 m = (2u << (x.p + x.n - 1) / 64) - (1u << x.p / 64);
        for (u32 l = m & ~a; l; l &= l - 1) memset(t + 64 * __builtin_ctz(l), 0, 1024);
        a |= m;
        const F *s = x.k ? (F *)x.a : u;
        if (!x.k) tpow(f, x.w, u, x.n + 3 & -4);
        F *d = t + x.p;
        Z q = _mm512_broadcast_i32x4(toX(x.w));
        if (!x.k || x.w == 1)
          for (int e = x.n; e > 0; e -= 4, s += 4, d += 4)
            STO(d, LD(d) ^ _mm512_maskz_loadu_epi64(e > 3 ? 255 : (1 << 2 * e) - 1, s));
        else
          for (int e = x.n; e > 0; e -= 4, s += 4, d += 4)
            STO(d, LD(d) ^ f.mulX(q, _mm512_maskz_loadu_epi64(e > 3 ? 255 : (1 << 2 * e) - 1, s)));
      }
    for (int l = 0; l < 25; l++)
      if (a >> l & 1)
        cv(t + 64 * l, o + l * n, 1);
      else
        UN
    for (int j = 0; j < n; j++) o[l * n + j] = _mm512_setzero_si512();
    for (auto &x : B.op[2 * c + y])
      if (x.k > 1) {
        Z M[12];
        tpow(f, x.w, u, 24);
        tpow(f, x.v, u + 24, 24);
        for (int i = 0; i < 48; i += 4)
          STO(u + i, LD(u + i) ^ _mm512_bsrli_epi128(CZ(LD(u + i), _mm512_broadcast_i32x4(f.LX), 1), 8));
        gmat(u, 6, M);
        const u64 *s = (u64 *)x.a;
        Z *d = o + x.p * n;
        a |= (1u << x.p + (x.n + 7) / 8) -
             (1u << x.p); // x.n octets from lane x.p on: six planes (stride x.k) of the two rows' factors
        for (int e = x.n; e > 0; e -= 24, s += 24, d += 3 * n) {
          Z z[18];
          UN
          for (int i = 0; i < 3; i++) UN
          for (int j = 0; j < 6; j++)
            z[6 * i + j] = _mm512_maskz_loadu_epi64(255 >> min(8, max(0, 8 * i + 8 - e)), s + j * x.k + 8 * i);
          for (int j = 0; j < n; j++) {
            const u64 *m = (u64 *)M + 16 - n + j;
            Z r[3] = {d[j], d[n + j], d[2 * n + j]};
            UN
            for (int h = 0; h < 6; h += 2) {
              Z p = _mm512_set1_epi64(m[16 * h]), q = _mm512_set1_epi64(m[16 * h + 16]);
              UN
              for (int i = 0; i < 3; i++) r[i] = X3(r[i], AF(z[6 * i + h], p), AF(z[6 * i + h + 1], q));
            }
            UN
            for (int i = 0; i < 3; i++) d[i * n + j] = r[i];
          }
        }
      }
    return a;
  }
  // junction weights: place 80 u + i weighs coin_u t^i
  void junc(int k, Z *o, Z *o2) {
    alignas(64) F t[64];
    alignas(64) u64 s[24 * 40 + 16];
    B.xf.group(B.g0 + 4 * k, t, 1);
    Z v[10], js = _mm512_broadcast_i32x4(toX(B.js)), m = _mm512_broadcast_i32x4(toX(f.hiM));
    for (int u = 0; u < 24; u += 8) {
      seq(f.mulX(js, LD(t + u) & m), f.mulX(js, LD(t + u + 4) & m), v);
      UN
      for (int b = 0; b < 32; b += 8)
        if (b < n + 9) {
          Z y[8];
          UN
          for (int i = 0; i < 8; i++) y[i] = win(v, 0x0001020304050607ULL, 305 - 8 * (b + i));
          tr8(y);
          UN
          for (int i = 0; i < 8; i++) STO(s + 16 + 40 * (u + i) + b, y[i]);
        }
    }
    for (int l = 0; l < 200; l += 8) {
      const u64 *p = s + 15 + l / 10 * 40 + l % 10 + n;
      __mmask8 k = 255 << 10 - l % 10;
      UN
      for (int j = 0; j < n; j++) *o2++ = *o++ = _mm512_mask_loadu_epi64(LD(p - j), k, p - j + 30);
    }
  }
  // g = final weights (P) or 0 (V pulls all layers); k[2d + last] receives the weights of the round constants
  void run(const F *g, vector<F> &Us, vector<F> &k) {
    int C = B.C, K = B.mm * C, K1 = K - C * (nh > 1), n1 = (K1 + CH - 1) / CH;
    _Pragma("omp parallel")
    {
      W &w = *amalloc<W>(1);
      memset(w.k, 0, 64 * n * k.size());
      alignas(64) F t[ST];
      memset(w.id, -1, sizeof w.id);
      w.q = w.b;
      w.j = w.b + 30 * n;
      _Pragma("omp for schedule(dynamic)")
      for (int b = 0; b < n1 + (K - K1 + CH - 1) / CH; b++) {
        int k0 = b < n1 ? b * CH : K1 + (b - n1) * CH, k1 = min(b < n1 ? K1 : K, k0 + CH), g0 = 200 * k0 / pl,
            ng = (200 * k1 + pl - 1) / pl - g0;
        for (int j = 0; j < n; j++) memset(w.o + j * DS, 0, 64 * S), memset(w.o + j * DS + (ng - 1) * S, 0, 64 * S);
        for (int k = k0; k < k1; k++) {
          int c = k / C, i = k % C;
          if (g) {
            cv(g + (size_t)k * ST, w.q, 25);
            put(w, 200 * k - g0 * pl, 0);
            continue;
          }
          if (B.ht && !i)
            B.jn0(c, t), cv(t, w.q, 25);
          else if (!i)
            top(c, 0, w.q, w.t);
          else if (k > k0)
            swap(w.q, w.j);
          else
            junc(k, w.q, w.q);
          if (i < C - 1)
            junc(k + 1, w.j, w.a), w.z = -1;
          else if (B.ht)
            B.jn0(c, t), cv(t, w.a, 25), w.z = -1;
          else
            w.z = top(c, 1, w.a, w.t);
          state(c, i, w, 200 * k - g0 * pl);
        }
        ring(k0 / C, g0, ng, w);
      }
      _Pragma("omp critical")
      for (int i = 0; i < n * k.size(); i++) {
        X t = hx(w.k[i]);
        u64 y = t[0] ^ t[1];
        y ^= y >> 32;
        y ^= y >> 16;
        ((u8 *)&k[i / n])[16 - n + i % n] ^= y ^ y >> 8;
      }
      free(&w);
    }
    for (F &x : k) x = rinv(x) >> f.SH;
    gun(&acc[0], Us.size());
    memcpy(&Us[0], &acc[0], 16 * Us.size());
  }
};
