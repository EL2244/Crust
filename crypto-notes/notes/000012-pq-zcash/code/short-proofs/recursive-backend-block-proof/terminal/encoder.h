// streaming Reed-Solomon encoder (additive FFT) and the two trees
#pragma once
#include "field.h"
// terminal leaf = ceil(L/8) byte planes, by groups of 64 rows; x is the index in the tag
static inline int leafLen(int L, int r) { return (L + 7) / 8 * r; }
static void leafHash(const u32 *key, int L, int r, u64 x, const u8 *col, void *out) {
  u8 o[1200] = {};
  int np = (L + 7) / 8, g = r / 64 * 64;
  for (int i = 0; i < r; i++) {
    size_t p = (size_t)i * L;
    u64 v = 0;
    memcpy(&v, col + p / 8, (p % 8 + L + 7) / 8);
    v = v >> p % 8 & ((1ULL << L) - 1);
    for (int b = 0; b < np; b++)
      o[i < g ? i / 64 * 64 * np + 64 * b + i % 64 : g * np + b * (r - g) + i - g] = v >> (8 * b);
  }
  hleaf(key, o, leafLen(L, r), x, (u32 *)out);
}
struct FEnc;
struct Enc {
  FEnc *fe = 0;
  u64 wsz;
  int r, ns, Mx;
  void init(int L, int r_, u64 n, int Mx_, FEnc *g, u64 gw) {
    r = r_;
    ns = lblk(leafLen(L, r));
    Mx = min(64 - __builtin_clzll(n - 1), Mx_);
    fe = g;
    wsz = gw;
  }
}; // last layer: blocks of 2^Mx points
// additive FFT sliced over the rows. Column format of hidden layers: bit b of row i, placed by cof, is Tr(v_i alpha^b)
// (dual-basis coordinates, so a product is a Toeplitz map)
static u64 todual(const GF &f, u64 v) {
  u64 tm = 0, o = 0;
  for (int i = 0; i < f.s; i++) {
    F t = 0;
    for (int j = 0; j < f.s; j++) t ^= f.FB[j * f.s + i];
    tm |= (u64)t << i;
  }
  for (int b = 0; b < f.s; b++) {
    o |= (u64)__builtin_parityll(v & tm) << b;
    v <<= 1;
    if (v >> f.s) v ^= f.low | 1ULL << f.s;
  }
  return o;
}
// byte-sliced butterflies: a point is G groups x NP planes of 64 bytes; M = NP x NP bit matrices of the twiddle
template <int NP> static inline void gfly(Z *p, int h, int cnt, int G, const u64 *M, ptrdiff_t so = 0) {
  Z m[NP * NP];
  for (int i = 0; i < NP; i++)
    for (int j = 0; j < NP; j++) m[i * NP + j] = _mm512_set1_epi64(M[4 * i + j]);
  Z *a = p, *b = p + h * G * NP;
  for (int c = 0; c < cnt * G; c++, a += NP, b += NP) {
    Z x[NP];
    for (int j = 0; j < NP; j++) x[j] = b[j + so];
    for (int i = 0; i < NP; i++) {
      Z t = a[i + so];
      int j = 0;
      for (; j + 1 < NP; j += 2)
        t = X3(t, _mm512_gf2p8affine_epi64_epi8(x[j], m[i * NP + j], 0),
               _mm512_gf2p8affine_epi64_epi8(x[j + 1], m[i * NP + j + 1], 0));
      if (j < NP) t ^= _mm512_gf2p8affine_epi64_epi8(x[j], m[i * NP + j], 0);
      a[i] = t;
      b[i] = t ^ x[i];
    }
  }
  for (int i = 0; i < (h - cnt) * G * NP; i++) a[i] = b[i] = a[i + so];
}
template <int NP> static inline __attribute__((always_inline)) void bf1(Z *a, Z *b, const u64 *M) {
  _Pragma("GCC unroll 4")
  for (int i = 0; i < NP; i++) {
    Z t = a[i];
    int j = 0;
    _Pragma("GCC unroll 2")
    for (; j + 1 < NP; j += 2)
      t = X3(t, _mm512_gf2p8affine_epi64_epi8(b[j], _mm512_set1_epi64(M[4 * i + j]), 0),
             _mm512_gf2p8affine_epi64_epi8(b[j + 1], _mm512_set1_epi64(M[4 * i + j + 1]), 0));
    if (j < NP) t ^= _mm512_gf2p8affine_epi64_epi8(b[j], _mm512_set1_epi64(M[4 * i + j]), 0);
    a[i] = t;
  }
  _Pragma("GCC unroll 4")
  for (int i = 0; i < NP; i++) b[i] ^= a[i];
}
template <int NP, int R> static void rdx(Z *p, int n, const u64 (*M)[16]) {
  for (Z *e = p + n; p < e; p += NP) {
    Z x[1 << R][NP];
    asm volatile("" ::"r"(M) : "memory");
    _Pragma("GCC unroll 8")
    for (int i = 0; i < 1 << R; i++) {
      _Pragma("GCC unroll 4")
      for (int j = 0; j < NP; j++) x[i][j] = p[i * n + j];
    }
    _Pragma("GCC unroll 3")
    for (int l = R - 1; l >= 0; l--) {
      _Pragma("GCC unroll 8")
      for (int i = 0; i < 1 << R; i++)
        if (!(i >> l & 1)) bf1<NP>(x[i], x[i + (1 << l)], M[(1 << (R - 1 - l)) + (i >> (l + 1))]);
    }
    _Pragma("GCC unroll 8")
    for (int i = 0; i < 1 << R; i++) {
      _Pragma("GCC unroll 4")
      for (int j = 0; j < NP; j++) p[i * n + j] = x[i][j];
    }
  }
}
static inline int cof(int L, int r, int b, int o, int h = 32) {
  int p = o / 8 * 8 * L + b * min(8, r / 8 - o / 8 * 8) + o % 8 + h, n = r / 8 * L + h;
  return (!SP_ ? p : p % 168 < 167 ? p - p / 168 : n - n / 168 + p / 168) - h;
} // hidden column: byte of bit b of rows 8o..8o+7
struct FEnc {
  int sid = 32;
  bool dual = 1;
  int NP, ES;
  vector<array<u64, 16>> MT, LT, MU;
  int L, r, k, Kb, G;
  Z *co = 0;
  u32 sh[16][32];
  Map du;
  ~FEnc() { free(co); }
  void init0(int L_) {
    L = L_;
    auto &f = field(L);
    F im[32];
    for (int b = 0; b < L; b++) im[b] = todual(f, 1ULL << b);
    du.build(im, L, 0);
  }
  void init(int r_, int k_, const u64 *rows) {
    r = r_;
    k = k_;
    auto &f = field(L);
    Kb = 4;
    while (1 << Kb < k) Kb++;
    NP = (L + 7) / 8;
    G = (r + 63) / 64;
    ES = G * NP;
    if (Kb > L) {
      puts("fenc");
      exit(2);
    }
    vector<Poly> sc(Kb + 1);
    Poly sb(L), nr(Kb);
    sc[0] = {1};
    for (int b = 0; b < L; b++) sb[b] = 1ULL << b;
    for (int i = 0; i < Kb; i++) {
      u64 c = nr[i] = sb[i], ic = f.inv(c);
      for (int b = 0; b < L; b++) sh[i][b] = f.msm(sb[b], ic), sb[b] = f.msm(sb[b], sb[b] ^ c);
      sc[i + 1].assign(i + 2, 0);
      for (int t = 0; t <= i; t++) sc[i + 1][t + 1] ^= f.msm(sc[i][t], sc[i][t]), sc[i + 1][t] ^= f.msm(c, sc[i][t]);
    }
    {
      MU.assign(L, {});
      for (int b = 0; b < L; b++)
        for (int j = 0; j < L; j++) {
          u32 v = dual ? du(f.msm(1ULL << b, f.bs[j])) : f.msm(1ULL << b, 1ULL << j);
          for (; v; v &= v - 1) {
            int o = __builtin_ctz(v);
            MU[b][o / 8 * 4 + j / 8] |= 1ULL << (8 * (7 - o % 8) + j % 8);
          }
        }
      MT.resize(Kb * 32);
      LT.resize(2 << Kb);
      _Pragma("omp parallel for")
      for (int i = 0; i < Kb; i++) {
        for (int b = 0; b < L; b++) {
          auto &M = MT[i * 32 + b];
          M = {};
          for (int j = 0; j < L; j++) {
            u32 v = dual ? du(f.msm(sh[i][b], f.bs[j])) : f.msm(sh[i][b], 1ULL << j);
            for (int o = 0; o < L; o++)
              if (v >> o & 1) M[o / 8 * 4 + j / 8] |= 1ULL << (8 * (7 - o % 8) + j % 8);
          }
        }
        for (int c = 0; c < 1 << Kb; c += 2 << i) {
          auto &M = LT[c + (1 << i)];
          M = {};
          for (int b = i + 1; b < Kb; b++)
            if (c >> b & 1)
              for (int j = 0; j < 16; j++) M[j] ^= MT[i * 32 + b][j];
        }
      }
    }
    co = amalloc<Z>((size_t)ES << Kb);
    vector<array<u64, 16>> SC(Kb * Kb + Kb + 1);
    auto mat = [&](auto fn, array<u64, 16> &M) {
      M = {};
      for (int j = 0; j < L; j++) {
        u32 v = fn(1ULL << j);
        for (int o = 0; o < L; o++)
          if (v >> o & 1) M[o / 8 * 4 + j / 8] |= 1ULL << (8 * (7 - o % 8) + j % 8);
      }
    };
    _Pragma("omp parallel for")
    for (int l = 0; l < Kb; l++) {
      for (int u = 0; u < l; u++) mat([&](u64 x) { return f.msm(x, sc[l][u]); }, SC[l * Kb + u]);
      mat([&](u64 x) { return f.msm(x, nr[l]); }, SC[Kb * Kb + l]);
    }
    mat([&](u64 x) { return dual ? (u64)du(x) : x; }, SC[Kb * Kb + Kb]);
    auto go = [&](auto np_) {
      constexpr int N = np_;
      auto mul = [&](const Z *x, const u64 *M, Z *o, bool acc) __attribute__((always_inline)) {
        Z t[N];
        for (int i = 0; i < N; i++) {
          t[i] = acc ? o[i] : _mm512_setzero_si512();
          for (int j = 0; j < N; j++) t[i] ^= _mm512_gf2p8affine_epi64_epi8(x[j], _mm512_set1_epi64(M[4 * i + j]), 0);
        }
        for (int i = 0; i < N; i++) o[i] = t[i];
      };
      _Pragma("omp parallel")
      {
        Z *a = amalloc<Z>((size_t)N << Kb);
        _Pragma("omp for schedule(dynamic)")
        for (int g = 0; g < G; g++) {
          memset(a, 0, 64 * N << Kb);
          for (int t0 = 0; t0 < k; t0 += 8)
            for (int i = 64 * g; i < min(r, 64 * g + 64); i++)
              for (int t = t0; t < min(k, t0 + 8); t++) {
                u64 v = rows[(size_t)i * k + t];
                for (int b = 0; b < N; b++) ((u8 *)(a + t * N + b))[i % 64] = v >> 8 * b;
              }
          for (int l = Kb - 1; l >= 0; l--)
            for (int o = 0; o < k; o += 2 << l)
              for (int t = min(k - o, 2 << l) - 1; t >= 1 << l; t--) {
                Z x[N];
                for (int b = 0; b < N; b++) x[b] = a[(o + t) * N + b];
                for (int u = 0; u < l; u++) mul(x, &SC[l * Kb + u][0], a + (o + t - (1 << l) + (1 << u)) * N, 1);
                mul(x, &SC[Kb * Kb + l][0], a + (o + t) * N, 0);
              }
          for (int t = 0; t < 1 << Kb; t++) mul(a + t * N, &SC[Kb * Kb + Kb][0], co + (size_t)t * ES + g * N, 0);
        }
        free(a);
      }
    };
    if (NP == 1)
      go(integral_constant<int, 1>());
    else if (NP == 2)
      go(integral_constant<int, 2>());
    else if (NP == 3)
      go(integral_constant<int, 3>());
    else
      go(integral_constant<int, 4>());
  }
  template <int NP_, class Fn> void gft(Z *p, int i, int c, int len, const Z *cb, Fn &fn) {
    const int RX = NP_ > 3 ? 2 : 3;
    int R = i == Kb - 1 ? 1 : i % RX + 1, h = 2 << i >> R;
    alignas(64) u64 M[8][16];
    for (int t = 0; t < R; t++)
      for (int u = 0; u < 1 << t; u++) {
        auto &T = LT[c + ((2 * u + 1) << (i - t))];
        STO(M[(1 << t) + u], cb[2 * (i - t)] ^ LD(&T[0]));
        STO(M[(1 << t) + u] + 8, cb[2 * (i - t) + 1] ^ LD(&T[8]));
      }
    if (R == 1)
      gfly<NP_>(p, h, len - h, G, M[1], i == Kb - 1 ? co - p : 0);
    else if (R == 2)
      rdx<NP_, 2>(p, h * ES, M);
    else
      rdx<NP_, RX>(p, h * ES, M);
    for (int u = 0; u < 1 << R && h > 1; u++) {
      gft<NP_>(p + u * h * ES, i - R, c + u * h, h, cb, fn);
      if (h < 16 && i > 2 && (u + 1) * h % 16 == 0) fn(p + ((u + 1) * h - 16) * ES, c + (u + 1) * h - 16);
    }
  }
  template <class Fn> void gblock(u64 base, Z *w, Fn fn) {
    Z cb[32];
    for (int i = 0; i < Kb; i++) {
      cb[2 * i] = cb[2 * i + 1] = _mm512_setzero_si512();
      for (u64 t = base; t; t &= t - 1) {
        auto &M = MT[i * 32 + __builtin_ctzll(t)];
        cb[2 * i] ^= LD(&M[0]);
        cb[2 * i + 1] ^= LD(&M[8]);
      }
    }
    int len = max(k, 1 << (Kb - 1));
    if (NP < 3) exit(2);
    if (NP == 3)
      gft<3>(w, Kb - 1, 0, len, cb, fn);
    else
      gft<4>(w, Kb - 1, 0, len, cb, fn);
  }
  void column(const u64 *rows, int r, int k, u64 x, u8 *o) {
    auto &f = field(L);
    Poly pw(k, 1);
    for (int t = 1; t < k; t++) pw[t] = f.msm(pw[t - 1], x);
    memset(o, 0, r / 8 * L);
    for (int i = 0; i < r; i++) {
      u32 v = du(f.rsm(dot64(rows + (size_t)i * k, pw.data(), k)));
      for (int b = 0; b < L; b++) o[cof(L, r, b, i / 8, sid)] |= (v >> b & 1) << (i % 8);
    }
  }
};
// direct evaluation of one column
static void column(const GF &f, const u64 *rows, int r, int k, u64 x, u8 *out) {
  Poly pw(k);
  pw[0] = 1;
  for (int t = 1; t < k; t++) pw[t] = f.msm(pw[t - 1], x);
  Bits b;
  for (int i = 0; i < r; i++) b.put(f.rsm(dot64(rows + (size_t)i * k, pw.data(), k)), f.s);
  memcpy(out, b.b.data(), b.b.size());
}
struct Forest {
  int ar;
  vector<int> dep;
  vector<u64> st, sz;
  u64 n = 0;
  void init(int a, vector<int> d) {
    ar = a;
    dep = d;
    for (int h : d) {
      u64 s = 1;
      while (h--) s *= a;
      st.push_back(n);
      sz.push_back(s);
      n += s;
    }
  }
}; // depths descending
// ---- binary forest under G (last layer). Leaves chain from key[0]; key[h] gives the height tag of nodes
static inline void dg8(const Z *a, void *o) {
  Z p = _mm512_unpacklo_epi64(a[0], a[1]), q = _mm512_unpackhi_epi64(a[0], a[1]), s = _mm512_unpacklo_epi64(a[2], a[3]),
    t = _mm512_unpackhi_epi64(a[2], a[3]), i = _mm512_setr_epi64(0, 1, 8, 9, 2, 3, 10, 11),
    j = i + _mm512_set1_epi64(4), x = _mm512_permutex2var_epi64(p, i, s), y = _mm512_permutex2var_epi64(q, i, t),
    z = _mm512_permutex2var_epi64(p, j, s), w = _mm512_permutex2var_epi64(q, j, t);
  Z *d = (Z *)o;
  STO(d, _mm512_shuffle_i64x2(x, y, 0x44));
  STO(d + 1, _mm512_shuffle_i64x2(x, y, 0xee));
  STO(d + 2, _mm512_shuffle_i64x2(z, w, 0x44));
  STO(d + 3, _mm512_shuffle_i64x2(z, w, 0xee));
}
struct BTree {
  Forest F_;
  vector<array<u32, 16>> key;
  int colB, hS;
  vector<vector<Dig>> up;
  map<u64, vector<vector<Dig>>> sub;
  int L, r;
  void init(const Forest &f, int L_, int r_, const u32 *pk) {
    F_ = f;
    L = L_;
    r = r_;
    colB = (r * L + 7) / 8;
    key.resize(f.dep[0] + 1);
    for (u32 h = 0; h < key.size(); h++) mkkey(pk, h, key[h].data());
  }
  Dig leaf(u64 x, const u8 *c) {
    Dig d;
    leafHash(key[0].data(), L, r, x, c, &d);
    return d;
  }
  Dig node(int h, const Dig &a, const Dig &b, u64 ix) {
    Dig m[2] = {a, b}, d;
    node1(key[h].data(), m, ix, &d);
    return d;
  }
  // cv: four registers a group of eight digests
  static void leaves(Enc &E, u64 base, Z *w, Z *cv, const u32 *key, int M) {
    FEnc *f = E.fe;
    int r = E.r, np = f->NP, nf = r / 64 * np, rm = r % 64, nt = nf + (np * rm + 63) / 64, ES = f->ES, n = E.ns;
    Z m[2][176], ix[4][4];
    __mmask64 mk[4][4] = {};
    memset(m, 0, sizeof m);
    for (int i = 0; i < np * rm; i++)
      ((u8 *)&ix[i / 64][i / rm])[i % 64] = i % rm, mk[i / 64][i / rm] |= 1ULL << i % 64;
    for (int i = 0; i < 8; i++) m[i / 4][1 + i % 4] = _mm512_set1_epi64(((u64 *)key)[i % 4]);
    for (u64 b = base; b < base + (1ULL << M); b += 1 << f->Kb)
      f->gblock(b, w, [&](Z *p, int c) {
        for (int h = 0; h < 2; h++, p += 8 * ES) {
          Z *o = m[h] + 5, t[8];
          auto tr = [&](const Z *q, int e) __attribute__((always_inline)) {
            _Pragma("GCC unroll 8")
            for (int i = 0; i < 8; i++) t[i] = q[i * ES];
            tr8(t);
            _Pragma("GCC unroll 8")
            for (int i = 0; i < 8; i++) o[i] = t[i];
            o += e;
          };
          for (int s = 0; s < nf; s++) tr(p + s, 8);
          if (rm % 8 == 0)
            for (int s = 0; s < np * !!rm; s++) tr(p + nf + s, rm / 8);
          else
            for (int s = nf; s < nt; s++, o += 8) {
              for (int i = 0; i < 8; i++) t[i] = _mm512_setzero_si512();
              for (int B = 0; B < np; B++)
                if (auto k = mk[s - nf][B]) {
                  _Pragma("GCC unroll 8")
                  for (int i = 0; i < 8; i++)
                    t[i] = _mm512_mask_permutexvar_epi8(t[i], k, ix[s - nf][B], p[i * ES + nf + B]);
                }
              tr8(t);
              _Pragma("GCC unroll 8")
              for (int i = 0; i < 8; i++) o[i] = t[i];
            }
        }
        Z *o = cv + (b - base + c) / 2;
        for (int s = 0; s < n; s++) {
          Z *x = m[0] + 11 * s, *y = m[1] + 11 * s;
          *x = (Z)((I8 << 32) + TG2(4, n - 1 - s, !s, 0, b + c));
          *y = *x + _mm512_set1_epi64(8ULL << 32);
          gx_l(x, y, &gxl_, s < n - 1 ? x + 12 : o, s < n - 1 ? y + 12 : o + 4);
        }
      });
  }
  static void untr(const Z *cv, u64 cnt, Dig *o) {
    for (u64 i = 0; i < cnt; i += 8) dg8(cv + i / 2, o + i);
  }
  static void rise(const vector<array<u32, 16>> &key, Z *cv, u64 base, int M, int k, vector<vector<Dig>> *keep) {
    Z ie = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), io = ie + _mm512_set1_epi64(1);
    for (int h = 1; h <= k; h++) {
      if (keep) keep->emplace_back(2 << (M - h)), untr(cv, 2 << (M - h), &keep->back()[0]);
      for (u64 g = 0; g < 1ULL << (M - h - 4); g++) {
        Z m[26];
        for (int i = 0; i < 8; i++) {
          Z a = cv[16 * g + i + i / 4 * 4], b = cv[16 * g + 4 + i + i / 4 * 4], *z = m + 5 + i + i / 4 * 9;
          *z = _mm512_permutex2var_epi64(a, ie, b);
          z[4] = _mm512_permutex2var_epi64(a, io, b);
        }
        *m = (Z)((I8 << 32) + TG2(5, key[h][8], 0, 0, (base >> h) + 16 * g));
        m[13] = *m + _mm512_set1_epi64(8ULL << 32);
        gx_n(m, m + 13, &gxn_, cv + 8 * g, cv + 8 * g + 4);
      }
    }
  }
  static void low(Enc &E, const vector<array<u32, 16>> &key, u64 n, int k, Dig *o) {
    int M = E.Mx;
    _Pragma("omp parallel")
    {
      Z *w = amalloc<Z>(E.wsz), *cv = amalloc<Z>(1ULL << (M - 1));
      _Pragma("omp for schedule(dynamic)")
      for (u64 t = 0; t < n >> M; t++) {
        leaves(E, t << M, w, cv, key[0].data(), M);
        rise(key, cv, t << M, M, k, 0);
        untr(cv, 1ULL << (M - k), o + (t << (M - k)));
      }
      free(w);
      free(cv);
    }
  }
  static void redo(Enc &E, const vector<array<u32, 16>> &key, int k, const vector<u64> &pos,
                   map<u64, vector<vector<Dig>>> &sub) {
    int M = E.fe->Kb;
    sub.clear();
    vector<u64> t;
    for (u64 x : pos)
      if (!sub.count(x >> M)) sub[x >> M], t.push_back(x >> M);
    _Pragma("omp parallel for")
    for (size_t i = 0; i < t.size(); i++) {
      Z *w = amalloc<Z>(E.wsz), *cv = amalloc<Z>(1ULL << (M - 1));
      leaves(E, t[i] << M, w, cv, key[0].data(), M);
      rise(key, cv, t[i] << M, M, k, &sub[t[i]]);
      free(w);
      free(cv);
    }
  }
  void upper() {
    for (int h = hS + 1; h <= F_.dep[0]; h++) {
      auto &c = up[h - 1];
      u64 m = F_.n >> h;
      up[h].resize(m);
      _Pragma("omp parallel for if(m>999)")
      for (u64 i = 0; i < m; i += 16) {
        if (i + 16 > m) {
          for (u64 j = i; j < m; j++) up[h][j] = node(h, c[2 * j], c[2 * j + 1], j);
          continue;
        }
        Z p[26];
        for (int j = 0; j < 16; j++) p[5 + j + j / 8 * 5] = LD(&c[2 * i + 2 * j]);
        tr8(p + 5);
        tr8(p + 18);
        *p = (Z)((I8 << 32) + TG2(5, key[h][8], 0, 0, i));
        p[13] = *p + _mm512_set1_epi64(8ULL << 32);
        Z x[8];
        gx_n(p, p + 13, &gxn_, x, x + 4);
        untr(x, 16, &up[h][i]);
      }
    }
  }
  int Kb;
  void build(Enc &E) {
    Kb = E.fe->Kb;
    hS = Kb - 4;
    up.assign(F_.dep[0] + 1, {});
    up[hS].resize(F_.n >> hS);
    low(E, key, F_.n, hS, &up[hS][0]);
    upper();
    cntG += F_.n * (E.ns + 1);
  }
  Dig get(int h, u64 i) {
    if (h >= hS) return up[h][i];
    u64 b = i >> (Kb - h);
    return sub[b][h][i - (b << (Kb - h))];
  }
  int sibs(vector<u64> c) {
    int n = 0;
    for (int h = 0; h < F_.dep[0]; h++) {
      n -= c.size();
      for (auto &x : c) x /= 2;
      c.erase(unique(c.begin(), c.end()), c.end());
      n += 2 * c.size();
    }
    return n + F_.dep.size() - c.size();
  }
  vector<Dig> roots() {
    vector<Dig> r;
    for (size_t i = 0; i < F_.dep.size(); i++) r.push_back(up[F_.dep[i]][F_.st[i] >> F_.dep[i]]);
    return r;
  }
  // pruned multi-opening; pos sorted, distinct; sib(h,i) supplies a missing node
  vector<Dig> open(const vector<u64> &pos, const vector<Dig> &lf, function<Dig(int, u64)> sib) {
    vector<Dig> r;
    size_t p = 0;
    for (size_t i = 0; i < F_.dep.size(); i++) {
      vector<pair<u64, Dig>> c;
      while (p < pos.size() && pos[p] < F_.st[i] + F_.sz[i]) c.push_back({pos[p], lf[p]}), p++;
      if (c.empty()) {
        r.push_back(sib(F_.dep[i], F_.st[i] >> F_.dep[i]));
        continue;
      }
      for (int h = 0; h < F_.dep[i]; h++) {
        vector<pair<u64, Dig>> e;
        for (size_t j = 0; j < c.size(); j++) {
          u64 x = c[j].first;
          if (j + 1 < c.size() && c[j + 1].first == (x ^ 1)) {
            e.push_back({x / 2, node(h + 1, c[j].second, c[j + 1].second, x / 2)});
            j++;
          } else {
            Dig s = sib(h, x ^ 1);
            e.push_back({x / 2, x & 1 ? node(h + 1, s, c[j].second, x / 2) : node(h + 1, c[j].second, s, x / 2)});
          }
        }
        c = e;
      }
      r.push_back(c[0].second);
    }
    return r;
  }
};
// ---- 5-ary SHAKE128 / TurboSHAKE128 forest (hidden layers). The tag is lane TL (ktag); its top byte is the padding
#ifndef TMX
#define TMX (E.Kb > 12 ? 12 : E.Kb > 11 ? 11 : 9)
#endif
struct KTree {
  Forest F_;
  const u64 *iv;
  int R, ly, colB, jo = 0;
  struct Ar {
    Dig *p = 0;
    ~Ar() { free(p); }
    void resize(u64 n) {
      p = amalloc<Dig>(n);
      memset(p + n - 48, 0, 48 * 32);
    }
    Dig &operator[](u64 i) { return p[i]; }
  };
  vector<Ar> lv;
  vector<u8> cap;
  Dig root{};
  u64 cn = 0;
  void upper() {
    u64 c = F_.n;
    for (int h = 1; h <= F_.dep[0]; h++) {
      c /= AR;
      lv[h].resize(c + 56);
      cntKec += c;
      _Pragma("omp parallel for if(c>999)")
      for (u64 i = 0; i < c; i += 8) {
        Z a[25];
        for (auto &x : a) x = _mm512_setzero_si512();
        kabs(a, (u8 *)&lv[h - 1][AR * i], 32 * AR, TL);
        a[TL] = _mm512_add_epi64(_mm512_set1_epi64(ktag(ly, 3, jo + h, i)), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7));
        kx_b(a + 4, a, RC + 24 - R, a + TL);
        dg8(a, &lv[h][i]);
      }
    }
    cap.clear();
    for (size_t i = 0; i < F_.dep.size(); i++) {
      auto &d = lv[F_.dep[i]][F_.st[i] / F_.sz[i]];
      cap.insert(cap.end(), d.begin(), d.end());
    }
    root = khash(&cap[0], cap.size(), R, ktag(ly, 5, jo, 0));
  }
  // blocks of 2^M points, one group of 64 rows at a time; eight points share a state
  template <int N, class T> static void sub(Z *p, int i, int c, const u64 *W, T &fn) {
    if (i == 2) return fn(p, c);
    const int RX = N > 3 ? 2 : 3;
    int R = min(i - 2, (i - 3) % RX + 1), h = 2 << i >> R;
    alignas(64) u64 M[8][16];
    for (int t = 0; t < R; t++)
      for (int u = 0; u < 1 << t; u++) memcpy(M[(1 << t) + u], W + 16 * (c + ((2 * u + 1) << (i - t))), 128);
    if (R == 1)
      rdx<N, 1>(p, h * N, M);
    else if (R == 2)
      rdx<N, 2>(p, h * N, M);
    else
      rdx<N, RX>(p, h * N, M);
    for (int u = 0; u < 1 << R; u++) sub<N>(p + u * h * N, i - R, c + u * h, W, fn);
  }
  template <int N> void bld(FEnc &E) {
    int M = min(E.Kb, TMX), B = 1 << M, nb = nblk(colB, iv), L = E.L, r = E.r, k = E.k, G = E.G, nl = colB + E.sid,
        nd = SP_ * nl / 168, q0 = nl / 8, SS = SP_ ? 28 + nd / 8 : 20, en = TL + SP_, nq = (k + B - 1) / B;
    auto &f = field(L);
    Z *co = amalloc<Z>((size_t)G * k * N);
    alignas(64) u8 ix[3][64];
    for (int i = 0; i < 64; i++) {
      int m = (r / 8 - 1) % 8 + 1;
      ix[0][i] = i ^ 7;
      ix[1][i] = i % 8 * 8 + i / 8;
      ix[2][i] = i % m * 8 + i / m;
    }
    const u64 *rc = RC + 24 - R;
    if (SP_ && !iv != !E.sid || nd > 160) exit(2);
    _Pragma("omp parallel")
    {
      _Pragma("omp for")
      for (int t = 0; t < k; t++)
        for (int j = 0; j < G * N; j++)
          co[((size_t)(j / N) * k + t) * N + j % N] = _mm512_shuffle_epi8(E.co[(size_t)t * E.ES + j], LD(ix[0]));
      Z *w = amalloc<Z>((N + 2) * B + SS * B / 8 + 2 * nq), *st = w + (N + 2) * B;
      u64 *W = (u64 *)(w + N * B), *Q = (u64 *)(st + SS * B / 8);
      _Pragma("omp for schedule(dynamic)")
      for (u64 t = 0; t <= (F_.n - 1) >> M; t++) {
        u64 base = t << M;
        for (int i = 0; i < M; i++) {
          Z a = _mm512_setzero_si512(), b = a;
          for (u64 y = base; y; y &= y - 1) {
            auto &m = E.MT[i * 32 + __builtin_ctzll(y)];
            a ^= LD(&m[0]);
            b ^= LD(&m[8]);
          }
          for (int c = 1 << i; c < B; c += 2 << i)
            STO(W + 16 * c, a ^ LD(&E.LT[c][0])), STO(W + 16 * c + 8, b ^ LD(&E.LT[c][8]));
        }
        for (int j = 1; j < nq; j++) {
          u64 y = 1;
          for (int i = M; i < E.Kb; i++)
            if (j >> i - M & 1) {
              u64 s = 0;
              for (u64 x = base; x; x &= x - 1) s ^= E.sh[i][__builtin_ctzll(x)];
              y = f.msm(y, s);
            }
          Z a = _mm512_setzero_si512(), b = a;
          for (; y; y &= y - 1) {
            auto &m = E.MU[__builtin_ctzll(y)];
            a ^= LD(&m[0]);
            b ^= LD(&m[8]);
          }
          STO(Q + 16 * j, a);
          STO(Q + 16 * j + 8, b);
        }
        for (int g = 0, p0 = iv ? 4 : 0, b0 = 0; g < G; g++) {
          const Z *c = co + (size_t)g * k * N;
          int m = min(8, r / 8 - 8 * g), n[4], tot = 0;
          for (int j = 0; j < N; j++) tot += n[j] = (min(8, L - 8 * j) * m + 7) / 8;
          __mmask64 mk = ~0ULL >> 64 - (L - 8 * N + 8) * m;
          Z tr = LD(ix[1 + (m < 8)]), id = _mm512_set1_epi64(0x8040201008040201ULL);
          for (int x = 0; x < B; x++) {
            Z a[N];
            for (int i = 0; i < N; i++) a[i] = x < k ? c[x * N + i] : _mm512_setzero_si512();
            for (int j = 1; x + j * B < k; j++) {
              const Z *y = c + (x + j * B) * N;
              _Pragma("GCC unroll 16")
              for (int i = 0; i < N * N; i++)
                a[i / N] ^=
                    _mm512_gf2p8affine_epi64_epi8(y[i % N], _mm512_set1_epi64(Q[16 * j + i / N * 4 + i % N]), 0);
            }
            for (int i = 0; i < N; i++) w[x * N + i] = a[i];
          }
          auto fn = [&](Z *p, int c) {
            if (base + c >= F_.n) return;
            Z x[8][N], y[8 * N + 32], *s = st + c / 8 * SS, *o = y;
            _Pragma("GCC unroll 32")
            for (int i = 0; i < 8 * N; i++) x[i / N][i % N] = p[i];
            _Pragma("GCC unroll 3")
            for (int l = 2; l >= 0; l--) {
              _Pragma("GCC unroll 8")
              for (int i = 0; i < 8; i++)
                if (!(i >> l & 1)) bf1<N>(x[i], x[i + (1 << l)], W + 16 * (c + ((i >> l + 1) * 2 + 1 << l)));
            }
            _Pragma("GCC unroll 4")
            for (int j = 0; j < N; j++) {
              Z u[8];
              _Pragma("GCC unroll 8")
              for (int i = 0; i < 8; i++)
                u[i] = _mm512_maskz_permutexvar_epi8(j < N - 1 ? ~0ULL : mk, tr,
                                                     _mm512_gf2p8affine_epi64_epi8(id, x[i][j], 0));
              tr8(u);
              _Pragma("GCC unroll 8")
              for (int i = 0; i < 8; i++) o[i] = u[i];
              o += n[j];
            }
            if (!g) {
              if (SS > 20)
                for (int i = 0; i < SS; i++) s[i] = _mm512_setzero_si512();
              if (iv)
                for (int i = 0; i < 4; i++) s[i] = _mm512_set1_epi64(iv[i]);
            }
            Z tg = _mm512_set1_epi64(ktag(ly, 2, b0, base + c)) + _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);
            o = y;
            int l = tot;
            if (SP_) {
              for (int i = 20 - p0, f = b0; i < tot && f < nd; i += 21, f++) {
                int q = nl - nd + f;
                q += q / 167;
                s[25 + q / 8 - q0] ^= _mm512_slli_epi64(_mm512_srli_epi64(y[i], 56), q % 8 * 8);
                y[i] &= _mm512_set1_epi64(~0ULL >> 8);
              }
              if (g == G - 1) {
                int a = q0 - 21 * b0 - p0;
                for (l = a + SS - 25; l > tot;) y[--l] = _mm512_setzero_si512();
                for (l = a; l < a + SS - 25; l++) y[l] ^= s[25 + l - a];
              }
            }
            for (int p = p0, b = b0;; b++, p = 4 * !SP_, tg += _mm512_set1_epi64(1ULL << 40)) {
              int e = min(l, en - p);
              bool z = b == nb - 1;
              if (z ? g < G - 1 : e < en - p && g < G - 1) {
                for (int i = 0; i < e; i++) s[p + i] = SP_ ? s[p + i] ^ o[i] : o[i];
                return;
              }
              if (SS == 20 && p == 4 && e == 16)
                kx_b(o, s, rc, &tg);
              else {
                for (int i = 0; i < e; i++) s[p + i] = SP_ ? s[p + i] ^ o[i] : o[i];
                if (SP_) {
                  if (z)
                    s[TL] ^= tg, kx_d(s, s, rc);
                  else
                    s[TL] ^= _mm512_set1_epi64(4ULL + ly << 56), kx_a(s, s, rc);
                } else {
                  for (int i = p + e; i < TL; i++) s[i] = _mm512_setzero_si512();
                  kx_b(s + 4, s, rc, &tg);
                }
              }
              o += e;
              l -= e;
              if (z) return dg8(s, &lv[0][base + c]);
            }
          };
          sub<N>(w, M - 1, 0, W, fn);
          for (p0 += tot; p0 >= en && b0 < nb - 1; b0++) p0 -= en - 4 * !SP_;
        }
      }
      free(w);
    }
    free(co);
  }
  void build(FEnc &E) {
    lv.resize(F_.dep[0] + 1);
    lv[0].resize(F_.n + 56);
    if (E.NP == 3)
      bld<3>(E);
    else if (E.NP == 4)
      bld<4>(E);
    else
      exit(2);
    cntKec += F_.n * nblk(colB, iv);
    upper();
  }
};
