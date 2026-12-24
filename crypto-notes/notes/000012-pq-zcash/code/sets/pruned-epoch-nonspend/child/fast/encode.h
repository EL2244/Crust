// encode.h: encode and hash all columns of a tree (GFNI). A point is 8 byte planes of 64 words in the tower basis; two cache phases; one
// change of basis; same digests as Tree::rec
#ifdef _OPENMP
#include <omp.h>
#else
#define omp_get_num_threads() 1
#define omp_get_max_threads() 1
#define omp_get_thread_num() 0
#endif
namespace en {
typedef u64 V __attribute__((vector_size(64)));
static thread_local const V *pq, *pz;
static thread_local u64 zn;
#define PQ(n) UN for (int i_ = 0; i_ < n; i_++) _mm_prefetch(pp++, _MM_HINT_T1);
#define NOI static __attribute__((noinline))
#ifdef PORT
#ifndef W16
#include "encode_avx.h"
#else
#include "encode_words.h"
#endif
#else
#define VC_ "+v"
#define B8(x) (V{} + (x))
#define Y3(a, b, c) (V) _mm512_ternarylogic_epi64((VI)(a), (VI)(b), (VI)(c), 0x96)
#define UP(n, a, b) (V) _mm512_unpack##n((VI)(a), (VI)(b))
static u64 CV[2][64], G4[4][256][16], D8[256];
static V P1, P2;
static void init() {
  static const u8 O[16] = {0, 10, 1, 11, 4, 14, 5, 15, 2, 8, 3, 9, 6, 12, 7, 13};
  for (int i = 0; i < 16384; i++) G4[i >> 12][i >> 4 & 255][O[i % 16]] = GT[i >> 12][i >> 4 & 255][i % 16];
  for (int i = 0; i < 256; i++) D8[i] = G4[0][i][0];
  for (int i = 0; i < 128; i++) {
    int o = i / 8 % 8, j = i % 8;
    CV[i / 64][i % 64] = GC[i / 64][o % 2 * 8 + (o / 2 ^ j / 2) * 2 + j % 2][o / 2];
  }
  for (int i = 0; i < 64; i++) ((u8 *)&P1)[i] = i % 8 * 8 + i / 8, ((u8 *)&P2)[i] = i / 2 % 8 * 8 + i / 16 * 2 + i % 2;
}
AI void t8(V *r) {
  V t[8], u[8];
  UN for (int i = 0; i < 8; i += 2) t[i] = UP(lo_epi64, r[i], r[i + 1]), t[i + 1] = UP(hi_epi64, r[i], r[i + 1]);
  UN for (int i = 0; i < 4; i++) {
    int a = i % 2 + i / 2 * 4;
    u[a] = (V)_mm512_shuffle_i64x2((VI)t[a], (VI)t[a + 2], 0x88);
    u[a + 2] = (V)_mm512_shuffle_i64x2((VI)t[a], (VI)t[a + 2], 0xdd);
  }
  UN for (int i = 0; i < 4; i++) r[i] = (V)_mm512_shuffle_i64x2((VI)u[i], (VI)u[i + 4], 0x88),
                                 r[i + 4] = (V)_mm512_shuffle_i64x2((VI)u[i], (VI)u[i + 4], 0xdd);
}
// R levels on n blocks of q 2^R points; y = first point >> lowest level; W = 1: GF(2^8), 2: GF(2^16); np planes a point
template <int R, int W, int X> NOI void lv(V *d, const V *s, int n, long q, long y, long ds, const u8 *k) {
  const V *pp = pq, *z0 = pz;
  u64 zl = zn;
  static const V zz[2] = {};
  V b[3][4];
  const u64 *t[3];
  UN for (int l = 0; l < R; l++) {
    const u64 *g = G4[1][y >> l + 8];
    b[l][0] = B8(g[0]);
    b[l][1] = B8(g[1]);
    b[l][2] = B8(g[4]);
    b[l][3] = B8(g[5]);
    t[l] = D8 + (y >> l & 255);
  }
  if (!X) ds = q; // q in registers; X: scattered stores (2: streamed)
  for (; n--; d += (ds << R) - q, s += (q << R) - q) {
    for (long i = 0; i < q; i += W, d += W, s += W) {
      if (!X && k && !k[q + i >> 2]) {
        if (d != s) UN for (int j = 0; j < W << R; j++) d[j / W * q + j % W] = V{};
        continue;
      }
      PQ((W << R) / 8) V a[1 << R][W];
      UN for (int j = 0; j < 1 << R; j++) {
        const V *p = s + j * q;
        if (j > 5 && W < 2 && p - z0 < zl) p = zz;
        UN for (int e = 0; e < W; e++) a[j][e] = p[e];
      }
      UN for (int l = 0; l < R; l++) asm("" : "+r"(t[l]));
      UN for (int l = R - 1; l >= 0; l--) UN for (int g = 0; g < 1 << R - 1 - l; g++) {
        V e = B8(t[l][2 * g]), f = e ^ b[l][0], h = e ^ b[l][3];
        UN for (int j = 0; j < 1 << l; j++) {
          V *x = a[g << l + 1 | j], *z = x + (W << l);
          if (W == 1) x[0] ^= GA(z[0], e);
          else x[0] = Y3(x[0], GA(z[0], f), GA(z[W - 1], b[l][1])), x[W - 1] = Y3(x[W - 1], GA(z[0], b[l][2]), GA(z[W - 1], h));
          UN for (int e = 0; e < W; e++) z[e] ^= x[e];
        }
      }
      UN for (int j = 0; j < W << R; j++) if (X > 1) _mm512_stream_si512((VI *)d + j / W * ds + j % W, (VI)a[j / W][j % W]);
      else d[j / W * ds + j % W] = a[j / W][j % W]; }
    UN for (int l = 0; l < R; l++) t[l] += 1 << R - l;
  }
  pq = pp;
}
NOI void l32(V *d, const V *s, int n, int q, long y, const u8 *k) {
  const V *pp = pq;
  V m[16];
  UN for (int j = 0; j < 16; j++) m[j] = B8(G4[1][y >> 8 & 255][j] ^ G4[2][y >> 16 & 255][j] ^ G4[3][y >> 24][j]);
  const u64 *g = D8 + (y & 255);
  for (; n--; g += 2, d += 4 * q, s += 4 * q) {
    V e = B8(*g), c[4] = {m[0] ^ e, m[5] ^ e, m[10] ^ e, m[15] ^ e};
    for (int i = 0; i < q; i++, d += 4, s += 4) {
      if (!k[3 * q + i]) {
        if (k[q + i] || d != s) UN for (int j = 0; j < 4; j++) d[4 * q + j] = d[j] = s[j];
        continue;
      }
      PQ(1) V z[4];
      UN for (int j = 0; j < 4; j++) z[j] = s[4 * q + j];
      UN for (int j = 0; j < 4; j++) {
        V x = Y3(Y3(s[j], GA(z[j], c[j]), GA(z[j ^ 1], m[4 * j + (j ^ 1)])), GA(z[j ^ 2], m[4 * j + (j ^ 2)]),
                 GA(z[j ^ 3], m[4 * j + (j ^ 3)]));
        d[j] = x;
        d[4 * q + j] = x ^ z[j];
      }
    }
  }
  pq = pp;
}
// n levels on 2^n points with twiddle base y (at the lowest level): s -> t .. t -> d
#define L_(X) lv<1, 1, X>, lv<1, 2, X>, lv<2, 1, X>, lv<2, 2, X>, lv<3, 1, X>, lv<3, 2, X>
static void run(V *d, const V *s, V *t, long np, int n, long y, long ds = 0, int X = 0, const u8 *k = 0) {
  static void (*const f[18])(V *, const V *, int, long, long, long, const u8 *) = {L_(0), L_(1), L_(2)};
  int n32 = 0;
  while (y >> n32 + 16 && n32 < n) n32++;
  for (int l = n; l; s = t)
    if (l <= n32) l--, l32(l ? t : d, s, 1 << n - l - 1, 1 << l, y >> l, k);
    else {
      int r = l - n32, R = r == 4 ? 2 : std::min(r, 3);
      l -= R;
      f[6 * X * !l + 2 * R - 2 + !!(y >> l + 8)](l ? t : d, s, 1 << n - l - R, np << l, y >> l, ds, k);
    }
}
NOI void msg(V *M, V *T, const V *a, const V *b, int ng) {
  const V *pp = pq;
  pq += 24;
  for (int p = 0; p < 8; p++, a += 8, b += 8) {
    PQ(3) V x[16];
    UN for (int i = 0; i < 8; i++) x[i / 4 * 8 + i % 4] = a[i], x[i / 4 * 8 + 4 + i % 4] = b[i];
    for (int h = 0; h < 2; h++) {
      V c[8], e[8];
      const u64 *m = CV[0] + 32 * h;
      UN for (int o = 0; o < 4; o++) {
        V u = {}, v = {};
        UN for (int j = 0; j < 8; j += 2) {
          V f = B8(m[8 * o + j]), g = B8(m[8 * o + j + 1]);
          asm("" : "+v"(f), "+v"(g));
          u = j ? Y3(u, GA(x[j], f), GA(x[j + 1], g)) : GA(x[j], f) ^ GA(x[j + 1], g);
          v = j ? Y3(v, GA(x[8 + j], f), GA(x[9 + j], g)) : GA(x[8 + j], f) ^ GA(x[9 + j], g);
        }
        c[o] = u;
        c[4 + o] = v;
      }
      UN for (int i = 0; i < 8; i += 2) e[i] = UP(lo_epi8, c[i], c[i + 1]), e[i + 1] = UP(hi_epi8, c[i], c[i + 1]);
      UN for (int i = 0; i < 4; i++) {
        int u = i / 2 * 4 + i % 2;
        c[i / 2 * 4 + i % 2 * 2] = UP(lo_epi16, e[u], e[u + 2]);
        c[i / 2 * 4 + i % 2 * 2 + 1] = UP(hi_epi16, e[u], e[u + 2]);
      }
      UN for (int i = 0; i < 4; i++) T[(4 * i + h) * 8 + p] = UP(lo_epi32, c[i], c[4 + i]),
                                                         T[(4 * i + 2 + h) * 8 + p] = UP(hi_epi32, c[i], c[4 + i]);
    }
  }
  for (int g = 0; g < 2 * ng; g++) {
    V r[8];
    UN for (int i = 0; i < 8; i++) r[i] = T[8 * g + i];
    t8(r);
    UN for (int i = 0; i < 8; i++) M[g / 2 * 16 + 2 * i + g % 2] = r[i];
  }
}
NOI void tp2(V *d, const V *s, long n, int L, long v) {
  V a = B8(D8[v]), b = B8(D8[v / 2]);
  for (long i = 0; i < n; i++, s++) d[i] = L < 2 ? *s ^ GA(s[n], a) : Y3(*s, GA(s[2 * n], b), GA(s[n] ^ GA(s[3 * n], b), a));
} // block v of the top L levels
AI void cp(V *d, const V *s) { _mm512_stream_si512((VI *)d, (VI)*s); }
AI void top(V *r) {
  V x[8];
  UN for (int i = 0; i < 8; i++) x[i] = (V)_mm512_permutexvar_epi8((VI)P1, (VI)r[i]);
  t8(x);
  for (int o = 0; o < 8; o++) {
    V u = {};
    UN for (int j = 0; j < 8; j++) u ^= GA(x[j], B8(CV[1][8 * o + j]));
    r[o] = (V)_mm512_permutexvar_epi8((VI)P2, (VI)u);
  }
}
#endif
#define CM ,
#ifdef WORDS
#define WD(a, b) a
#else
#define WD(a, b) b
#endif
#define PF_(p, c, i)                                                                                                                       \
  if ((i) < NL) {                                                                                                                          \
    if (NL < 16) _mm_prefetch(p + (i), _MM_HINT_T1);                                                                                       \
    _mm_prefetch(c + (i), _MM_HINT_T1);                                                                                                    \
    if (C) cp(e + (i) / 2 * rs + (i) % 2, g + (i));                                                                                        \
  }
#define M_(i) (s[i] < 8 ? m0 : m1)[s[i] % 8]
template <int C>
NOI void GP_(VU *o, const VU *h, const VU *m0, const VU *m1, u64 T, VU ix, const V *p, const V *c, V *e, const V *g, long rs) {
  VU v[16], z = {};
  UN for (int i = 0; i < 8; i++) v[i] = h[i];
  UN for (int i = 0; i < 4; i++) v[8 + i] = z + IV4[i];
  v[12] = ix + (u32)T;
  v[13] = z + (u32)(T >> 32);
  v[14] = z + 64;
  v[15] = z + 27;
  UN for (int r = 0; r < 7; r++) {
    const u8 *s = SCH[r];
    PF_(p, c, 2 * r)
    GG(0, 4, 8, 12, M_(0), M_(1)) GG(1, 5, 9, 13, M_(2), M_(3)) if (r > 4) PF_(p, c, 9 + r) GG(2, 6, 10, 14, M_(4), M_(5))
        GG(3, 7, 11, 15, M_(6), M_(7)) asm(""
                                           : VC_(v[0])::"memory");
    PF_(p, c, 2 * r + 1)
    GG(0, 5, 10, 15, M_(8), M_(9)) GG(1, 6, 11, 12, M_(10), M_(11)) GG(2, 7, 8, 13, M_(12), M_(13))
        GG(3, 4, 9, 14, M_(14), M_(15)) asm(""
                                            : VC_(v[0])::"memory");
  }
  UN for (int i = 0; i < 8; i++) o[i] = v[i] ^ v[i + 8];
}
#if defined __aarch64__ && !defined NEON_NO_CLMUL
#include "encode_neon.h"
#endif
static void tree(VU *out, vector<Part> &P, int w, int mc, long nx, int tl, int jt, int ns = 1, long x0 = 0, int lu = 0, int um = 1,
                 long xe = 1L << 40) {
#if defined __aarch64__ && !defined NEON_NO_CLMUL
  if (tree_neon(out, P, w, mc, nx, tl, jt, lu, um)) return;
#endif
  int wc = ncol(w), ws = w + 7 & ~7;
  if (ns > 1) w = ns * ws;
  static int in;
  if (!in++) init();
  int ng = w + 63 >> 6,
      LO = mc < 8   ? mc
           : ns > 1 ? 5 + (mc > 12)
                    : 7,
      LM = std::max(0, mc - LO - 8 + (4 * um <= 3 << lu && mc < 17)), LA = mc - LO - LM;
  long n0 = 1 << LO, na = 1 << LA, ts = 2 * na, rs = 8 * ng * n0 + 2, bs = rs * na;
  const u64 *gp[64];
  int gd[64], gw[64], n = 0;
  long gk[64], km = 0;
  u8 lk[256] = {};
  vector<int> lt; // lk[2^l + r]: some coefficient = r mod 2^l lies in a row < um (the row count, not the content); lt: live tiles first
  for (auto &q : P)
    for (int i = 0; i < q.w; i += 8, n++) gp[n] = q.src + i, gd[n] = q.dl, gw[n] = q.w, km = std::max(km, gk[n] = q.src ? q.kc << q.dl : 0);
  auto dead = [&](long x) {
    int z = 0;
    for (int i = 0; i < lu; i++) z += z + (x >> i & 1);
    return z >= um;
  };
  for (int i = 0; i < n0; i++) lk[n0 + i] = !dead(i);
  for (int l = n0 / 2; l; l /= 2)
    for (int i = 0; i < l; i++) lk[l + i] = lk[2 * l + i] | lk[3 * l + i];
  long nl = 0;
  auto lv_ = [&](int i) { return lk[n0 + i / 2 % n0] && WD(i / 2 / n0 * 32 + i % 2 * 16 < w, 1); };
  for (int z = 2; z--;)
    for (int i = 0; i < 4 * ng * n0; i++)
      if (lv_(i) == z) lt.push_back(i);
  for (int i : lt) nl += lv_(i);
  long tp = 4 * ng * n0 / na, tz = ts << LM;
  if (4 * ng * n0 % na || LM > 2 || ns * wc > 8 * ng) abort();
  vector<int> rk(lt.size());
  for (int i = 0; i < lt.size(); i++) rk[lt[i]] = i;
  V *S = (V *)pbig(64 * (LA ? (nl + tp - 1) / tp * tp * tz : bs)); // live tiles only
  _Pragma("omp parallel for") for (long x = 0; x < km; x++) if (!dead(x)) for (int g = 0; g < ng; g++) {
    V r[8];
    for (int i = 0, k = 8 * g; i < 8; i++, k++)
      r[i] = k < n && x < gk[k] && !(x & (1 << gd[k]) - 1) ? *(V *)(gp[k] + (x >> gd[k]) * gw[k]) : V{};
    top(r);
    for (int o = 0; o < 8; o++) {
      V &u = r[o];
      long i = rk[((g * 2 + o / 4) * n0 + x % n0) * 2 + o / 2 % 2];
      if (LA) {
        if (i < nl) S[i * tz + x / n0 * 2 + o % 2] = u;
      } else S[((g * 2 + o / 4) * n0 + x) * 4 + o % 4] = u;
    }
  }
  long nt = ng << mc > 4096 && LA > 2, nu = (nx - 1 >> LO + LA) + 1, z = 2 * bs + 1100;
  vector<long> cn(nu + 256);
  V *B0 = nt ? (V *)pbig(64 * z) : 0; // large: the threads share the buffers and split each unit
  _Pragma("omp parallel") {
    V *B = B0, *t, *F, *M;
    _Pragma("omp critical") t = (V *)pbig(64 * (2200 * ng + 1100 + z * !nt));
    M = t + 640;
    F = M + 128 * ng + 32;
    V *H = F + 1024 * ng + 8;
    if (!nt) B = H + 1024 * ng;
    VU ln;
    for (int i = 0; i < NL; i++) ln[i] = i;
    long k = omp_get_thread_num(), m = omp_get_num_threads(), u0 = nt ? 0 : nu * k / m, u1 = nt ? nu : nu * (k + 1) / m;
    for (long u = u0 - !!LA; u < u1; u++) {
      long v = u + 1;
      int nx_ = LA && v < u1;
      V *d = B + v % 2 * bs;
      long lc = 0, *cp_ = nt ? &cn[v] : &lc;
      for (long a = __atomic_fetch_add(cp_, 1, 0), an, x; a < na && (x = (u * na + a) * n0) < nx; a = an) {
        an = __atomic_fetch_add(cp_, 1, 0);
        long a1 = an % na;
        V *b = B + (u & 1) * bs + a * rs, *p = an < na ? b + (an - a) * rs : d + a1 * rs;
        int A = nx_ && a * tp < nl, C = A && nt && u >= u0, *q = &lt[a * tp];
        long hi = 0;
        pq = p;
        if (A)
          for (long i = 0; i < tp; i++) {
            V *c = S + (a * tp + i) * tz, *y = C ? H + i * ts : t;
            zn = LM ? 0 : ts - (km + n0 - 1) / n0 * 2;
            pz = c + ts - zn;
            if (LM) tp2(y, c, ts, LM, v), c = y;
            if (C) run(y, c, y, 2, LA, v << LA);
            else run(d + 2 * q[i], c, t, 2, LA, v << LA, rs, 1 + nt);
          }
        if (u < u0) continue;
        for (int g = 0; g < WD(w + 31 >> 5, 2 * ng); g++)
          run(F + g * 4 * n0, (LA ? b : S) + g * 4 * n0, F + g * 4 * n0, 4, LO, x, 0, 0, WD(lk CM std::min(4, w - 32 * g + 7 >> 3), lk));
#ifdef __aarch64__
        if (n0 >= 16 && nx % 16 == 0) {
          for (int i = 0; i < n0 && x + i < nx; i += 16) {
            for (int g = 0; g < ng; g++)
              msg16(M + 128 * g, F + (2 * g * n0 + i) * 4, F + (2 * g * n0 + n0 + i) * 4, std::min(8, w - 64 * g + 7 >> 3));
            V h[8], c[2], last[16] = {};
            for (int j = 0; j < 8 * ng; j++) {
              for (int z = 0; z < 4; z++, p += NL, hi += NL) {
                V *e = d + 2 * q[hi >> LA + 1] + (hi / 2 & na - 1) * rs,
                  *o = a1 * tp < nl && (LM || (hi / 2 & na - 1) * n0 < km) ? S + a1 * tp * tz + (hi << LM) : M, *g = H + hi;
                for (int r = 0; r < NL; r++) PF_(p, o, r)
              }
              if (j >= wc) continue;
              u64 T = TG(K_COL, tl, j);
              for (int z = 0; z < 4; z++) ((VU *)c)[z] = (ln + (u32)(x0 + x + i + 4 * z) << jt) + (u32)T, ((VU *)c)[4 + z] = VU{} + (u32)(T >> 32);
              if (8 * j + 8 >= ws) memcpy(last, M + 8 + 16 * j, 512);
              b3_half(h, j ? h : M, 8 * j + 8 < ws ? M + 8 + 16 * j : last, c, 64, 27);
            }
            for (int z = 0; z < 32; z++) out[(x0 + x + i) / 4 * 8 + z] = ((VU *)(h + z % 8))[z / 8];
          }
          continue;
        }
#endif
        for (int i = 0; i < n0 && x + i < nx; i += NL) {
          for (int g = 0; g < ng; g++)
            msg(M + 8 * NL * g, t, F + (2 * g * n0 + i) * 4, F + (2 * g * n0 + n0 + i) * 4, std::min(8, w - 64 * g + 7 >> 3));
          VU h[8], *m = (VU *)M;
          for (int j = 0; j < 8 * ng; j++, p += NL, hi += NL) {
            V *e = d + 2 * q[hi >> LA + 1] + (hi / 2 & na - 1) * rs,
              *o = a1 * tp < nl && (LM || (hi / 2 & na - 1) * n0 < km) ? S + a1 * tp * tz + (hi << LM) : M, *g = H + hi;
            int r = j % wc;
            long y = x0 + j / wc * nx + x + i;
            VU *n = m + j / wc * 2 * ws;
            if (j < ns * wc && y < xe)
              (C ? GP_<1> : GP_<0>)(r == wc - 1 ? out + y / NL * 8 : h, r ? h : n, n + 8 + 16 * r,
                                    8 * r + 8 < ws ? n + 16 + 16 * r : m + 128 * ng, TG(K_COL, tl, r), ln + (u32)y << jt, p, o, e, g, rs);
            else
              for (int r = 0; r < 16; r++) PF_(p, o, r)
          }
        }
      }
      if (nt) {
        _mm_sfence();
        _Pragma("omp barrier")
      }
    }
    _Pragma("omp critical") unbig(t);
  }
  unbig(B0);
  unbig(S);
}
// narrow columns: f(X + om(s D)) for ns values of s side by side fill the planes and share the twiddles of [0, D)
static int narrow(VU *out, Part &p, int w, int mc, long nx, int tl, int jt) {
  int ws = w + 7 & ~7, ns = 64 / (ws & -ws), nv = ws / NQ;
  long D = std::min(nx & -nx, 65536L), k = p.kc;
  auto co = [&](long d) { return (nx / d + ns - 1) / ns * (d + 3 * k); };
  while (D > k && co(D / 2) < co(D)) D /= 2;
  if (ws > 56 || mc < 5 || mc > 15 || omp_get_max_threads() > 2 || k != 1 << mc || D < k || ns * co(D) * 5 > nx * 6) return 0;
  vector<Part> q(ns, p);
  u64 *b = (u64 *)pbig(8 * ns * ws * k);
  for (long x = 0; x < nx; x += ns * D) {
    _Pragma("omp parallel for") for (int s = 0; s < ns; s++) {
      VQ *a = (VQ *)(q[s].src = b + s * ws * k);
      q[s].w = ws;
      for (long i = 0; i < k; i++) memcpy(a + i * nv, p.src + i * p.w, 8 * ws);
      for (int l = 0; l < mc; l++) {
        TW t = tw(omf(x + s * D >> l));
        for (long i = 0; i < k; i += 2 << l)
          for (long j = i * nv, e = nv << l; j < i * nv + e; j++) a[j] ^= mv(a[j + e], t);
      }
    }
    tree(out, q, w, mc, D, tl, jt, ns, x, 0, 1, nx);
  }
  unbig(b);
  return 1;
}
} // namespace en
