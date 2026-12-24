// masked-column kernels: samplers, int16 commitments, rejection step
#include "mask_kernels.h"
#include <openssl/evp.h>
#include <gmpxx.h>
#include <map>
const int mk_L = 32639;
__int128 mk_padd = 0;
std::vector<std::pair<int16_t*, int>> mk_ov;
typedef __m512i I;
typedef __m512d D;
void Rng::seed(const unsigned char k[32], u64 st) {
  if (!c) c = EVP_CIPHER_CTX_new();
  unsigned char iv[16] = {0};
  memcpy(iv + 8, &st, 8);
  EVP_EncryptInit_ex((EVP_CIPHER_CTX*)c, EVP_chacha20(), 0, k, iv);
  o = 8192;
}
void Rng::fill() {
  static const unsigned char z[8192] = {0};
  int n;
  EVP_EncryptUpdate((EVP_CIPHER_CTX*)c, b, &n, z, 8192);
  o = 0;
}
typedef mpf_class M;
static const int PR = 320;
static int pr_ = (mpf_set_default_prec(PR), 0);
static M mk(double x) { return M(x, PR); }
static const M& mpi() {
  static M p("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798",
             PR);
  return p;
}
static M mexp(M x) {
  M s(1, PR), t(1, PR);
  mpf_div_2exp(x.get_mpf_t(), x.get_mpf_t(), 12);
  for (int i = 1; i < 48; i++) {
    t = t * x / i;
    s += t;
  }
  for (int i = 0; i < 12; i++) s = s * s;
  return s;
}  // |x|<300
// accept with probability exp(-E): E in double for the first 53 bits, ex() (320-bit) when those do not decide
template <class G>
static inline bool acc(Rng& R, unsigned h, double E, G ex) {
  if (h * 0x1p-16 > E + 1e-9) return 1;
  u64 w = R.u();
  double u = (h + (w >> 27) * 0x1p-37) * 0x1p-16, q = -expm1(-E);
  if (fabs(u - q) > 1e-11) return u > q;
  M x(h, PR);
  for (int i = 0; i < 3; i++) {
    mpf_mul_2exp(x.get_mpf_t(), x.get_mpf_t(), 64);
    x += M((unsigned long)(i ? R.u() : w), PR);
  }
  mpf_div_2exp(x.get_mpf_t(), x.get_mpf_t(), 208);
  return x > 1 - mexp(-ex());
}
// D_{mZ+r,s}: 192-bit cumulative tables, 12-bit first look
struct Tab {
  int m, K;
  double s, X;
  std::vector<u64> cd;
  int8_t* l8;
  int16_t* l16;
  Tab(int m_, double s_) : m(m_), s(s_) {
    X = 14.6 * s / sqrt(2 * M_PI);
    K = X / m + 1;
    int n = 2 * K + 1;
    cd.resize(3 * n * m);
    l8 = al<int8_t>(m * 4096 + 64);
    l16 = al<int16_t>(m * 4096 + 64);
    M a = mpi() / (mk(s) * mk(s));
    for (int r = 0; r < m; r++) {
      std::vector<M> w(n);
      M t(0, PR);
      for (int i = 0; i < n; i++) {
        long x = r + (long)m * (i - K);
        if (labs(x) <= X) t += mexp(-a * x * x);
        w[i].set_prec(PR);
        w[i] = t;
      }
      for (int i = 0; i < n; i++) {
        M y = w[i] / t;
        u64* c = &cd[3 * (r * n + i)];
        if (y >= 1 || w[i] == t) {
          c[0] = c[1] = c[2] = ~0ULL;
          continue;
        }
        mpf_mul_2exp(y.get_mpf_t(), y.get_mpf_t(), 192);
        mpz_class z(y);
        for (int j = 0; j < 3; j++) c[2 - j] = mpz_getlimbn(z.get_mpz_t(), j);
      }
      int i = 0;
      for (u64 h = 0; h < 4096; h++) {
        while (cd[3 * (r * n + i)] >> 52 < h) i++;
        bool am = cd[3 * (r * n + i)] >> 52 == h;
        l16[r * 4096 + h] = am ? -32768 + i : i - K;
        l8[r * 4096 + h] = am || K > 120 ? -128 : i - K;
      }
    }
  }
  __attribute__((noinline)) int slow(Rng& R, int r, unsigned h) {
    int n = 2 * K + 1, i = l16[r * 4096 + h] + 32768;
    u64 u[3] = {(u64)h << 52 | R.u() >> 12, 0, 0};
    bool g = 0;
    for (;; i++) {
      const u64* c = &cd[3 * (r * n + i)];
      if (u[0] < c[0]) return i - K;
      if (u[0] == c[0]) {
        if (!g) {
          g = 1;
          u[1] = R.u();
          u[2] = R.u();
        }
        if (u[1] < c[1] || (u[1] == c[1] && u[2] <= c[2])) return i - K;
      }
    }
  }
  inline int k(Rng& R, int r, unsigned h) {
    int v = l16[r * 4096 + h];
    return v < -16384 ? slow(R, r, h) : v;
  }
  __attribute__((noinline)) int slow16(Rng& R, int r, unsigned h) {
    int n = 2 * K + 1, i = l16[r * 4096 + (h >> 4)];
    if (i > -16384) return i;
    i += 32768;
    u64 u[3] = {(u64)h << 48 | R.u() >> 16, 0, 0};
    bool g = 0;
    for (;; i++) {
      const u64* c = &cd[3 * (r * n + i)];
      if (u[0] < c[0]) return i - K;
      if (u[0] == c[0]) {
        if (!g) {
          g = 1;
          u[1] = R.u();
          u[2] = R.u();
        }
        if (u[1] < c[1] || (u[1] == c[1] && u[2] <= c[2])) return i - K;
      }
    }
  }
  uint16_t* bs = 0;
  void mkbs() {
    bs = al<uint16_t>(1024);
    int n = 2 * K + 1;
    for (int l = 0; l < 5; l++)
      for (int q = 0; q < 1 << l; q++)
        for (int r = 0; r < 16; r++)
          bs[(l ? 16 << l : 0) + 16 * q + r] = cd[3 * (r * n + K - 17 + ((2 * q + 1) << (4 - l)))] >> 48;
  }
};
// 32 lanes of 16 bits, m=16: binary search over k in [-16,15] on a 16-bit first look; ties and the two end classes go
// to the full table
struct BS {
  I t[16];
  Tab& T;
  BS(Tab& a) : T(a) {
    if (!T.bs) T.mkbs();
    for (int i = 0; i < 16; i++) t[i] = _mm512_load_si512(T.bs + 32 * i);
  }
  inline __attribute__((always_inline)) I k(Rng& R, I r, I h) {
    const I s = _mm512_set1_epi16(16);
    I x = _mm512_permutexvar_epi16(r, t[0]), mn = _mm512_xor_si512(x, h);
    __mmask32 m0 = _mm512_cmpgt_epu16_mask(h, x);
    I q = _mm512_mask_add_epi16(r, m0, r, s);
    x = _mm512_permutexvar_epi16(q, t[1]);
    mn = _mm512_min_epu16(mn, _mm512_xor_si512(x, h));
    __mmask32 m1 = _mm512_cmpgt_epu16_mask(h, x);
    q = _mm512_sub_epi16(_mm512_add_epi16(q, q), r);
    q = _mm512_mask_add_epi16(q, m1, q, s);
    x = _mm512_permutex2var_epi16(t[2], q, t[3]);
    mn = _mm512_min_epu16(mn, _mm512_xor_si512(x, h));
    __mmask32 m = _mm512_cmpgt_epu16_mask(h, x);
    q = _mm512_sub_epi16(_mm512_add_epi16(q, q), r);
    q = _mm512_mask_add_epi16(q, m, q, s);
    x = _mm512_mask_mov_epi16(_mm512_permutex2var_epi16(t[4], q, t[5]), m0, _mm512_permutex2var_epi16(t[6], q, t[7]));
    mn = _mm512_min_epu16(mn, _mm512_xor_si512(x, h));
    m = _mm512_cmpgt_epu16_mask(h, x);
    q = _mm512_sub_epi16(_mm512_add_epi16(q, q), r);
    q = _mm512_mask_add_epi16(q, m, q, s);
    x = _mm512_mask_mov_epi16(
        _mm512_mask_mov_epi16(_mm512_permutex2var_epi16(t[8], q, t[9]), m1, _mm512_permutex2var_epi16(t[10], q, t[11])),
        m0,
        _mm512_mask_mov_epi16(_mm512_permutex2var_epi16(t[12], q, t[13]), m1,
                              _mm512_permutex2var_epi16(t[14], q, t[15])));
    mn = _mm512_min_epu16(mn, _mm512_xor_si512(x, h));
    m = _mm512_cmpgt_epu16_mask(h, x);
    q = _mm512_srli_epi16(q, 4);
    q = _mm512_add_epi16(q, q);
    q = _mm512_mask_add_epi16(q, m, q, _mm512_set1_epi16(1));
    unsigned a = _mm512_testn_epi16_mask(mn, mn) |
                 _mm512_cmpgt_epu16_mask(_mm512_sub_epi16(q, _mm512_set1_epi16(1)), _mm512_set1_epi16(29));
    q = _mm512_sub_epi16(q, s);
    if (__builtin_expect(a, 0)) {
      alignas(64) int16_t u[32], v[32], w[32];
      _mm512_store_si512(u, r);
      _mm512_store_si512(v, h);
      _mm512_store_si512(w, q);
      for (; a; a &= a - 1) {
        int i = __builtin_ctz(a);
        w[i] = T.slow16(R, u[i], (uint16_t)v[i]);
      }
      q = _mm512_load_si512(w);
    }
    return q;
  }
};
static inline void t16(I* r) {
  I a[16];
  for (int i = 0; i < 8; i++) {
    a[2 * i] = _mm512_unpacklo_epi32(r[2 * i], r[2 * i + 1]);
    a[2 * i + 1] = _mm512_unpackhi_epi32(r[2 * i], r[2 * i + 1]);
  }
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 2; j++) {
      r[4 * i + 2 * j] = _mm512_unpacklo_epi64(a[4 * i + j], a[4 * i + 2 + j]);
      r[4 * i + 2 * j + 1] = _mm512_unpackhi_epi64(a[4 * i + j], a[4 * i + 2 + j]);
    }
  for (int i = 0; i < 2; i++)
    for (int j = 0; j < 4; j++) {
      a[8 * i + j] = _mm512_shuffle_i32x4(r[8 * i + j], r[8 * i + 4 + j], 0x88);
      a[8 * i + 4 + j] = _mm512_shuffle_i32x4(r[8 * i + j], r[8 * i + 4 + j], 0xdd);
    }
  for (int j = 0; j < 8; j++) {
    r[j] = _mm512_shuffle_i32x4(a[j], a[8 + j], 0x88);
    r[8 + j] = _mm512_shuffle_i32x4(a[j], a[8 + j], 0xdd);
  }
}
static Tab& tab(int m, double s) {
  static std::map<std::pair<int, double>, Tab*> c;
  Tab*& t = c[{m, s}];
  if (!t) t = new Tab(m, s);
  return *t;
}
// 16 lanes: k ~ table r, first look h (12 bits)
static inline I vk(Tab& T, Rng& R, I r, I h) {
  I ix = _mm512_or_si512(_mm512_slli_epi32(r, 12), h),
    k = _mm512_srai_epi32(_mm512_slli_epi32(_mm512_i32gather_epi32(ix, T.l8, 1), 24), 24);
  unsigned m = _mm512_cmpeq_epi32_mask(k, _mm512_set1_epi32(-128));
  if (__builtin_expect(m, 0)) {
    alignas(64) int a[16], b[16];
    _mm512_store_si512(a, ix);
    _mm512_store_si512(b, k);
    for (; m; m &= m - 1) {
      int i = __builtin_ctz(m);
      b[i] = T.slow(R, a[i] >> 12, a[i] & 4095);
    }
    k = _mm512_load_si512(b);
  }
  return k;
}
static const u64 PL[4] = {P0, P1, 0, P3};
static const double KA_ = 1. / 32;
static M mword(const u64* l) {
  M x(0, PR);
  for (int i = 3; i >= 0; i--) {
    mpf_mul_2exp(x.get_mpf_t(), x.get_mpf_t(), 64);
    x += M((unsigned long)l[i], PR);
  }
  return x;
}
struct EP {
  Tab *T, *T1;
  double a, pg2, lc, a1;
  M mp, mg2, ma;
  EP(double s) {
    T = &tab(16, s);
    a = M_PI / s / s;
    mp.set_prec(PR);
    mg2.set_prec(PR);
    ma.set_prec(PR);
    mp = mword(PL);
    mg2 = 1;
    mpf_mul_2exp(mg2.get_mpf_t(), mg2.get_mpf_t(), 512);
    mg2 = (mg2 - 1) / 255;
    ma = mpi() / (mk(s) * mk(s));
    pg2 = M(mp * mp / mg2).get_d();
    double s1 = s / sqrt(pg2) * sqrt(1 + KA_);
    T1 = &tab(1, s1);
    a1 = M_PI / s1 / s1;
    lc = 2.01 * a * (T1->X + 1) * sqrt(pg2) * (T->X / 15) / 4104;
  }
  // multiple of p: weight rho_s((a+tp)/|g|)
  inline int tt(Rng& R, const F& e, double& fr) {
    fr = (e.l[3] + e.l[2] * 0x1p-64) * 0x1p-62;
    int c = fr > .5;
    double dl = fr - c, A = a * pg2, bd = A * a1 / (A - a1) * dl * dl * 1.0001 + 1e-12;
    for (;;) {
      int y = T1->k(R, 0, R.h() & 4095);
      double E = A * (y + dl) * (y + dl) - a1 * y * y + bd;
      if (acc(R, R.h(), E, [&] {
            M T = mword(e.l) + mp * (y - c);
            return M(ma * T * T / mg2 - mpi() / (mk(T1->s) * mk(T1->s)) * y * y + mk(bd));
          }))
        return y - c;
    }
  }
  inline bool mid(Rng& R, const F& e, int t, double fr, i64 T4) {
    double E = a * ((double)T4 * T4 / 16843009. - pg2 * (t + fr) * (t + fr)) + lc;
    return acc(R, R.h(), E, [&] {
      M T = mword(e.l) + mp * t;
      return M(ma * (mk(T4) * mk(T4) / 16843009 - T * T / mg2) + mk(lc));
    });
  }
  inline void top(Rng& R, i64 Tn, int16_t* x) {
    static const double G[3] = {16843008, 65792, 256};
    for (int u = 0; u < 3; u++) {
      double g = G[u], c = Tn / (g + 1);
      int c0 = lrint(c);
      double dl = c - c0, ka = 1 / g, b = (1 + ka) * fabs(dl),
             bd = a * std::min(b * b * g, 2 * b * T->X) * 1.0001 + 1e-12;
      int r = (Tn - c0) & 15;
      for (;;) {
        int y = r + 16 * T->k(R, r, R.h() & 4095);
        double E = a * (ka * y - 2 * (1 + ka) * dl) * y + bd;
        if (acc(R, R.h(), E, [&] {
              M K = 1 / mk(g), d = mk(Tn) / (g + 1) - c0;
              return M(ma * (K * y - 2 * (1 + K) * d) * y + mk(bd));
            })) {
          x[u] = y + c0;
          Tn = (Tn - x[u]) >> 4;
          break;
        }
      }
    }
    x[3] = Tn;
  }
  // the same three steps on 64 rows: first attempt in vectors, undecided lanes continue on the same bits
  void tt64(Rng& R, const F* e, int st, int16_t* t, double* fr) {
    alignas(64) double E[64], bd[64];
    int y[64], c[64];
    uint16_t h[128];
    uint8_t no[64];
    memcpy(h, R.get(256), 256);
    for (int j = 0; j < 64; j++) {
      const F& q = e[(size_t)j * st];
      fr[j] = (q.l[3] + q.l[2] * 0x1p-64) * 0x1p-62;
      y[j] = T1->k(R, 0, h[64 + j] & 4095);
    }
    double A = a * pg2, k = A * a1 / (A - a1);
    for (int j = 0; j < 64; j++) {
      c[j] = fr[j] > .5;
      double dl = fr[j] - c[j];
      bd[j] = k * dl * dl * 1.0001 + 1e-12;
      E[j] = A * (y[j] + dl) * (y[j] + dl) - a1 * y[j] * y[j] + bd[j];
      no[j] = h[j] * 0x1p-16 > E[j] + 1e-9 ? 0 : 255;
      t[j] = y[j] - c[j];
    }
    for (u64 m = _mm512_movepi8_mask(_mm512_loadu_si512(no)); m; m &= m - 1) {
      int j = __builtin_ctzll(m);
      const F& q = e[(size_t)j * st];
      if (!acc(R, h[j], E[j], [&] {
            M T = mword(q.l) + mp * t[j];
            return M(ma * T * T / mg2 - mpi() / (mk(T1->s) * mk(T1->s)) * y[j] * y[j] + mk(bd[j]));
          }))
        t[j] = tt(R, q, fr[j]);
    }
  }
  u64 top64(Rng& R, BS& B, const F* e, int st, const int16_t* t, const double* fr, const int16_t* cy,
            int16_t (*x)[64]) {
    alignas(64) double E[64], bd[64], dl[64];
    alignas(64) int Tn[64], c0[64];
    alignas(64) int16_t r[64], y[64];
    uint16_t h[448];
    uint8_t no[64];
    memcpy(h, R.get(896), 896);
    u64 redo = 0;
    for (int j = 0; j < 64; j++) Tn[j] = (int)(e[(size_t)j * st].l[3] >> 48) + 16384 * t[j] + cy[j];
    for (int j = 0; j < 64; j++) {
      E[j] = a * ((double)Tn[j] * Tn[j] * (1 / 16843009.) - pg2 * (t[j] + fr[j]) * (t[j] + fr[j])) + lc;
      no[j] = h[384 + j] * 0x1p-16 > E[j] + 1e-9 ? 0 : 255;
    }
    for (u64 m = _mm512_movepi8_mask(_mm512_loadu_si512(no)); m; m &= m - 1) {
      int j = __builtin_ctzll(m);
      if (!acc(R, h[384 + j], E[j], [&] {
            M T = mword(e[(size_t)j * st].l) + mp * t[j];
            return M(ma * (mk(Tn[j]) * mk(Tn[j]) / 16843009 - T * T / mg2) + mk(lc));
          }))
        redo |= 1ULL << j;
    }
    static const double G[3] = {16843008, 65792, 256};
    for (int u = 0; u < 3; u++) {
      double g = G[u], ig = 1 / (g + 1), ka = 1 / g, X = T->X;
      const uint16_t* hh = h + 128 * u;
      for (int j = 0; j < 64; j++) {
        double c = Tn[j] * ig, q = nearbyint(c);
        c0[j] = q;
        dl[j] = c - q;
        double b = (1 + ka) * fabs(dl[j]);
        bd[j] = a * std::min(b * b * g, 2 * b * X) * 1.0001 + 1e-12;
        r[j] = (Tn[j] - c0[j]) & 15;
      }
      for (int v = 0; v < 64; v += 32) {
        I q = _mm512_load_si512(r + v);
        _mm512_store_si512(y + v,
                           _mm512_add_epi16(q, _mm512_slli_epi16(B.k(R, q, _mm512_loadu_si512(hh + 64 + v)), 4)));
      }
      for (int j = 0; j < 64; j++) {
        E[j] = a * (ka * y[j] - 2 * (1 + ka) * dl[j]) * y[j] + bd[j];
        no[j] = hh[j] * 0x1p-16 > E[j] + 1e-9 ? 0 : 255;
      }
      for (u64 m = _mm512_movepi8_mask(_mm512_loadu_si512(no)) & ~redo; m; m &= m - 1) {
        int j = __builtin_ctzll(m);
        unsigned w = hh[j];
        while (!acc(R, w, E[j], [&] {
          M K = 1 / mk(g), d = mk(Tn[j]) / (g + 1) - c0[j];
          return M(ma * (K * y[j] - 2 * (1 + K) * d) * y[j] + mk(bd[j]));
        })) {
          y[j] = r[j] + 16 * T->k(R, r[j], R.h() & 4095);
          E[j] = a * (ka * y[j] - 2 * (1 + ka) * dl[j]) * y[j] + bd[j];
          w = R.h();
        }
      }
      for (int j = 0; j < 64; j++) {
        x[u][j] = y[j] + c0[j];
        Tn[j] = (Tn[j] - x[u][j]) >> 4;
      }
    }
    for (int j = 0; j < 64; j++) x[3][j] = Tn[j];
    return redo;
  }
  void row(Rng& R, const F& e, int16_t* x) {
    for (;;) {
      double fr;
      int t = tt(R, e, fr), c = 0;
      for (int u = 0; u < 60; u++) {
        int v = (e.l[u >> 4] >> (4 * (u & 15)) & 15) + t * (int)(PL[u >> 4] >> (4 * (u & 15)) & 15) + c, r = v & 15,
            k = T->k(R, r, R.h() & 4095);
        x[u] = r + 16 * k;
        c = (v >> 4) - k;
      }
      i64 T4 = (i64)(e.l[3] >> 48) + 16384LL * t + c;
      if (mid(R, e, t, fr, T4)) {
        top(R, T4, x + 60);
        return;
      }
    }
  }
};
void sampE(Rng& R, const F* e, int st, double s, int16_t* col) {
  static std::map<double, EP*> c;
  EP*& q = c[s];
  if (!q) q = new EP(s);
  EP& P = *q;
  BS B(*P.T);
  const int V = 2;
  const I f = _mm512_set1_epi16(15);
  for (int i = 0; i < NR; i += 32 * V) {
    alignas(64) int16_t t[32 * V], cy[32 * V], w16[15][32 * V];
    double fr[32 * V];
    I x[V][64];
    const F* ee = e + (size_t)i * st;
    P.tt64(R, ee, st, t, fr);
    for (int j = 0; j < 32 * V; j++) {
      const int16_t* a = (const int16_t*)(ee + (size_t)j * st);
      for (int u = 0; u < 15; u++) w16[u][j] = a[u];
    }
    I c[V], w[V], tv[V];
    for (int v = 0; v < V; v++) {
      c[v] = _mm512_setzero_si512();
      tv[v] = _mm512_load_si512(t + 32 * v);
    }
    for (int u = 0; u < 60; u++) {
      int pd = PL[u >> 4] >> (4 * (u & 15)) & 15;
      I h[V];
      const unsigned char* rb = R.get(64 * V);
      for (int v = 0; v < V; v++) h[v] = _mm512_loadu_si512(rb + 64 * v);
#pragma GCC unroll 2
      for (int v = 0; v < V; v++) {
        if (!(u & 3)) w[v] = _mm512_load_si512(w16[u >> 2] + 32 * v);
        I y = _mm512_add_epi16(
            _mm512_add_epi16(_mm512_and_si512(w[v], f), _mm512_mullo_epi16(tv[v], _mm512_set1_epi16(pd))), c[v]);
        w[v] = _mm512_srli_epi16(w[v], 4);
        I r = _mm512_and_si512(y, f), k = B.k(R, r, h[v]);
        x[v][u] = _mm512_add_epi16(r, _mm512_slli_epi16(k, 4));
        c[v] = _mm512_sub_epi16(_mm512_srai_epi16(y, 4), k);
      }
    }
    for (int v = 0; v < V; v++) _mm512_store_si512(cy + 32 * v, c[v]);
    u64 redo = P.top64(R, B, ee, st, t, fr, cy, w16);
    for (int v = 0; v < V; v++) {
      for (int u = 60; u < 64; u++) x[v][u] = _mm512_load_si512(w16[u - 60] + 32 * v);
      for (int h = 0; h < 2; h++)
        for (int o = 0; o < 2; o++) {
          I r[16];
          for (int j = 0; j < 16; j++)
            r[j] = o ? _mm512_unpackhi_epi16(x[v][32 * h + 2 * j], x[v][32 * h + 2 * j + 1])
                     : _mm512_unpacklo_epi16(x[v][32 * h + 2 * j], x[v][32 * h + 2 * j + 1]);
          t16(r);
          for (int j = 0; j < 16; j++)
            _mm512_storeu_si512(col + 64 * (i + 32 * v + 8 * (j >> 2) + 4 * o + (j & 3)) + 32 * h, r[j]);
        }
    }
    for (; redo; redo &= redo - 1) {
      int j = __builtin_ctzll(redo);
      P.row(R, ee[(size_t)j * st], col + 64 * (i + j));
    }
  }
}
void sampZ(Rng& R, const int32_t* z, double s, int16_t* const* col) {
  Tab& T = tab(16, s);
  BS B(T);
  double a = M_PI / s / s;
  const int V = 2;
  const I f = _mm512_set1_epi16(15), av = _mm512_set1_epi16(int(a * 65536) + 1);
  if (a * 65536 > 15) abort();
  for (int i = 0; i < NC; i += 32 * V) {
    alignas(64) uint16_t rb[192 * V];
    memcpy(rb, R.get(384 * V), 384 * V);
    I c[V], w[V], g[V];
    for (int v = 0; v < V; v++) {
      I x = _mm512_loadu_si512(z + i + 32 * v), y = _mm512_loadu_si512(z + i + 32 * v + 16);
      w[v] = _mm512_inserti64x4(_mm512_castsi256_si512(_mm512_cvtepi32_epi16(x)), _mm512_cvtepi32_epi16(y), 1);
      g[v] = _mm512_inserti64x4(_mm512_castsi256_si512(_mm512_cvtepi32_epi16(_mm512_srai_epi32(x, 16))),
                                _mm512_cvtepi32_epi16(_mm512_srai_epi32(y, 16)), 1);
      c[v] = _mm512_setzero_si512();
    }
    for (int u = 0; u < 5; u++)
#pragma GCC unroll 2
      for (int v = 0; v < V; v++) {
        I y = _mm512_add_epi16(u < 4 ? _mm512_and_si512(w[v], f) : g[v], c[v]), r = _mm512_and_si512(y, f),
          k = B.k(R, r, _mm512_load_si512(rb + 192 * v + 32 * u));
        w[v] = _mm512_srli_epi16(w[v], 4);
        _mm512_storeu_si512(col[u] + i + 32 * v, _mm512_add_epi16(r, _mm512_slli_epi16(k, 4)));
        c[v] = _mm512_sub_epi16(_mm512_srai_epi16(y, 4), k);
      }
    for (int v = 0; v < V; v++) {
      _mm512_storeu_si512(col[5] + i + 32 * v, c[v]);
      unsigned m = _mm512_cmplt_epu16_mask(_mm512_load_si512(rb + 192 * v + 160),
                                           _mm512_mullo_epi16(_mm512_mullo_epi16(c[v], c[v]), av)) |
                   _mm512_cmpgt_epi16_mask(_mm512_abs_epi16(c[v]), _mm512_set1_epi16(63));
      for (; m; m &= m - 1) {
        int j = __builtin_ctz(m), q = i + 32 * v + j, y = col[5][q];
        unsigned hh = rb[192 * v + 160 + j];
        while (!acc(R, hh, a * y * y, [&] { return M(mpi() / (mk(s) * mk(s)) * y * y); })) {
          y = z[q];
          for (int u = 0; u < 5; u++) {
            int r = y & 15, k = T.k(R, r, R.h() & 4095);
            col[u][q] = r + 16 * k;
            y = (y >> 4) - k;
          }
          col[5][q] = y;
          hh = R.h();
        }
      }
    }
  }
}
void sampG(Rng& R, double s, int16_t* c, int n) {
  const I f = _mm512_set1_epi32(15), hm = _mm512_set1_epi32(4095);
  int i = 0;
  if (s < 100) {
    Tab& T = tab(1, s);
    if (T.K <= 120)
      for (; i + 32 <= n; i += 32) {
        I h = _mm512_loadu_si512(R.get(64)), z = _mm512_setzero_si512(), a = vk(T, R, z, _mm512_and_si512(h, hm)),
          b = vk(T, R, z, _mm512_and_si512(_mm512_srli_epi32(h, 16), hm));
        _mm512_storeu_si512(c + i, _mm512_mask_blend_epi16(0xAAAAAAAA, a, _mm512_slli_epi32(b, 16)));
      }
    for (; i < n; i++) c[i] = T.k(R, 0, R.h() & 4095);
    return;
  }
  if (s < 320) {
    Tab& T = tab(16, s);
    for (; i < n; i++) {
      unsigned h = R.h();
      c[i] = (h >> 12) + 16 * T.k(R, h >> 12, h & 4095);
    }
    return;
  }
  if (s > 6500 && s < 10000 && n % 32 == 0) {
    double s1 = s / sqrt(4161.);
    BS B(tab(16, s1));
    const I g = _mm512_set1_epi16(15), L = _mm512_set1_epi32(mk_L),
            w1 = _mm512_set1_epi32(64 << 16 | 1);  // x1+8x2+64x3; the law is D_{Z,s1*sqrt(4161)}, s1 the double
    for (; i < n; i += 32) {
      const unsigned char* p = R.get(256);
      I r = _mm512_loadu_si512(p),
        h[3] = {_mm512_loadu_si512(p + 64), _mm512_loadu_si512(p + 128), _mm512_loadu_si512(p + 192)}, x[3];
      for (int j = 0; j < 3; j++) {
        I q = _mm512_and_si512(r, g);
        r = _mm512_srli_epi16(r, 4);
        x[j] = _mm512_add_epi16(q, _mm512_slli_epi16(B.k(R, q, h[j]), 4));
      }
      I a = _mm512_add_epi16(x[0], _mm512_slli_epi16(x[1], 3)),
        y[2] = {_mm512_madd_epi16(_mm512_unpacklo_epi16(a, x[2]), w1),
                _mm512_madd_epi16(_mm512_unpackhi_epi16(a, x[2]), w1)};
      for (auto& v : y) {
        unsigned m = _mm512_cmpgt_epi32_mask(_mm512_abs_epi32(v), L);
        if (m) {
          alignas(64) int t[16];
          _mm512_store_si512(t, v);
          for (int l = 0; l < 16; l++)
            if (m >> l & 1)
              mk_ov.push_back({c + i + 8 * (l / 4) + 4 * (&v - y) + l % 4, t[l] - (t[l] > 0 ? mk_L : -mk_L)});
          v = _mm512_max_epi32(_mm512_min_epi32(v, L), _mm512_sub_epi32(_mm512_setzero_si512(), L));
        }
      }
      _mm512_storeu_si512(c + i, _mm512_packs_epi32(y[0], y[1]));
    }
    return;
  }
  int K = sqrt(s / 8.);
  double s1 = s / sqrt(1. + K * K);
  if (s1 < 100 || s1 > 320) abort();
  Tab& T = tab(16, s1);  // x1+K x2; the law is D_{Z,s1*sqrt(1+K^2)}, s1 the double
  for (; i < n; i += 16) {
    I h = _mm512_loadu_si512(R.get(64)), r0 = _mm512_and_si512(_mm512_srli_epi32(h, 12), f),
      r1 = _mm512_srli_epi32(h, 28), a = vk(T, R, r0, _mm512_and_si512(h, hm)),
      b = vk(T, R, r1, _mm512_and_si512(_mm512_srli_epi32(h, 16), hm));
    I x = _mm512_add_epi32(_mm512_add_epi32(r0, _mm512_slli_epi32(a, 4)),
                           _mm512_mullo_epi32(_mm512_add_epi32(r1, _mm512_slli_epi32(b, 4)), _mm512_set1_epi32(K)));
    x = _mm512_max_epi32(_mm512_min_epi32(x, _mm512_set1_epi32(32639)), _mm512_set1_epi32(-32639));
    _mm512_mask_cvtepi32_storeu_epi16(c + i, n - i < 16 ? (1 << (n - i)) - 1 : 65535, x);
  }
}
bool digits(const int16_t* z, int8_t* a, int8_t* b, u64& nu);
static int8_t* sb;
static const int CH = 12;
static void split(const int16_t* const* c, int n, Col* o) {
  if (!sb) sb = al<int8_t>((size_t)2 * CH * NC);
  u64 nu;
  for (int j = 0; j < n; j++) {
    digits(c[j], sb + (size_t)j * NC, sb + (size_t)(n + j) * NC, nu);
    o[j] = sb + (size_t)j * NC;
    o[n + j] = sb + (size_t)(n + j) * NC;
  }
}
void commit16s(const int16_t* const* c, int k, F* U) {
  static F u[2 * CH * 256];
  for (int j = 0; j < k; j += CH) {
    int n = std::min(CH, k - j);
    Col o[2 * CH];
    split(c + j, n, o);
    commit(o, 2 * n, u);
    vaxpy(U + 256 * j, u, u + 256 * n, fu(256), 256 * n);
  }
}
void evalV16(const int16_t* const* c, int k, const F* w, F* V) {
  static F u[2 * CH * 64];
  for (int j = 0; j < k; j += CH) {
    int n = std::min(CH, k - j);
    Col o[2 * CH];
    split(c + j, n, o);
    evalV(o, 2 * n, w, u);
    vaxpy(V + 64 * j, u, u + 64 * n, fu(256), 64 * n);
  }
}
static double CS[64][64];  // CS[u][e], CS[u][32+e] = cos, sin of pi u(2e+1)/64
static void cs() {
  if (CS[0][0] == 0)
    for (int u = 0; u < 64; u++)
      for (int e = 0; e < 32; e++) {
        CS[u][e] = cos(M_PI * u * (2 * e + 1) / 64);
        CS[u][32 + e] = sin(M_PI * u * (2 * e + 1) / 64);
      }
}
double opn2(const int8_t* c, const int* id, int n, const double* wt) {
  cs();
  double s[32] = {0}, a[64] = {0};
  for (int j = 0; j < n; j++) {
    if (!wt) memset(a, 0, 512);
    for (int u = 0; u < 64; u++) {
      double x = c[64 * id[j] + u] * (wt ? wt[j] : 1);
      for (int e = 0; e < 64; e++) a[e] += x * CS[u][e];
    }
    if (!wt || j == n - 1)
      for (int e = 0; e < 32; e++) s[e] += a[e] * a[e] + a[32 + e] * a[32 + e];
  }
  double m = 0;
  for (double x : s) m = std::max(m, x);
  return m;
}
// upper bound on the top eigenvalue: (tr G^(2^q))^(1/2^q), q=8: within k^(1/256) < 1.4%
double toplam(const double* re, const double* im, int k, double cut = 0) {
  static double a[2][32 * 32], b[2][32 * 32];
  double lg = 0, t = 0;
  for (int i = 0; i < k; i++) t += re[i * k + i];
  if (t <= 0) return 0;
  memset(a, 0, sizeof a);
  memset(b, 0, sizeof b);
  for (int i = 0; i < k; i++)
    for (int j = 0; j < k; j++) {
      a[0][i * 32 + j] = re[i * k + j] / t;
      b[0][i * 32 + j] = im[i * k + j] / t;
    }
  lg = log(t);
  int kk = (k + 7) & ~7;
  for (int q = 0; q < 8; q++) {
    double *x = a[q & 1], *y = b[q & 1], *X = a[~q & 1], *Y = b[~q & 1], f = 0;
    for (int i = 0; i < k; i++)
      for (int j = 0; j < kk; j++) f += x[i * 32 + j] * x[i * 32 + j] + y[i * 32 + j] * y[i * 32 + j];
    lg += log(f) / (2 << q);
    if (q == 7 || exp(lg) <= cut) break;
    f = 1 / f;
    for (int i = 0; i < k; i++)
      for (int j = 0; j < kk; j += 8) {
        D r = _mm512_setzero_pd(), m = r, r2 = r, m2 = r;
        for (int l = 0; l < k; l++) {
          D p = _mm512_set1_pd(x[i * 32 + l]), s = _mm512_set1_pd(y[i * 32 + l]), u = _mm512_loadu_pd(x + l * 32 + j),
            v = _mm512_loadu_pd(y + l * 32 + j);
          r = _mm512_fmadd_pd(p, u, r);
          r2 = _mm512_fmadd_pd(s, v, r2);
          m = _mm512_fmadd_pd(p, v, m);
          m2 = _mm512_fmadd_pd(s, u, m2);
        }
        _mm512_storeu_pd(X + i * 32 + j, (r - r2) * f);
        _mm512_storeu_pd(Y + i * 32 + j, (m + m2) * f);
      }
  }
  return exp(lg);
}
void commitraw(const Col* c, int k, F* U, double* e, u64 w);
void gram32(const Col* c, int k, double* re, double* im);
static int8_t* sb2;
static u64 NU[36];
static void split2(const int16_t* const* c, int n, Col* o) {
  if (!sb2) sb2 = al<int8_t>((size_t)72 * NC);
  if (n > 34) abort();
  for (int j = 0; j < n; j++) {
    o[j] = sb2 + (size_t)j * NC;
    o[n + j] = sb2 + (size_t)(n + j) * NC;
    digits(c[j], (int8_t*)o[j], (int8_t*)o[n + j], NU[j]);
  }
}
// one key sweep; wide columns go in as two byte columns; every handle is checked exactly under phi
void commitM(const Col* c8, int k8, F* U8, const int16_t* const* c, int k, F* U) {
  static F u[42 * 256];
  Col o[120], d[42];
  split2(c, k, o);
  int n = k8 + k, wi[42];
  double e[42];
  F y[120], c2 = fu(256);
  u64 w = 0;
  if (n > 42) abort();
  for (int j = 0; j < k8; j++) d[j] = o[2 * k + j] = c8[j];
  for (int j = 0; j < k; j++)
    if (NU[j] > 8000ULL * NC && n < 42) {
      d[k8 + j] = o[j];
      wi[n] = k8 + j;
      d[n++] = o[k + j];
    } else {
      d[k8 + j] = (Col)c[j];
      w |= 1ULL << (k8 + j);
    }
  commitraw(d, n, u, e, w);
  for (int j = k8 + k; j < n; j++) vaxpy(u + 256 * wi[j], u + 256 * wi[j], u + 256 * j, c2, 256);
  memcpy(U8, u, 8192 * k8);
  memcpy(U, u + 256 * k8, 8192 * k);
  chkcols(o, 2 * k + k8, y);
  bool s = commit_defer;
  commit_defer = 0;
  for (int j = 0; j < k8 + k; j++) {
    int i = j - k8;
    if ((i < 0 ? y[2 * k + j] : y[i] + c2 * y[k + i]) != chkU(u + 256 * j)) {
      commit_redone++;
      if (i < 0) commit(c8 + j, 1, U8 + 256 * j);
      else commit16s(c + i, 1, U + 256 * i);
    } else if (e[j] > commit_maxerr) commit_maxerr = e[j];
  }
  commit_defer = s;
}
void commit16(const int16_t* const* c, int k, F* U) { commitM(0, 0, 0, c, k, U); }
void fold16(const int16_t* const* c, int k, const int8_t* ch, int32_t* z) {
  static int16_t* m = al<int16_t>(36 * 4096);
  for (int j = 0; j < k; j++)
    for (int u = 0; u < 64; u++)
      for (int o = 0; o < 64; o++)
        m[((j * 32 + u / 2) * 64 + o) * 2 + (u & 1)] = o >= u ? ch[64 * j + o - u] : -ch[64 * j + o - u + 64];
  for (int j0 = 0; j0 < k; j0 += 3)
    for (int i = 0; i < NR; i += 4) {
      I x[16];
      for (int e = 0; e < 16; e++) x[e] = _mm512_loadu_si512(z + 64 * i + 16 * e);
      for (int j = j0; j < k && j < j0 + 3; j++) {
        const int32_t* s = (const int32_t*)(c[j] + 64 * i);
        for (int g = 0; g < 32; g++) {
          I q[4];
          for (int v = 0; v < 4; v++) q[v] = _mm512_load_si512(m + ((j * 32 + g) * 4 + v) * 32);
#pragma GCC unroll 4
          for (int r = 0; r < 4; r++) {
            I b = _mm512_set1_epi32(s[32 * r + g]);
#pragma GCC unroll 4
            for (int v = 0; v < 4; v++) x[4 * r + v] = _mm512_dpwssd_epi32(x[4 * r + v], b, q[v]);
          }
        }
      }
      for (int e = 0; e < 16; e++) _mm512_storeu_si512(z + 64 * i + 16 * e, x[e]);
    }
}
double corr64(const int16_t* y, const int32_t* z, i64* ryz, i64* rzz);
static void cor(const int16_t* y, const int32_t* z, i64* a, i64* b) {
  double e = corr64(y, z, a, b);
  if (e > .2) {
    memset(a, 0, 512);
    memset(b, 0, 512);
    for (int i = 0; i < NC; i += 64)
      for (int s = 0; s < 64; s++)
        for (int u = 0; u < 64; u++) {
          i64 x = u >= s ? z[i + u - s] : -z[i + u - s + 64];
          a[s] += y[i + u] * x;
          b[s] += z[i + u] * x;
        }
  }
}
bool keepx(Rng& R, const int16_t* y, const int32_t* z, const i64* cg, i64 G2, double s0, double lnM, double* o) {
  i64 a[64], b[64];
  cor(y, z, a, b);
  __int128 p = mk_padd, q = 0;
  for (int i = 0; i < 64; i++) {
    p += (__int128)cg[i] * a[i];
    for (int j = 0; j < 64; j++) q += (__int128)(cg[i] * cg[j]) * b[abs(i - j)];
  }
  double s1 = s0 / sqrt(4161.), x = (double)p / G2, w = (double)q / G2 / G2,
         E = M_PI * (2 * x + w) / (4161 * s1 * s1) + lnM;
  if (o) {
    o[0] = x;
    o[1] = w;
    o[2] = E;
  }
  if (E < -1e-9) return 1;
  auto m = [](__int128 v) {
    M h((long)(v >> 60), PR);
    mpf_mul_2exp(h.get_mpf_t(), h.get_mpf_t(), 60);
    return M(h + M((long)(v & ((1LL << 60) - 1)), PR));
  };
  return acc(R, R.h(), E, [&] {
    M g((long)G2, PR);
    return M(mpi() * (2 * m(p) / g + m(q) / g / g) / (4161 * mk(s1) * mk(s1)) + mk(lnM));
  });
}
