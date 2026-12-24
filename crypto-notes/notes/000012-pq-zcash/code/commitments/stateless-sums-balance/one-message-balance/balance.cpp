// One-message balance among k parties, with an ideal edge and an ideal early proof.
// Usage: balance test|time [0|1]   (0 smaller set, 1 larger set; default both)
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef int64_t I;
typedef uint64_t U;
typedef __int128 J;
typedef unsigned __int128 V;
const int d = 256;
typedef array<I, d> Poly;
typedef vector<Poly> Vec;
typedef array<uint8_t, 32> Dig;

// Rotation offsets and round constants of Keccak-f[1600], by Algorithms 2, 5 and 6 of FIPS 202.
// Lane (x, y) is at x + 5y.
struct KeccakConstants {
  int offset[25] = {};
  U round[24] = {};

  constexpr KeccakConstants() {
    for (int t = 0, x = 1, y = 0; t < 24; t++) {
      offset[x + 5 * y] = (t + 1) * (t + 2) / 2 % 64;
      int n = (2 * x + 3 * y) % 5;
      x = y;
      y = n;
    }
    for (int t = 0, r = 1; t < 7 * 24; t++) {
      round[t / 7] |= U(r & 1) << ((1 << t % 7) - 1);
      r <<= 1;
      if (r & 0x100) r ^= 0x171;
    }
  }
};

constexpr KeccakConstants KECCAK;

// SHAKE256 serves as digest, PRF and oracle, with one tag per role.
struct Shake {
  U s[25] = {};
  int p = 0;

  void f() {
    for (U constant : KECCAK.round) {
      U parity[5] = {}, moved[25];
      auto rotate = [](U a, int n) { return a << n | a >> (-n & 63); };
#pragma GCC unroll 25
      for (int i = 0; i < 25; i++) parity[i % 5] ^= s[i];
#pragma GCC unroll 25
      for (int i = 0; i < 25; i++) {
        int x = i % 5, y = i / 5; // theta, rho, pi
        moved[y + 5 * ((2 * x + 3 * y) % 5)] =
            rotate(s[i] ^ (parity[(x + 4) % 5] ^ rotate(parity[(x + 1) % 5], 1)), KECCAK.offset[i]);
      }
#pragma GCC unroll 25
      for (int i = 0; i < 25; i++) {
        int x = i % 5, row = i - x; // chi
        s[i] = moved[i] ^ (~moved[row + (x + 1) % 5] & moved[row + (x + 2) % 5]);
      }
      s[0] ^= constant; // iota
    }
  }

  Shake& put(const void* b, size_t n) {
    auto* x = (const uint8_t*)b;
    auto* o = (uint8_t*)s;
    while (n) {
      size_t m = min(n, (size_t)(136 - p));
      for (size_t i = 0; i < m; i++) o[p + i] ^= x[i];
      p += m;
      x += m;
      n -= m;
      if (p == 136) f(), p = 0;
    }
    return *this;
  }

  Shake() {}

  explicit Shake(const char* tag) {
    uint8_t n = strlen(tag);
    put(&n, 1);
    put(tag, n);
  }

  Shake& num(I x) { return put(&x, 8); }

  Shake& real(double x) { return put(&x, 8); }

  Shake& dig(const Dig& x) { return put(x.data(), 32); }

  Shake& vec(const Vec& v) {
    int32_t b[d];
    for (auto& q : v) {
      for (int i = 0; i < d; i++) b[i] = q[i];
      put(b, 4 * d);
    }
    return *this;
  }

  void close() {
    auto* o = (uint8_t*)s;
    o[p] ^= 0x1f;
    o[135] ^= 0x80;
    p = 136;
  }

  unsigned next16() {
    if (p == 136) f(), p = 0;
    uint16_t r;
    memcpy(&r, (uint8_t*)s + p, 2);
    p += 2;
    return r;
  }

  Dig out() const {
    Shake t = *this;
    auto* o = (uint8_t*)t.s;
    o[t.p] ^= 0x1f;
    o[135] ^= 0x80;
    t.f();
    Dig r;
    memcpy(r.data(), o, 32);
    return r;
  }
};

// ChaCha20 expands a 32-byte value into coins, eight blocks at a time.
struct Coins {
  uint32_t k[8], n = 0;
  alignas(32) uint32_t b[16][8];
  int p = 64;

  explicit Coins(const Dig& key) { memcpy(k, key.data(), 32); }

  void fill() {
    typedef uint32_t W __attribute__((vector_size(32)));
    static const uint32_t c[4] = {0x61707865, 0x3320646e, 0x79622d32, 0x6b206574};
    W s[16], x[16], z = {};
    for (int i = 0; i < 16; i++) s[i] = z + (i < 4 ? c[i] : i < 12 ? k[i - 4] : 0);
    s[12] = W{0, 1, 2, 3, 4, 5, 6, 7} + n;
    n += 8;
    memcpy(x, s, sizeof s);
#define RL(a, r) a = a << r | a >> (32 - r)
#define QR(A, B, C, D)                                                                                                 \
  x[A] += x[B], x[D] ^= x[A], RL(x[D], 16), x[C] += x[D], x[B] ^= x[C], RL(x[B], 12), x[A] += x[B], x[D] ^= x[A],      \
      RL(x[D], 8), x[C] += x[D], x[B] ^= x[C], RL(x[B], 7);
    for (int i = 0; i < 10; i++) {
      QR(0, 4, 8, 12)
      QR(1, 5, 9, 13) QR(2, 6, 10, 14) QR(3, 7, 11, 15) QR(0, 5, 10, 15) QR(1, 6, 11, 12) QR(2, 7, 8, 13)
          QR(3, 4, 9, 14)
    }
    for (int i = 0; i < 16; i++) x[i] += s[i];
    memcpy(b, x, sizeof b);
    p = 0;
  }

  U u() {
    if (p == 64) fill();
    U r;
    memcpy(&r, (char*)b + 8 * p++, 8);
    return r;
  }

  double f() { return (u() >> 11) * 0x1p-53; }

  U below(U m) {
    U a = ~0ULL >> __builtin_clzll(m), r;
    do r = u() & a;
    while (r >= m);
    return r;
  }

  Dig dig() {
    Dig r;
    for (int i = 0; i < 4; i++) {
      U x = u();
      memcpy(r.data() + 8 * i, &x, 8);
    }
    return r;
  }
};

// Discrete Gaussian in double precision: x = h*step + j with h from a table, j uniform, then rejection.
struct Gauss {
  double s = 0, a = 0;
  I step = 1;
  vector<double> cdf;
  vector<int> guide;

  Gauss() {}

  explicit Gauss(double sd) : s(sd), a(1 / (2 * sd * sd)), step(max<I>(1, sd / 16)) {
    long double t = 0, s0 = sd / step;
    vector<long double> w;
    for (int h = 0; h < 10 * s0 + 2; h++) w.push_back(t += expl(-h * h / (2 * s0 * s0)));
    for (auto x : w) cdf.push_back(x / t);
    cdf.back() = 2;
    for (int i = 0, h = 0; i < 1024; i++) {
      while (cdf[h] <= i / 1024.0) h++;
      guide.push_back(h);
    }
  }

  int half(Coins& c) const {
    double u = c.f();
    int h = guide[int(u * 1024)];
    while (cdf[h] <= u) h++;
    return h;
  }

  I operator()(Coins& c) const {
    for (;;) {
      I h = half(c) * step, j = 0;
      U r = c.u();
      if (step > 1) {
        j = (V)(r | 1) * step >> 64;
        double e = j * (2.0 * h + j) * a, u = c.f();
        if (u >= 1 - e && u >= exp(-e)) continue;
      }
      if (h + j == 0 && (r & 1)) continue;
      return r & 1 ? -(h + j) : h + j;
    }
  }

  // Width sd at most s, any centre; needs step = 1.
  I at(Coins& c, double sd, double m) const {
    double fl = floor(m), r = m - fl;
    for (;;) {
      I h = half(c), b = c.u() & 1, z = b ? h + 1 : -h;
      if (c.f() < exp(h * h * a - (z - r) * (z - r) / (2 * sd * sd))) return z + (I)fl;
    }
  }

  Poly poly(Coins& c) const {
    Poly p;
    for (auto& x : p) x = (*this)(c);
    return p;
  }

  Vec vec(Coins& c, int n) const {
    Vec v(n);
    for (auto& p : v) p = poly(c);
    return v;
  }
};

// Products are taken over Z by a transform modulo the prime P = 2^61 - 6655; all sums stay below 2^60.
const U P = (1ULL << 61) - 6655;
U Pinv, rt[d], irt[d], fin;

inline U red(V t) {
  U m = (U)t * Pinv;
  U r = (t + (V)m * P) >> 64;
  if (r >= 2 * P) r -= 2 * P;
  return r >= P ? r - P : r;
}

inline U mm(U a, U b) {
  V t = (V)a * b;
  U m = (U)t * Pinv;
  U r = (t + (V)m * P) >> 64;
  return r >= P ? r - P : r;
}

U pw(U a, U e) {
  U r = 1;
  for (; e; e >>= 1, a = (V)a * a % P)
    if (e & 1) r = (V)r * a % P;
  return r;
}

complex<double> zeta[2 * d];

void init() {
  U x = 1;
  for (int i = 0; i < 6; i++) x *= 2 - P * x;
  Pinv = -x;
  U w = 0, R = ((V)1 << 64) % P;
  for (U g = 2;; g++) {
    w = pw(g, (P - 1) / (2 * d));
    if (pw(w, d) == P - 1) break;
  }
  for (int i = 0; i < d; i++) {
    int b = 0;
    for (int j = 0; j < 8; j++) b |= (i >> j & 1) << (7 - j);
    rt[i] = (V)pw(w, b) * R % P;
    irt[i] = (V)pw(w, 2 * d - b) * R % P;
  }
  fin = (V)((V)pw(d, P - 2) * R % P) * R % P;
  for (int i = 0; i < 2 * d; i++) zeta[i] = polar(1.0, M_PI * i / d);
}

typedef array<U, d> Hat;

Hat ntt(const Poly& p) {
  Hat a;
  for (int i = 0; i < d; i++) a[i] = p[i] < 0 ? p[i] + P : p[i];
  for (int l = d / 2, k = 1; l; l >>= 1)
    for (int s = 0; s < d; s += 2 * l) {
      U w = rt[k++];
      for (int j = s; j < s + l; j++) {
        U t = mm(w, a[j + l]), u = a[j];
        a[j] = u + t >= P ? u + t - P : u + t;
        a[j + l] = u >= t ? u - t : u + P - t;
      }
    }
  return a;
}

Poly intt(Hat a) {
  for (int l = 1; l < d; l <<= 1)
    for (int s = 0; s < d; s += 2 * l) {
      U w = irt[d / (2 * l) + s / (2 * l)];
      for (int j = s; j < s + l; j++) {
        U u = a[j], t = a[j + l];
        a[j] = u + t >= P ? u + t - P : u + t;
        a[j + l] = mm(w, u >= t ? u - t : u + P - t);
      }
    }
  Poly p;
  for (int i = 0; i < d; i++) {
    U x = mm(a[i], fin);
    p[i] = x > P / 2 ? (I)x - (I)P : (I)x;
  }
  return p;
}

inline I md(I x, I q) {
  x %= q;
  return x < 0 ? x + q : x;
}

inline I ctr(I x, I q) {
  x = md(x, q);
  return x > q / 2 ? x - q : x;
}

// Uniform [b|A]; the column 2^13 b lets the first argument be split into two short parts.
struct Mat {
  I q;
  int m, l;
  vector<vector<Hat>> a;

  void gen(I q_, int m_, int l_, Coins c) {
    q = q_;
    m = m_;
    l = l_;
    a.assign(m, {});
    for (auto& row : a)
      for (int j = 0; j <= l; j++) {
        Poly p;
        for (auto& x : p) x = ctr(c.below(q), q);
        row.push_back(ntt(p));
        if (!j) {
          for (auto& x : p) x = ctr(x * 8192, q);
          row.push_back(ntt(p));
        }
      }
  }

  Vec mul(const Poly& u, const Vec& s) const {
    vector<Hat> h;
    Poly lo, hi;
    for (int i = 0; i < d; i++) hi[i] = (u[i] + 4096) >> 13, lo[i] = u[i] - hi[i] * 8192;
    h.push_back(ntt(lo));
    h.push_back(ntt(hi));
    for (int j = 0; j < l; j++) h.push_back(ntt(s[j]));
    Vec o(m);
    for (int r = 0; r < m; r++) {
      Hat t;
      for (int i = 0; i < d; i++) {
        V x = 0;
        for (int j = 0; j < l + 2; j++) x += (V)a[r][j][i] * h[j][i];
        t[i] = red(x);
      }
      o[r] = intt(t);
      for (auto& x : o[r]) x = md(x, q);
    }
    return o;
  }
};

Poly operator+(Poly a, const Poly& b) {
  for (int i = 0; i < d; i++) a[i] += b[i];
  return a;
}

Poly operator-(Poly a, const Poly& b) {
  for (int i = 0; i < d; i++) a[i] -= b[i];
  return a;
}

typedef vector<pair<int, int>> Chal;

Poly operator*(const Chal& c, const Poly& a) {
  Poly o{};
  for (auto [p, s] : c) {
    for (int i = 0; i < d - p; i++) o[i + p] += s * a[i];
    for (int i = d - p; i < d; i++) o[i + p - d] -= s * a[i];
  }
  return o;
}

V sq(const Poly& a) {
  V s = 0;
  for (I x : a) s += (J)x * x;
  return s;
}

V sq(const Vec& a) {
  V s = 0;
  for (auto& p : a) s += sq(p);
  return s;
}

double dot(const Poly& a, const Poly& b) {
  J s = 0;
  for (int i = 0; i < d; i++) s += (J)a[i] * b[i];
  return s;
}

Vec roundTo(Vec v, I D) {
  for (auto& p : v)
    for (auto& x : p) x = (2 * x + D) / (2 * D);
  return v;
}

// A nonnegative fraction in lowest terms. The squares of the widths are fractions, and all stay far below 2^127.
struct Frac {
  J n, m;

  Frac(J n_, J m_ = 1) : n(n_), m(m_) {
    for (J r; m_; n_ = m_, m_ = r) r = n_ % m_;
    n /= n_;
    m /= n_;
  }

  Frac operator+(Frac o) const { return {n * o.m + o.n * m, m * o.m}; }

  Frac operator*(Frac o) const { return {n * o.n, m * o.m}; }

  Frac operator/(Frac o) const { return {n * o.m, m * o.n}; }
};

// The square of a constant with at most two decimals.
Frac square(double x) {
  Frac y(llround(100 * x), 100);
  return y * y;
}

// A bound on the mean square over n ring elements, as an integer bound on the squared norm.
struct Bound {
  V b = 0;

  Bound() {}

  Bound(Frac r2, int n) : b(r2.n * n * d / r2.m) {}

  bool range(const Poly& p) const {
    for (I x : p)
      if ((V)((J)x * x) > b) return false;
    return true;
  }

  bool ok(const Poly& p) const { return range(p) && sq(p) <= b; }

  bool ok(const Vec& v) const {
    for (auto& p : v)
      if (!range(p)) return false;
    return sq(v) <= b;
  }
};

// Signed integer of 1,280 bits, for shares before reduction modulo g.
struct Big {
  uint32_t w[40] = {};

  bool neg() const { return w[39] >> 31; }

  void add(const Big& o, bool sub) {
    U c = sub;
    for (int i = 0; i < 40; i++) {
      c += (U)w[i] + (sub ? ~o.w[i] : o.w[i]);
      w[i] = c;
      c >>= 32;
    }
  }

  static Big of(J x) {
    Big b;
    for (int i = 0; i < 40; i++) b.w[i] = i < 4 ? (uint32_t)(x >> 32 * i) : x < 0 ? ~0u : 0;
    return b;
  }

  bool small() const {
    uint32_t e = neg() ? ~0u : 0;
    for (int i = 1; i < 40; i++)
      if (w[i] != e) return false;
    return (w[0] >> 31) == (e & 1);
  }

  // Returns t = round(x / g) for odd g and leaves the centred remainder.
  Big split(int g) {
    bool n = neg();
    Big t;
    if (n)
      t.add(*this, true);
    else
      t = *this;
    U r = 0;
    for (int i = 39; i >= 0; i--) {
      r = r << 32 | t.w[i];
      t.w[i] = r / g;
      r %= g;
    }
    I e = r;
    if (2 * e > g) e -= g, t.add(of(1), false);
    if (n) {
      Big z;
      z.add(t, true);
      t = z;
      e = -e;
    }
    *this = of(e);
    return t;
  }
};

struct Stats {
  long tries = 0, calls = 0, cand = 0, flat = 0, answers = 0, lifts = 0, draws = 0;
} st;

struct Par {
  const char* name;
  int g0, ga, tc, l1, m1, l2, m2, nu, K, pw, p1, p2, bf;
  I q1, q2;
  double eta, eta1, Gam, al, t, Tf, lgdT;
  double tx, t1, T, sg, M, gf, gk, gx, so, T1sq, gz[d / 2];
  I D1, D2;
  Mat A, B;
  Dig pps, pp;
  Chal g;
  Gauss G1, Gt1, Gf, Gs, Gk, Gx, Go, Gc;
  vector<double> L, Dg;
  Bound bf_, br, be, bk, bx, bw, bo, bp, bX, bS, bY;

  void setup() {
    g = {{0, g0}, {1, -1}, {ga, 1}};
    double ng = sqrt(g0 * g0 + 2.0), T0 = 1.15 * sqrt(tc * (l1 + m1) * (double)d), r2 = sqrt(2.0);
    tx = r2 * eta1 * ng;
    t1 = sqrt(12.0) * eta;
    T = sqrt(Tf) * T0;
    sg = al * T;
    M = exp(t / al + 1 / (2 * al * al));
    gf = 3.5 * g0 * Gam / (T0 * sqrt(0.05));
    gk = 19.2 * Gam * tx * sqrt(K - 1.0) / ((g0 - 2) * T0 * sqrt(0.1));
    gx = 19.2 * Gam * tx * sqrt(K - 2.0) / (T0 * sqrt(0.15));
    so = t1 * sqrt(2 * Gam * Gam + tc);
    D1 = llround(3 * sg);
    D2 = llround(3 * so);
    double gm = 1e9;
    for (int i = 0; i < d / 2; i++) {
      gz[i] = norm((double)g0 - zeta[2 * i + 1] + zeta[(2 * i + 1) * ga % (2 * d)]);
      gm = min(gm, gz[i]);
    }
    T1sq = T * T - Gam * Gam * bf * bf * (1 / (gf * gf) + 21 / (gk * gk * gm));
    Dig s1 = Shake("setup static").num(q1).out(), s2 = Shake("setup fresh").num(q2).out();
    A.gen(q1, m1, l1, Coins(s1));
    B.gen(q2, m2, l2, Coins(s2));
    pps = Shake("pp static").num(q1).num(l1).num(m1).dig(s1).num(g0).num(ga).out();
    Shake h("pp");
    h.dig(pps).dig(s2);
    for (I x : {q2, (I)l2, (I)m2, (I)nu, (I)K, (I)tc, (I)pw, (I)p1, (I)p2, (I)bf}) h.num(x);
    for (double x : {eta, eta1, Gam, al, t, Tf, lgdT}) h.real(x);
    G1 = Gauss(1);
    Gt1 = Gauss(t1);
    Gf = Gauss(gf * sg);
    Gs = Gauss(sg);
    Gk = Gauss(gk * sg);
    if (K > 2) Gx = Gauss(gx * sg);
    Go = Gauss(r2 * Gam * t1);
    // Gram matrix of the basis g X^l as L D L^T, for the coset sampler.
    Vec b(d);
    for (int i = 0; i < d; i++) {
      Poly e{};
      e[i] = 1;
      b[i] = g * e;
    }
    L.assign(d * d, 0);
    Dg.assign(d, 0);
    double dm = 1e9;
    for (int j = 0; j < d; j++) {
      for (int i = j; i < d; i++) {
        double s = dot(b[i], b[j]);
        for (int k = 0; k < j; k++) s -= L[i * d + k] * L[j * d + k] * Dg[k];
        if (i == j)
          Dg[j] = s, L[j * d + j] = 1;
        else
          L[i * d + j] = s / Dg[j];
      }
      dm = min(dm, Dg[j]);
    }
    Gc = Gauss(tx / sqrt(dm));
    // The verifier's bounds, from the exact squares of the widths; T0 cancels in each product of a weight and sigma.
    Frac a2 = square(al) * Frac(llround(100 * Tf), 100), G2 = square(Gam), n2 = g0 * g0 + 2, lost(1 << 2 * nu, 12);
    Frac sg2 = a2 * square(1.15) * (tc * (l1 + m1) * d), tx2 = square(eta1) * n2 * 2, t12 = square(eta) * 12;
    Frac f2 = a2 * square(3.5) * (g0 * g0) * G2 * 20, share = a2 * square(19.2) * G2 * tx2;
    Frac k2 = share * (10 * (K - 1)) / ((g0 - 2) * (g0 - 2)), x2 = share * (K - 2) / Frac(15, 100);
    Frac so2 = t12 * (G2 * 2 + tc);
    bf_ = {square(1.2) * f2, 1};
    br = {square(1.05) * sg2, l1};
    be = {square(1.05) * (sg2 * Frac(7, 4) + Frac(tc << 18, 12)), m1};
    bk = {square(1.2) * k2, 1};
    bx = {square(1.2) * x2, 1};
    bw = {square(1.2) * (f2 + n2 * k2 + x2 * (K - 2)), 1};
    bo = {square(1.11) * so2, l2};
    bp = {square(1.10) * (so2 * Frac(7, 4) + lost * tc), m2};
    bX = {square(1.32) * tx2 * 2, 1};
    bS = {square(1.11) * t12 * 2, l2};
    bY = {square(1.10) * (t12 + lost) * 2, m2};
    for (auto& x : {bf_, br, be, bk, bx, bw, bo, bp, bX, bS, bY}) h.put(&x.b, 16);
    const I network = 1, version = 1;
    pp = h.num(D1).num(D2).num(network).num(version).out();
  }

  // Carrying passes on a constant: one pass for values in range, more while coefficients stay long.
  Poly carry(const Big& v) const {
    vector<Big> x(d);
    x[0] = v;
    for (bool more = true; more;) {
      more = false;
      for (int i = 0; i < d; i++) {
        if (x[i].small() && llabs((I)(int32_t)x[i].w[0]) <= g0 / 2) continue;
        Big q = x[i].split(g0);
        x[(i + 1) % d].add(q, i + 1 >= d);
        x[(i + ga) % d].add(q, i + ga < d);
      }
      for (auto& y : x)
        if (!y.small() || llabs((I)(int32_t)y.w[0]) > 4096) more = true;
    }
    Poly p;
    for (int i = 0; i < d; i++) p[i] = (int32_t)x[i].w[0];
    return p;
  }

  array<double, d> over(const Poly& a) const {
    array<double, d> u{}, w;
    for (int it = 0; it < 40; it++) {
      for (int i = 0; i < d; i++)
        w[i] = (a[i] + (i ? u[i - 1] : -u[d - 1]) - (i >= ga ? u[i - ga] : -u[i - ga + d])) / g0;
      u = w;
    }
    return u;
  }

  // Exact division by g: a rounded quotient, confirmed over Z.
  bool divide(const Poly& a, Poly& q) const {
    auto u = over(a);
    for (int i = 0; i < d; i++) q[i] = llround(u[i]);
    return g * q == a;
  }

  // Klein's sampler on a + gR; at these widths its rejection step accepts with probability 1 in double precision.
  Poly coset(const Poly& a, Coins& c) const {
    auto u = over(a);
    double e[d];
    Poly k;
    for (int i = d - 1; i >= 0; i--) {
      double m = u[i];
      for (int j = i + 1; j < d; j++) m += L[j * d + i] * e[j];
      k[i] = Gc.at(c, tx / sqrt(Dg[i]), m);
      e[i] = u[i] - k[i];
    }
    return a - g * k;
  }

  // Membership in the challenge set: 0 fails the spectral test, 1 the tail test, 2 passes.
  // Rounding moves l by less than 10^-13 Gamma^2, so with the margin every member passes the exact spectral test.
  int member(const Chal& c) const {
    double lam[3][d / 2], w[3] = {double(l1 + m1), K - 2.0, 1}, mx = 0, ix = K > 2 ? 1 / (gx * gx) : 0;
    for (int i = 0; i < d / 2; i++) {
      complex<double> z = 0;
      for (auto [p, s] : c) z += (double)s * zeta[(2 * i + 1) * p & (2 * d - 1)];
      double l = norm(z);
      if (l > Gam * Gam * (1 - 1e-12)) return 0;
      lam[0][i] = l;
      lam[1][i] = tx * tx * l * ix;
      lam[2][i] = tx * tx * l * (1.05 * (K - 1) / (gz[i] * gk * gk) + ix);
      mx = max({mx, l, lam[2][i]});
    }
    double lo = 0, hi = 1 / (2 * mx), s = hi / 2;
    for (int it = 0; it < 60; it++) {
      double f1 = -T1sq, f2 = 0;
      for (int b = 0; b < 3; b++)
        for (double l : lam[b]) {
          double y = 2 * l / (1 - 2 * s * l);
          f1 += w[b] * y;
          f2 += w[b] * y * y;
        }
      (f1 > 0 ? hi : lo) = s;
      double n = s - f1 / f2;
      if (n <= lo || n >= hi) n = (lo + hi) / 2;
      bool done = fabs(n - s) < 1e-9 * s;
      s = n;
      if (done) break;
    }
    double f = -s * T1sq;
    for (int b = 0; b < 3; b++)
      if (w[b])
        for (double l : lam[b]) f -= w[b] * log1p(-2 * s * l);
    return f <= (lgdT - 1) * M_LN2 ? 2 : 1;
  }

  Chal oracle(Shake r) const {
    r.close();
    st.calls++;
    for (;;) {
      Chal c;
      bool used[d] = {};
      while ((int)c.size() < tc) {
        unsigned x = r.next16();
        int p = x & 255;
        if (!used[p]) used[p] = 1, c.push_back({p, x & 256 ? 1 : -1});
      }
      int m = member(c);
      st.cand++;
      st.flat += m > 0;
      if (m == 2) return c;
    }
  }
};

// The tests of Ver and of the refusals, by name. For the forgeries, one of them can be switched off.
enum Test { NONE, ZF, ZR, ZE, ZK, ZX, LAST, ZRHO, ZEPS, XX, SS, YY, CANW, CANC, CANWJ, CANADV, ORDER, KEYS, EARLY, MANY, TESTS };
const char* NAMES[] = {"",  "z_f", "z_r", "z_e",   "z_kappa", "z_x",   "last z_x", "z_rho", "z_eps", "X",
                       "S", "Y",   "W",   "c_ij", "W_j",     "C_i",   "order",    "keys",  "early", "k <= K"};
Test off_ = NONE;

inline bool holds(Test t, bool ok) { return ok || t == off_; }

// Ideal early proof: the relation is checked on the opening once, and the labelled statement is recorded.
set<Dig> proved;

struct Cv {
  Dig B;
  Vec C;

  Dig id() const { return Shake("cv").dig(B).vec(C).out(); }
};

Dig label(const Par& p, const Cv& a) { return Shake("pf").dig(p.pps).dig(a.B).vec(a.C).out(); }

struct Party {
  Cv cv;
  Dig k;
  I v;
  Poly f;
  Vec r, e;
};

// The label hashes C in words of 32 bits, so longer coefficients are refused.
bool prove(const Par& p, const Party& a) {
  for (auto& c : a.cv.C)
    for (I x : c)
      if (x != (int32_t)x) return false;
  if (a.v > 1LL << 51 || a.v < -(1LL << 51) || !Bound(Frac(p.bf * p.bf, d), 1).ok(a.f) || !Bound(4, p.l1).ok(a.r))
    return false;
  Poly q;
  Vec t = p.A.mul(a.f, a.r);
  for (int i = 0; i < p.m1; i++)
    for (int j = 0; j < d; j++) t[i][j] = ctr(a.cv.C[i][j] * 512 - t[i][j], p.q1);
  if (!p.divide(a.f - p.carry(Big::of(a.v)), q) || !Bound(158 * 158, p.m1).ok(t)) return false;
  proved.insert(label(p, a.cv));
  return true;
}

bool adv(const Par& p, const Dig& seed, I nonce, I v, Party& a) {
  if (v < -(1LL << 51) || v >= 1LL << 51) return false;
  for (int n = 1; n <= 3; n++) {
    st.draws++;
    Coins c(Shake("adv").dig(seed).dig(p.pps).num(nonce).num(v).num(n).out());
    a.v = v;
    a.cv.B = Shake("edge key").dig(c.dig()).out();
    a.k = c.dig();
    a.r = p.G1.vec(c, p.l1);
    a.e = p.G1.vec(c, p.m1);
    a.f = p.carry(Big::of(v));
    Vec t = p.A.mul(a.f, a.r);
    for (int i = 0; i < p.m1; i++)
      for (int j = 0; j < d; j++) t[i][j] = md(t[i][j] + a.e[i][j], p.q1);
    a.cv.C = roundTo(t, 512);
    for (int i = 0; i < p.m1; i++)
      for (int j = 0; j < d; j++) t[i][j] -= a.cv.C[i][j] * 512;
    if (Bound(156 * 156, p.m1).ok(t)) return prove(p, a);
  }
  return false;
}

bool canonical(const Vec& v, I q, I D) {
  I top = (2 * (q - 1) + D) / (2 * D);
  for (auto& p : v)
    for (I x : p)
      if (x < 0 || x > top) return false;
  return true;
}

// Checks the roster (sorted, distinct keys, early proofs) and gives the context digest.
bool context(const Par& p, const vector<Cv>& ro, const Dig& m, Dig& ctx) {
  int k = ro.size();
  if (k < 2 || !holds(MANY, k <= p.K)) return false;
  Shake h("ctx");
  h.dig(p.pp).num(k);
  set<Dig> keys;
  Dig prev{};
  for (int i = 0; i < k; i++) {
    if ((int)ro[i].C.size() != p.m1 || !holds(CANADV, canonical(ro[i].C, p.q1, 512))) return false;
    Dig x = ro[i].id();
    if (!holds(ORDER, !i || prev < x) || !holds(KEYS, keys.insert(ro[i].B).second) ||
        !holds(EARLY, proved.count(label(p, ro[i]))))
      return false;
    h.dig(prev = x);
  }
  ctx = h.dig(m).out();
  return true;
}

struct Proof {
  vector<Vec> c, Wj, zr2;
  Vec W, zr, zx;
  Poly zf, zk;
};

struct Answer {
  Proof pf;
  vector<Vec> rho;
  Vec x;
}; // rho, x: inputs of the ideal edge

Shake prefix(const Vec& C, const Dig& ctx, const Proof& f) {
  Shake h("Hc");
  h.vec(C).dig(ctx);
  for (auto& v : f.c) h.vec(v);
  return h;
}

Shake finish(Shake h, const Proof& f) {
  h.vec(f.W);
  for (auto& v : f.Wj) h.vec(v);
  return h;
}

// W - image + c * commitment, centred.
Vec slack(const Vec& W, I D, const Vec& im, const Chal& c, const Vec& C, I E, I q) {
  Vec o(W.size());
  for (size_t i = 0; i < W.size(); i++) {
    Poly t = c * C[i];
    for (int j = 0; j < d; j++) o[i][j] = ctr(W[i][j] * D - im[i][j] + t[j] * E, q);
  }
  return o;
}

bool v1(const Par& p, const Vec& C, const Proof& f, const Chal& c, Poly& last) {
  if (!holds(ZF, p.bf_.ok(f.zf)) || !holds(ZR, p.br.ok(f.zr)) || !holds(ZK, p.bk.ok(f.zk))) return false;
  last = f.zf + p.g * f.zk;
  for (auto& z : f.zx) {
    if (!holds(ZX, p.bx.ok(z))) return false;
    last = last - z;
  }
  return holds(LAST, p.bw.ok(last)) && holds(ZE, p.be.ok(slack(f.W, p.D1, p.A.mul(f.zf, f.zr), c, C, 512, p.q1)));
}

void scale(Poly& a, double s) {
  for (auto& x : a) x = llround(x * s);
}

void scale(Vec& a, double s) {
  for (auto& x : a) scale(x, s);
}

// For tests. copy: a chosen rho towards the last partner. aim: make an answer that fails this test and no other.
bool resp(const Par& p, const Party& a, const vector<Cv>& ro, const Dig& m, Answer& y, const Vec* copy = nullptr,
          Test aim = NONE) {
  Dig ctx, me = a.cv.id();
  if (!context(p, ro, m, ctx) || none_of(ro.begin(), ro.end(), [&](auto& x) { return x.id() == me; })) return false;
  int n = ro.size() - 1, sign = m[0] & 1 ? 1 : -1;
  Coins c(Shake("shares").dig(a.k).dig(ctx).out());
  Proof& f = y.pf;
  y = {};
  vector<Vec> ep;
  Poly rest = a.f, kap, sum{};
  st.answers++;
  for (int j = 0; j < n; j++) {
    Poly s = rest;
    if (j + 1 < n) {
      Big b;
      for (int i = 0; i < 39; i++) b.w[i] = c.u();
      s = p.carry(b);
      rest = rest - s;
    }
    y.x.push_back(p.coset(s, c));
    if (aim == XX) y.x[j] = y.x[j] + p.g * p.Gt1.poly(c);
    sum = sum + y.x[j];
    y.rho.push_back(p.Gt1.vec(c, p.l2));
    ep.push_back(p.Gt1.vec(c, p.m2));
    if (copy && j + 1 == n) y.rho[j] = *copy;
    if (aim == SS) scale(y.rho[j], 1.3);
    if (aim == YY) scale(ep[j], 18 / p.t1);
    Vec t = p.B.mul(y.x[j], y.rho[j]);
    for (int i = 0; i < p.m2; i++)
      for (int l = 0; l < d; l++) t[i][l] = md(t[i][l] + ep[j][i][l], p.q2);
    if (aim == CANC) t[0][0] += sign * p.q2;
    f.c.push_back(roundTo(t, 1 << p.nu));
  }
  if (!p.divide(sum - a.f, kap)) return false;
  Shake pre = prefix(a.cv.C, ctx, f), dc("commitments");
  for (auto& v : f.c) dc.vec(v);
  Dig cd = dc.out();
  for (int tr = 1; tr <= 4096; tr++) {
    st.tries++;
    Coins r(Shake("try").dig(a.k).dig(ctx).dig(cd).num(tr).out());
    Poly yf = p.Gf.poly(r), yk = p.Gk.poly(r);
    Vec yr = p.Gs.vec(r, p.l1), ye = p.Gs.vec(r, p.m1), yx = p.Gx.vec(r, n - 1);
    if (aim == ZF) scale(yf, 1.4);
    if (aim == ZR) scale(yr, 1.1);
    if (aim == ZE) scale(ye, 1.2);
    if (aim == ZK) scale(yk, 1.4), scale(yx, 0);
    if (aim == ZX) scale(yx[0], 1.4), scale(yk, 0);
    if (aim == LAST) fill(yx.begin(), yx.end(), Poly(yx[0]));
    Poly last = yf + p.g * yk;
    for (auto& z : yx) last = last - z;
    auto mask = [&](Vec t, const Vec& e, I q, I D, bool lift) {
      for (size_t i = 0; i < t.size(); i++)
        for (int l = 0; l < d; l++) t[i][l] = md(t[i][l] + e[i][l], q);
      if (lift) t[0][0] += sign * q;
      return roundTo(t, D);
    };
    f.W = mask(p.A.mul(yf, yr), ye, p.q1, p.D1, aim == CANW);
    f.Wj.clear();
    f.zr2.clear();
    for (int j = 0; j < n; j++) {
      f.zr2.push_back(p.Go.vec(r, p.l2));
      Vec e = p.Go.vec(r, p.m2);
      if (aim == ZRHO) scale(f.zr2[j], 1.25);
      if (aim == ZEPS) scale(e, 1.5);
      if (aim == YY) scale(e, 0);
      if (aim == SS) scale(f.zr2[j], 0.5);
      f.Wj.push_back(mask(p.B.mul(j + 1 < n ? yx[j] : last, f.zr2[j]), e, p.q2, p.D2, aim == CANWJ));
    }
    Chal ch = p.oracle(finish(pre, f));
    double n2 = 0, ip = 0;
    auto block = [&](Poly& z, const Poly& w, double gam) {
      Poly t = ch * w;
      z = z + t;
      n2 += dot(t, t) / (gam * gam);
      ip += dot(z, t) / (gam * gam);
    };
    block(yf, a.f, p.gf);
    block(yk, kap, p.gk);
    for (int i = 0; i < p.l1; i++) block(yr[i], a.r[i], 1);
    for (int i = 0; i < p.m1; i++) block(ye[i], a.e[i], 1);
    for (int j = 0; j + 1 < n; j++) block(yx[j], y.x[j], p.gx);
    if (!aim && (n2 > p.T * p.T || r.f() >= exp((n2 - 2 * ip) / (2 * p.sg * p.sg)) / p.M)) continue;
    f.zf = yf;
    f.zk = yk;
    f.zr = yr;
    f.zx = yx;
    if (!v1(p, a.cv.C, f, ch, last)) continue;
    for (int j = 0; j < n; j++)
      for (int i = 0; i < p.l2; i++) f.zr2[j][i] = f.zr2[j][i] + ch * y.rho[j][i];
    return true;
  }
  return false;
}

inline int slot(int i, int j) { return j < i ? j : j - 1; }

bool v3(const Par& p, const Vec& ci, const Vec& cj, const Poly& X, const Vec& S) {
  if (!holds(XX, p.bX.ok(X)) || !holds(SS, p.bS.ok(S))) return false;
  Vec t = p.B.mul(X, S);
  for (int i = 0; i < p.m2; i++)
    for (int l = 0; l < d; l++) t[i][l] = ctr((ci[i][l] + cj[i][l]) * (1 << p.nu) - t[i][l], p.q2);
  return holds(YY, p.bY.ok(t));
}

// The closing proof is a list of ring elements with 32-bit coefficients.
typedef vector<int32_t> Wire;

void put(Wire& w, const Poly& a) {
  for (I x : a) w.push_back(x);
}

void put(Wire& w, const Vec& a) {
  for (auto& x : a) put(w, x);
}

// The ideal edge gives the residues of the sums. Wraps of S are listed on up to two border coefficients.
Wire fin_(const Par& p, const vector<Answer>& y) {
  Wire w;
  int k = y.size();
  for (auto& a : y) {
    auto& f = a.pf;
    for (auto& v : f.c) put(w, v);
    put(w, f.W);
    for (auto& v : f.Wj) put(w, v);
    put(w, f.zf);
    put(w, f.zr);
    put(w, f.zk);
    put(w, f.zx);
    for (auto& v : f.zr2) put(w, v);
  }
  I inv = 1;
  while (inv * p.p1 % p.p2 != 1) inv++;
  for (int i = 0; i < k; i++)
    for (int j = i + 1; j < k; j++) {
      int a = slot(i, j), b = slot(j, i);
      Poly X;
      Vec S(p.l2);
      vector<I*> bd;
      for (int l = 0; l < d; l++) {
        I s = y[i].x[a][l] + y[j].x[b][l], r1 = md(s, p.p1), r2 = md(s, p.p2);
        X[l] = ctr(r1 + p.p1 * md((r2 - r1) * inv, p.p2), p.p1 * p.p2);
      }
      for (int u = 0; u < p.l2; u++)
        for (int l = 0; l < d; l++) {
          I& s = S[u][l] = ctr(y[i].rho[a][u][l] + y[j].rho[b][u][l], p.pw);
          if (llabs(s) >= 2.5 * sqrt(2.0) * p.t1) bd.push_back(&s);
        }
      auto good = [&] { return v3(p, y[i].pf.c[a], y[j].pf.c[b], X, S); };
      auto flip = [&](I* s) { *s += *s > 0 ? -p.pw : p.pw; };
      bool ok = good();
      if (!ok && holds(SS, p.bS.ok(S))) {
        int nb = bd.size();
        for (int u = 0; u < nb && !ok; u++) {
          flip(bd[u]);
          if (!(ok = good())) flip(bd[u]);
        }
        for (int u = 0; u < nb && !ok; u++)
          for (int t = 0; t < u && !ok; t++) {
            flip(bd[u]), flip(bd[t]);
            if (!(ok = good())) flip(bd[u]), flip(bd[t]);
          }
        st.lifts += ok;
      }
      put(w, X);
      put(w, S);
    }
  return w;
}

// Returns 0 on acceptance, else the failing stage: 1 layout, 2 proofs, 3 pairs, 4 sum.
// With layout = false, ring elements left over after the listed pairs enter the sum.
int ver(const Par& p, const vector<Cv>& ro, J Vv, const Dig& m, const Wire& w, bool layout = true) {
  Dig ctx;
  if (!context(p, ro, m, ctx)) return 1;
  int k = ro.size(), n = k - 1;
  size_t need = d * (size_t)(k * (2 * n * p.m2 + p.m1 + 2 + p.l1 + n - 1 + n * p.l2) + k * n / 2 * (1 + p.l2)), at = 0;
  if (layout ? w.size() != need : w.size() < need || w.size() % d) return 1;
  auto get = [&](int c) {
    Vec v(c);
    for (auto& q : v)
      for (auto& x : q) x = w[at++];
    return v;
  };
  vector<Proof> fs(k);
  for (auto& f : fs) {
    for (int j = 0; j < n; j++) f.c.push_back(get(p.m2));
    f.W = get(p.m1);
    for (int j = 0; j < n; j++) f.Wj.push_back(get(p.m2));
    f.zf = get(1)[0];
    f.zr = get(p.l1);
    f.zk = get(1)[0];
    f.zx = get(n - 1);
    for (int j = 0; j < n; j++) f.zr2.push_back(get(p.l2));
    if (!holds(CANW, canonical(f.W, p.q1, p.D1))) return 1;
    for (int j = 0; j < n; j++)
      if (!holds(CANC, canonical(f.c[j], p.q2, 1 << p.nu)) || !holds(CANWJ, canonical(f.Wj[j], p.q2, p.D2)))
        return 1;
  }
  for (int i = 0; i < k; i++) {
    auto& f = fs[i];
    Chal c = p.oracle(finish(prefix(ro[i].C, ctx, f), f));
    Poly last;
    if (!v1(p, ro[i].C, f, c, last)) return 2;
    for (int j = 0; j < n; j++)
      if (!holds(ZRHO, p.bo.ok(f.zr2[j])) ||
          !holds(ZEPS, p.bp.ok(slack(f.Wj[j], p.D2, p.B.mul(j + 1 < n ? f.zx[j] : last, f.zr2[j]), c, f.c[j],
                                     1 << p.nu, p.q2))))
        return 2;
  }
  Poly sum{}, q;
  for (int i = 0; i < k; i++)
    for (int j = i + 1; j < k; j++) {
      Poly X = get(1)[0];
      Vec S = get(p.l2);
      if (!v3(p, fs[i].c[slot(i, j)], fs[j].c[slot(j, i)], X, S)) return 3;
      sum = sum + X;
    }
  while (at < w.size()) sum = sum + get(1)[0];
  if (Vv >= (J)1 << 64 || Vv <= -((J)1 << 64)) return 4;
  return p.divide(sum - p.carry(Big::of(Vv)), q) ? 0 : 4;
}

// K is 2, 5 or 16.
Par make(bool big, int K) {
  Par p{};
  int c = K == 2 ? 0 : K == 5 ? 1 : 2;
  p.K = K;
  static const I q2[2][3] = {{1445667989, 1602825517, 1819898669}, {3939101461, 4253383733, 24674950477}};
  p.q2 = q2[big][c];
  if (!big)
    p.name = "smaller", p.g0 = 11, p.ga = 15, p.tc = 24, p.l1 = 6, p.m1 = 11, p.l2 = 7, p.m2 = 10, p.nu = 6, p.pw = 74,
    p.p1 = 73, p.p2 = 71, p.bf = 65, p.q1 = 20675789, p.eta = 1.51, p.eta1 = 1.7, p.Gam = 11.1, p.al = 4, p.t = 13.4,
    p.Tf = 1.31, p.lgdT = -140;
  else
    p.name = "larger", p.g0 = 17, p.ga = 2, p.tc = 62, p.l1 = 8, p.m1 = 16, p.l2 = c < 2 ? 9 : 10,
    p.m2 = c < 2 ? 14 : 13, p.nu = 6, p.pw = 108, p.p1 = 107, p.p2 = 103, p.bf = 45, p.q1 = 37657973,
    p.eta = 2.2, p.eta1 = 2.2, p.Gam = 18.1, p.al = 5.6, p.t = 18.85, p.Tf = 1.3, p.lgdT = -245;
  p.setup();
  return p;
}

double now() { return chrono::duration<double, milli>(chrono::steady_clock::now().time_since_epoch()).count(); }

bool selftest(const Par& p) {
  Coins c(Dig{});
  Dig e = Shake().out();
  if (e[0] != 0x46 || e[1] != 0xb9 || e[31] != 0x2f || (uint32_t)c.u() != 0xade0b876) return false;
  Mat m;
  m.gen(p.q2, 1, 0, Coins(e));
  Coins r(e);
  Poly b, u;
  for (auto& x : b) x = ctr(r.below(p.q2), p.q2);
  for (auto& x : u) x = (I)c.below(1 << 27) - (1 << 26);
  Poly o = m.mul(u, {})[0];
  for (int i = 0; i < d; i++) {
    J s = 0;
    for (int j = 0; j < d; j++) s += (J)b[j] * (j <= i ? u[i - j] : -u[i - j + d]);
    s %= p.q2;
    if (md(s, p.q2) != o[i]) return false;
  }
  return true;
}

// For each test, colluding parties make a close that fails only that test.
void forgeries(bool big) {
  const int N = 5;
  Par p = make(big, 5);
  Coins c(Shake("forge").num(big).out());
  printf("%s K=5: closes aimed at one test, accepted without and with it, of %d\n ", p.name, N);
  for (int t = 1; t < TESTS; t++) {
    Test aim = Test(t);
    int without = 0, with = 0, k = aim == MANY ? 6 : 5;
    for (int run = 0; run < N; run++) {
      vector<Party> a(k);
      J total = 0;
      for (auto& x : a) adv(p, c.dig(), run, (I)c.below(1ULL << 52) - (1LL << 51), x), total += x.v;
      if (aim == CANADV) a[0].cv.C[0][0] += (run & 1 ? 1 : -1) * ((p.q1 + 256) / 512);
      if (aim == KEYS) a[0].cv.B = a[1].cv.B;
      if (aim == EARLY) a[0].cv.B[0] ^= 1;
      if (aim == CANADV || aim == KEYS) prove(p, a[0]);
      sort(a.begin(), a.end(), [](auto& x, auto& y) { return x.cv.id() < y.cv.id(); });
      if (aim == ORDER) swap(a[0], a[1]);
      vector<Cv> ro;
      for (auto& x : a) ro.push_back(x.cv);
      Dig m = c.dig();
      m[0] = run;
      vector<Answer> y(k);
      off_ = aim;
      // any aim skips the rejection step, and EARLY changes nothing else
      for (int i = 0; i < k; i++) resp(p, a[i], ro, m, y[i], nullptr, i == 0 || aim >= CANADV ? aim : EARLY);
      Wire w = fin_(p, y);
      without += !ver(p, ro, total, m, w);
      off_ = NONE;
      with += !ver(p, ro, total, m, w);
    }
    printf(" %s %d %d%s", NAMES[t], without, with, t + 1 < TESTS ? "," : "\n");
  }
  // Openings that break one condition of the early proof, with C made afresh; the first breaks none.
  printf("  early proof given for a true opening, a large v, a long f, a long r, a far C, v = -2^63, a C past 32 bits:");
  for (int t = 0; t < 7; t++) {
    Party a;
    adv(p, c.dig(), 0, 1, a);
    if (t == 1) a.f = p.carry(Big::of(a.v = (1LL << 51) + 1));
    if (t == 2) a.f = a.f + p.g * p.G1.poly(c);
    if (t == 3) scale(a.r, 3);
    if (t == 5) a.f = p.carry(Big::of(a.v = INT64_MIN));
    a.cv.C = roundTo(p.A.mul(a.f, a.r), t == 4 ? 1024 : 512);
    if (t == 4) scale(a.cv.C, 2);
    if (t == 6) { // a multiple of 2^32 that moves 2^9 C by little modulo q1
      I u = 1;
      while (llabs(ctr(u << 41, p.q1)) > 100) u++;
      a.cv.C[0][0] += u << 32;
    }
    printf(" %d", prove(p, a));
  }
  puts("");
}

int main(int argc, char** argv) {
  init();
  bool timing = argc > 1 && string(argv[1]) == "time";
  const int N = 20, SURPLUS = 62;
  for (int big = 0; big < 2; big++)
    for (auto [K, k] : {pair{2, 2}, {5, 3}, {5, 5}, {16, 16}}) {
      if (argc > 2 && atoi(argv[2]) != big) continue;
      Par p = make(big, K);
      if (!selftest(p)) return puts("self-test failed"), 1;
      st = {};
      Coins c(Shake("test").num(big).num(k).out());
      int acc = 0, same = 0, on = 0, off = 0, alt = 0, altok = 0, rush = 0, ref = 0, wrap = 0;
      double tA = 0, tR = 0, tF = 0, tV = 0, sx = 0, sr = 0;
      long nx = 0;
      Stats h;
      int runs = !timing ? N : k == 2 ? 200 : k < 16 ? 40 : 6;
      for (int run = 0; run < runs; run++) {
        vector<Party> a(k);
        vector<Dig> seed(k);
        J Vv = 0;
        Dig m = c.dig();
        Stats s0 = st;
        double t0 = now();
        for (int i = 0; i < k; i++) {
          I v = run == 0   ? -(1LL << 51)
                : run == 1 ? (1LL << 51) - 1
                : run == 2 ? -(1LL << 31)
                           : (I)c.below(1ULL << 52) - (1LL << 51);
          Vv += v;
          if (!adv(p, seed[i] = c.dig(), run, v, a[i])) return puts("no advert"), 1;
        }
        tA += now() - t0;
        Party twin;
        I v0 = a[0].v;
        Dig id0 = a[0].cv.id();
        sort(a.begin(), a.end(), [](auto& x, auto& y) { return x.cv.id() < y.cv.id(); });
        vector<Cv> ro;
        for (auto& x : a) ro.push_back(x.cv);
        vector<Answer> y(k);
        t0 = now();
        for (int i = 0; i < k; i++)
          if (!resp(p, a[i], ro, m, y[i])) return puts("no answer"), 1;
        tR += now() - t0;
        h.cand += st.cand - s0.cand;
        h.flat += st.flat - s0.flat;
        h.calls += st.calls - s0.calls;
        t0 = now();
        Wire w = fin_(p, y);
        tF += now() - t0;
        t0 = now();
        acc += !ver(p, ro, Vv, m, w);
        tV += now() - t0;
        h.tries += st.tries - s0.tries;
        h.answers += k;
        h.lifts += st.lifts - s0.lifts;
        h.draws += st.draws - s0.draws;
        if (timing) continue;
        for (auto& z : y)
          for (int j = 0; j < k - 1; j++) sx += sq(z.x[j]), sr += (double)sq(z.pf.zr2[j]) / p.l2, nx += d;
        // A clone rebuilt from seed, nonce and value repeats its answer.
        adv(p, seed[0], run, v0, twin);
        for (int i = 0; i < k; i++)
          if (a[i].cv.id() == id0) {
            auto y2 = y;
            same += resp(p, twin, ro, m, y2[i]) && fin_(p, y2) == w;
          }
        // A finisher appends one untested summand, and claims a total that is larger by its value.
        Wire s = w;
        J surplus = (J)1 << SURPLUS;
        put(s, p.carry(Big::of(surplus)));
        off += !ver(p, ro, Vv + surplus, m, s, false);
        on += !ver(p, ro, Vv + surplus, m, s);
        // Altered closes: total, message, roster, length, single coefficients.
        auto bad = [&](int r) {
          alt++;
          altok += !r;
        };
        Dig m2 = m;
        m2[0] ^= 1;
        auto r2 = ro;
        swap(r2[0], r2[1]);
        auto r3 = ro;
        r3[0].B[0] ^= 1;
        auto r4 = ro;
        r4.pop_back();
        bad(ver(p, ro, Vv + 1, m, w));
        bad(ver(p, ro, Vv, m2, w));
        bad(ver(p, r2, Vv, m, w));
        bad(ver(p, r3, Vv, m, w));
        bad(ver(p, r4, Vv, m, w));
        Party o;
        adv(p, c.dig(), run, a[0].v, o);
        auto byId = [](auto& x, auto& z) { return x.id() < z.id(); };
        auto r5 = ro;
        r5[0] = o.cv;
        sort(r5.begin(), r5.end(), byId);
        bad(ver(p, r5, Vv, m, w));
        bad(ver(p, ro, Vv + ((J)1 << 65), m, w));
        // Refusals: a false opening, a repeated edge key, a roster without the party, a roster of one.
        Party lie = o;
        lie.v++;
        Answer no;
        ref += !prove(p, lie);
        lie = o;
        lie.cv.B = a[1].cv.B;
        prove(p, lie);
        auto r6 = ro;
        r6[0] = lie.cv;
        sort(r6.begin(), r6.end(), byId);
        ref += !resp(p, a[1], r6, m, no);
        ref += !resp(p, a[0], r5, m, no);
        ref += !resp(p, a[0], {ro[0]}, m, no);
        // One or two coefficients of S are placed past the wrap; Fin must list them.
        {
          Vec pl = y[k - 1].rho[k - 2];
          for (int t = 0; t <= run % 2; t++) pl[t][t] = p.pw / 2 + 2 - y[k - 2].rho[k - 2][t][t];
          auto y4 = y;
          long l0 = st.lifts;
          wrap += resp(p, a[k - 1], ro, m, y4[k - 1], &pl) && !ver(p, ro, Vv, m, fin_(p, y4)) && st.lifts > l0;
        }
        s = w;
        s.resize(s.size() - d);
        bad(ver(p, ro, Vv, m, s));
        for (int t = 0; t < 24; t++) {
          s = w;
          size_t i = t % 3 ? c.below(s.size()) : s.size() - 1 - c.below(d * (1 + p.l2));
          s[i] = t % 4 == 3 ? INT32_MIN : s[i] + 1;
          bad(ver(p, ro, Vv, m, s));
        }
        // A rushing partner copies rho: both proofs pass and the pair test fails.
        auto y3 = y;
        resp(p, a[k - 1], ro, m, y3[k - 1], &y[k - 2].rho[k - 2]);
        rush += ver(p, ro, Vv, m, fin_(p, y3)) == 3;
      }
      printf("%s K=%d k=%d: accepted %d of %d, tries per answer %.1f", p.name, K, k, acc, runs,
             (double)h.tries / h.answers);
      if (timing) {
        printf("; ms: Adv with relation check %.2f, Resp %.1f (%.2f a try), Fin %.2f, Ver %.2f (%.2f a party)\n",
               tA / h.answers, tR / h.answers, tR / h.tries, tF / runs, tV / runs, tV / h.answers);
        fflush(stdout);
        continue;
      }
      printf(", draws per advert %.2f, pairs closed by a listed wrap %ld of %d\n", (double)h.draws / h.answers, h.lifts,
             N * k * (k - 1) / 2);
      printf("  candidates per challenge %.2f (spectral test %.1f%%, tail test %.1f%%), log2 of the set %.1f; rms over "
             "width: shares %.3f, responses %.3f\n",
             (double)h.cand / h.calls, 100.0 * h.flat / h.cand, 100.0 * h.calls / h.flat,
             (lgamma(d + 1) - lgamma(p.tc + 1) - lgamma(d - p.tc + 1) + log((double)h.calls / h.cand)) / M_LN2 + p.tc,
             sqrt(sx / nx) / p.tx, sqrt(sr / nx) / p.so);
      printf("  clone repeats %d of %d; surplus summand of 2^%d accepted %d without, %d with the layout rule; altered "
             "accepted %d of %d; copied rho stops at the pair test %d of %d\n  refusals %d of %d; planted wraps closed "
             "%d of %d\n",
             same, N, SURPLUS, off, on, altok, alt, rush, N, ref, 4 * N, wrap, N);
      fflush(stdout);
    }
  for (int big = 0; big < 2 && !timing; big++)
    if (argc <= 2 || atoi(argv[2]) == big) forgeries(big);
  for (int big = 0; big < 2 && !timing; big++)
    for (int K : {2, 5, 16}) {
      if (argc > 2 && atoi(argv[2]) != big) continue;
      Par p = make(big, K);
      printf("%s K=%d, bounds on squared norms:", p.name, K);
      for (auto& x : {p.bf_, p.br, p.be, p.bk, p.bx, p.bw, p.bo, p.bp, p.bX, p.bS, p.bY})
        printf(" %llu", (unsigned long long)x.b);
      puts("");
    }
}
