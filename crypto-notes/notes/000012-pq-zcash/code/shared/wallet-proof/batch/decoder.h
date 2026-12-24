// Reed-Solomon decoding over GF(2^128) on the points omega(a), by syndromes and additive FFTs. This is the method of
// "A fast decoder" in notes/recursion/graded-proof-towers-proofs.md. It counts products by the fields of their factors.
#pragma once
#include <omp.h>
#include <vector>
using std::vector;

struct Count {
  double bb, bf, ff; // both factors in GF(2^32), one of them, neither
  double all() { return bb + bf + ff; }
};
static Count count;

static F omega_high[65536];
static void decoder_init() {
  for (int i = 1; i < 65536; i++) omega_high[i] = omega_high[i & (i - 1)] ^ CB[16 + __builtin_ctz(i)];
}
AI F omega(u64 a) { return WF[a & 65535] ^ omega_high[a >> 16]; }
AI V spread(F a) { return _mm512_broadcast_i32x4(a); }

// a[i] += w b[i]. An array of F is one row; an array of V is four rows side by side.
AI void add_times(V *a, const V *b, F w, long n) {
  V x = spread(w);
  for (long i = 0; i < n; i++) a[i] ^= vm(x, b[i]);
}
AI void add_times(F *a, const F *b, F w, long n) {
  long i = 0;
  for (V x = spread(w); i + 4 <= n; i += 4) VS(a + i, VL(a + i) ^ vm(x, VL(b + i)));
  for (; i < n; i++) a[i] ^= fm(w, b[i]);
}
template <class T> AI void add(T *a, const T *b, long n) {
  for (long i = 0; i < n; i++) a[i] ^= b[i];
}

// Evaluation in the basis X_i on the 2^m points from number o, its inverse, and its transpose: m 2^(m-1) products
template <class T> static void evaluate(T *a, int m, u64 o) {
  if (!m--) return;
  long h = 1L << m;
  add_times(a, a + h, omega(o >> m), h);
  add(a + h, a, h);
  evaluate(a, m, o);
  evaluate(a + h, m, o + h);
}
template <class T> static void interpolate(T *a, int m, u64 o) {
  if (!m--) return;
  long h = 1L << m;
  interpolate(a, m, o);
  interpolate(a + h, m, o + h);
  add(a + h, a, h);
  add_times(a, a + h, omega(o >> m), h);
}
static void transposed(F *a, int m, u64 o) {
  if (!m--) return;
  long h = 1L << m;
  transposed(a, m, o);
  transposed(a + h, m, o + h);
  add(a, a + h, h);
  add_times(a + h, a, omega(o >> m), h);
}
static double transform_cost(int m) { return (double)m * (1L << m) / 2; }
// Values on the first 2^k of the 2^m points from number o
template <class T> static void evaluate_first(T *a, int m, int k, u64 o) {
  for (int j = m; j-- > k;) add_times(a, a + (1L << j), omega(o >> j), 1L << j);
  evaluate(a, k, o);
}

// From monomials to the basis X_i, and the transpose. Only additions.
static void to_novel(F *a, int r) {
  for (int j = r; j--;)
    for (long b = 0; b < 1L << r; b += 2L << j)
      for (long i = 2L << j; i-- > 1L << j;)
        for (int t = 0; t < j; t++)
          if ((t & j) == t) a[b + i - (1L << j) + (1L << t)] ^= a[b + i];
}
static void to_novel_transposed(F *a, int r) {
  for (int j = 0; j < r; j++)
    for (long b = 0; b < 1L << r; b += 2L << j)
      for (long i = 1L << j; i < 2L << j; i++)
        for (int t = 0; t < j; t++)
          if ((t & j) == t) a[b + i] ^= a[b + i - (1L << j) + (1L << t)];
}

// p = product of X + x over the points outside Y, among the 2^m from number o. Returns its degree.
// p has 2^m + 1 places, and scratch twice as many plus 2 m.
static long vanishing(const u8 *in_y, u64 o, int m, F *p, F *scratch) {
  if (!m) {
    p[0] = *in_y ? F1 : omega(o);
    p[1] = *in_y ? F0 : F1;
    return !*in_y;
  }
  long h = 1L << (m - 1);
  memset(p, 0, 16 * (2 * h + 1));
  long a = vanishing(in_y, o, m - 1, p, scratch + 2 * h + 1);
  memset(scratch, 0, 16 * (2 * h + 1));
  long b = vanishing(in_y + h, o + h, m - 1, scratch, scratch + 2 * h + 1);
  if (a + b == 2 * h) {
    memset(p, 0, 32 * h);
    p[0] = omega(o >> m);
    p[2 * h] = F1;
  } else if (!a)
    memcpy(p, scratch, 16 * (h + 1));
  else if (b) {
    evaluate(p, m, 0);
    evaluate(scratch, m, 0);
    for (long i = 0; i < 2 * h; i++) p[i] = fm(p[i], scratch[i]);
    interpolate(p, m, 0);
    count.bb += 3 * transform_cost(m) + 2 * h;
  }
  return a + b;
}

// The monic characteristic polynomial of a shortest recurrence for s, highest coefficient first
static vector<K> berlekamp_massey(const F *s, long n) {
  vector<K> c(n + 8), b(n + 8), old, reversed(2 * n + 8);
  for (long i = 0; i < n; i++) reversed[n - 1 - i] = fu(s[i]);
  c[0] = b[0] = 1;
  long length = 0, shift = 1, length_b = 0;
  F last = F1;
  for (long i = 0; i < n; i++) {
    F d = fdot((F *)&c[0], (F *)&reversed[n - 1 - i], (length + 4) & ~3);
    count.ff += length;
    if (fz(d)) {
      shift++;
      continue;
    }
    bool grows = 2 * length <= i;
    if (grows) old.assign(c.begin(), c.begin() + length + 1);
    add_times((F *)&c[shift], (F *)&b[0], fm(d, last), length_b + 1);
    count.ff += length_b + 2;
    if (grows) {
      std::copy(old.begin(), old.end(), b.begin());
      length_b = length;
      length = i + 1 - length;
      last = finv(d);
      count.ff += 254;
      shift = 1;
    } else
      shift++;
  }
  c.resize(length + 1);
  return c;
}

// Values of a polynomial of degree below 2^r, given in the basis X_i, on n points from number o
static void evaluate_short(const F *p, int r, u64 o, long n, F *out) {
#pragma omp parallel for
  for (long b = 0; b < n; b += 1L << r) {
    memcpy(out + b, p, 16L << r);
    evaluate(out + b, r, o + b);
  }
}

struct Decoder {
  int d;          // the coset W has 2^d points,
  u64 o, shift;   // from number o; beta is point number shift
  long k, e;      // dimension, and the bound on wrong columns
  bool direct;    // syndromes and roots by direct sums, for comparison
  u8 *in_y;       // marks the k + 2 e points of Y; the located errors are removed
  long located;

  // rows[g] holds four rows on W. On success their first k places hold the coefficients.
  bool decode(vector<V *> &rows, F (*fresh)());

private:
  void syndromes(F *u, int r, F *s);
  void locator_values(const vector<K> &c, int r, F *on_shifted, F *on_first, long K_);
};

inline void Decoder::syndromes(F *u, int r, F *s) {
  long M = 1L << d;
  memset(s, 0, 16L << r);
  if (direct) {
#pragma omp parallel
    {
      vector<K> part(8 * e);
      V *sum = (V *)&part[0];
#pragma omp for schedule(dynamic, 256)
      for (long i = 0; i < M; i += 4) {
        F x[4];
        if (!*(u32 *)(in_y + i)) continue;
        for (int j = 0; j < 4; j++) x[j] = omega((o + i + j) ^ shift);
        V y = VL(u + i), z = VL(x);
        for (long j = 0; j < 2 * e; j++) VS(sum + j, VL(sum + j) ^ y), y = vm(y, z);
      }
#pragma omp critical
      for (long j = 0; j < 2 * e; j++) s[j] ^= vh(VL(sum + j));
    }
    count.bf += (k + 2. * e) * 2 * e;
    return;
  }
#pragma omp parallel for
  for (long b = 0; b < M; b += 1L << r) transposed(u + b, r, (o + b) ^ shift);
  for (long b = 0; b < M; b += 1L << r) add(s, u + b, 1L << r);
  to_novel_transposed(s, r);
  count.bf += transform_cost(r) * (M >> r);
}

// Lambda on W + beta, and on the first K points of W
inline void Decoder::locator_values(const vector<K> &c, int r, F *on_shifted, F *on_first, long K_) {
  long M = 1L << d, degree = c.size() - 1;
  vector<K> p(1L << r);
  for (long j = 0; j <= degree; j++) p[degree - j] = c[j];
  to_novel((F *)&p[0], r);
  evaluate_short((F *)&p[0], r, o, std::max(K_, 1L << r), on_first);
  count.bf += transform_cost(r) * std::max(K_ >> r, 1L);
  if (!direct) {
    evaluate_short((F *)&p[0], r, o ^ shift, M, on_shifted);
    count.bf += transform_cost(r) * (M >> r);
    return;
  }
#pragma omp parallel for schedule(dynamic, 256)
  for (long i = 0; i < M; i += 4) {
    F x[4];
    if (!*(u32 *)(in_y + i)) continue;
    for (int j = 0; j < 4; j++) x[j] = omega((o + i + j) ^ shift);
    V z = VL(x), y = spread(F1);
    for (long j = 1; j <= degree; j++) y = vm(y, z) ^ spread(uf(c[j]));
    VS(on_shifted + i, y);
  }
  count.bf += (k + 2. * e) * degree;
}

inline bool Decoder::decode(vector<V *> &rows, F (*fresh)()) {
  long M = 1L << d;
  int kappa = bits_for(k), r = std::min(d, bits_for(2 * e + 2));
  long K_ = 1L << kappa;
  vector<K> store(6 * M + 256);
  F *z = (F *)&store[0], *on_w = z + M + 8, *off_w = on_w + M, *u = off_w + M, *scratch = u;
  // 1. Z, on W and on K points of W + beta
  long degree = vanishing(in_y, o, d, z, scratch);
  memcpy(on_w, z, 16 * M);
  evaluate(on_w, d, o);
  memcpy(off_w, z, 16 * M);
  evaluate_first(off_w, d, kappa, o ^ shift);
  count.bb += transform_cost(d) + M + transform_cost(kappa);
  located = 0;
  if (e) {
    // 2. and 3. The mixture and its syndromes
    vector<K> weight(4 * rows.size()), s(1L << r);
    for (K &w : weight) w = fu(fresh());
#pragma omp parallel for
    for (long i = 0; i < M; i++) {
      V a = _mm512_setzero_si512();
      for (size_t g = 0; in_y[i] && g < rows.size(); g++) a ^= vm(rows[g][i], VL(&weight[4 * g]));
      u[i] = fm(vh(a), on_w[i]);
    }
    count.ff += (k + 2. * e) * weight.size();
    count.bf += k + 2 * e;
    syndromes(u, r, (F *)&s[0]);
    // 4. The locator and its roots
    vector<K> c = berlekamp_massey((F *)&s[0], 2 * e);
    if ((long)c.size() - 1 > e) return false;
    F *first = u + M;
    locator_values(c, r, u, first, K_);
    for (long i = 0; i < M; i++)
      if (in_y[i]) {
        if (fz(u[i])) in_y[i] = 0, located++;
        on_w[i] = fm(on_w[i], u[i]);
      }
    if (located != (long)c.size() - 1) return false;
    for (long i = 0; i < K_; i++) off_w[i] = fm(off_w[i], first[i]);
    count.bb += k + 2 * e + K_;
    degree += located;
  }
  finvn(off_w, K_);
  count.bb += 3 * K_ + 254;
  // 5. The rows
  bool fits = true;
#pragma omp parallel for schedule(dynamic)
  for (size_t g = 0; g < rows.size(); g++) {
    V *a = rows[g], any = _mm512_setzero_si512();
    for (long i = 0; i < M; i++) a[i] = in_y[i] ? vm(a[i], spread(on_w[i])) : _mm512_setzero_si512();
    interpolate(a, d, o);
    for (long i = k + degree; i < M; i++) any |= a[i];
    if (_mm512_test_epi64_mask(any, any)) fits = false;
    evaluate_first(a, d, kappa, o ^ shift);
    for (long i = 0; i < K_; i++) a[i] = vm(a[i], spread(off_w[i]));
    interpolate(a, kappa, o ^ shift);
  }
  count.bf += 4. * rows.size() * (k + 2 * e + transform_cost(d) + M - K_ + K_ + 2 * transform_cost(kappa));
  return fits;
}
