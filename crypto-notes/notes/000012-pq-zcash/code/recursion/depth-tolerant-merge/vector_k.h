// Vector kernels on arrays of elements of K, eight elements (three vectors) at a time.
#pragma once
struct Spread {  // component k of the element under each word of vector v
  __m512i ix[3][3];
  Spread() {
    for (int v = 0; v < 3; v++)
      for (int k = 0; k < 3; k++)
        for (int t = 0; t < 8; t++) ix[v][k][t] = (8 * v + t) / 3 * 3 + k - from(v);
  }
  static constexpr int from(int v) { return v == 0 ? 0 : v == 1 ? 6 : 8; }
};
static const Spread SPREAD;
// out[i] (+)= c * in[i]
static void axpy(K* out, const K* in, const K& c, int n, bool add) {
  u64 m[3][3] = {{c.a[0], c.a[1], c.a[2]}, {2 * c.a[2], c.a[0], c.a[1]}, {2 * c.a[1], 2 * c.a[2], c.a[0]}};
  __m512i w[3][3];
  for (int k = 0; k < 3; k++) {
    u64 a = m[k][0], b = m[k][1], d = m[k][2];
    w[0][k] = _mm512_setr_epi64(a, b, d, a, b, d, a, b), w[1][k] = _mm512_setr_epi64(d, a, b, d, a, b, d, a);
    w[2][k] = _mm512_setr_epi64(b, d, a, b, d, a, b, d);
  }
  int i = 0;
  for (; i + 8 <= n; i += 8) {
    __m512i r[3];
    for (int v = 0; v < 3; v++) {
      const u64* s = in[i].a + Spread::from(v);
      __m512i a = _mm512_loadu_si512(s), b = _mm512_loadu_si512(s + 8);
      __m512i lo = add ? _mm512_loadu_si512(out[i].a + 8 * v) : _mm512_setzero_si512(),
              hi = _mm512_setzero_si512();
      for (int k = 0; k < 3; k++) mac(lo, hi, _mm512_permutex2var_epi64(a, SPREAD.ix[v][k], b), w[v][k]);
      r[v] = rdq(lo, hi);
    }
    for (int v = 0; v < 3; v++) _mm512_storeu_si512(out[i].a + 8 * v, r[v]);
  }
  for (; i < n; i++) out[i] = add ? out[i] + c * in[i] : c * in[i];
}
// sum_i a[i] * b[i], for n up to 2^13 and words below 2^52
static K dot_ext(const K* a, const K* b, int n) {
  __m512i lo[3][3], hi[3][3];
  for (int k = 0; k < 9; k++) lo[k / 3][k % 3] = hi[k / 3][k % 3] = _mm512_setzero_si512();
  int i = 0;
  for (; i + 8 <= n; i += 8)
    for (int v = 0; v < 3; v++) {
      const u64* s = a[i].a + Spread::from(v);
      __m512i x = _mm512_loadu_si512(s), y = _mm512_loadu_si512(s + 8),
              z = _mm512_loadu_si512(b[i].a + 8 * v);
      for (int k = 0; k < 3; k++)
        mac(lo[v][k], hi[v][k], _mm512_permutex2var_epi64(x, SPREAD.ix[v][k], y), z);
    }
  u64 s[5] = {0};  // coefficients of 1, t, ..., t^4
  for (int v = 0; v < 3 && i; v++)
    for (int k = 0; k < 3; k++) {
      __m512i r = rdq(lo[v][k], fo(hi[v][k]));
      for (int t = 0; t < 8; t++) s[k + (8 * v + t) % 3] += r[t];
    }
  K out(re2(s[0] + 2 * s[3]), re2(s[1] + 2 * s[4]), re2(s[2]));
  for (; i < n; i++) out += a[i] * b[i];
  return out;
}
// The three components of a list of weights as separate arrays, for sums against field values.
struct Planes {
  alignas(64) u64 w[3][M + 8];
  Planes() {}
  Planes(const K* p, int n) { set(p, n); }
  void set(const K* p, int n) {
    for (int i = 0; i < (n + 7) / 8 * 8; i++)
      for (int c = 0; c < 3; c++) w[c][i] = i < n ? p[i].a[c] : 0;
  }
  K dot(const u64* x, int n) const {  // reads n rounded up to a multiple of 8
    __m512i lo[3], hi[3];
    for (int c = 0; c < 3; c++) lo[c] = hi[c] = _mm512_setzero_si512();
    for (int k = 0; k < n; k += 8) {
      __m512i y = _mm512_loadu_si512(x + k);
      for (int c = 0; c < 3; c++) mac(lo[c], hi[c], y, _mm512_load_si512(w[c] + k));
    }
    K v;
    for (int c = 0; c < 3; c++) v.a[c] = re2(_mm512_reduce_add_epi64(rd0(lo[c], hi[c])));
    return v;
  }
};
static KV pows(const K& x, int n) {
  KV p(n);
  int have = std::min(n, 8);
  for (int i = 0; i < have; i++) p[i] = i ? p[i - 1] * x : K(1);
  for (; have < n; have *= 2) axpy(&p[have], &p[0], p[have - 1] * x, std::min(have, n - have), false);
  return p;
}
static inline __m512i mulq(__m512i a, __m512i b) {
  __m512i lo = _mm512_setzero_si512(), hi = lo;
  mac(lo, hi, a, b);
  return rdq(lo, hi);
}
// Lagrange values L_i^{(n)}(x) of the subgroup of order n; x must lie outside it. The inverse of
// x - w is (x' - w)(x'' - w) over its norm, for the conjugates x', x'', so only norms are inverted.
static KV lagrange(const K& x, int n) {
  const int nv = (n + 7) / 8;
  static std::map<int, vector<u64>> table;  // w, w^2, w^3
  vector<u64>& w = table[n];
  if (w.empty())
    for (int e = 1; e <= 3; e++)
      for (int i = 0; i < 8 * nv; i++) w.push_back(om[(size_t)(i % n) * (M / n) * e % M]);
  u64 a = x.a[0], b = x.a[1], c = x.a[2], e1 = mu(3, a);
  K adj(sb(mu(a, a), mu(2, mu(b, c))), sb(mu(2, mu(c, c)), mu(a, b)), sb(mu(b, b), mu(a, c)));  // x' x''
  u64 e2 = mu(3, adj.a[0]), e3 = (adj * x).a[0];
  K f = (kpw(x, n) - K(1)).s(inv_small(n)), A = f * adj, B = neg(f * (K(e1) - x));
  __m512i norm[162], pre[162], acc = _mm512_set1_epi64(1);
  auto W = [&](int e, int v) { return _mm512_loadu_si512(&w[8 * (nv * (e - 1) + v)]); };
  for (int v = 0; v < nv; v++) {  // e3 - e2 w + e1 w^2 - w^3
    __m512i lo = _mm512_sub_epi64(_mm512_set1_epi64(e3 + q), W(3, v)), hi = _mm512_setzero_si512();
    mac(lo, hi, W(1, v), _mm512_set1_epi64(q - e2)), mac(lo, hi, W(2, v), _mm512_set1_epi64(e1));
    norm[v] = rdq(lo, hi);
  }
  const int CH = 6;  // independent chains hide the latency of the products
  __m512i ch[CH];
  for (auto& t : ch) t = acc;
  for (int v = 0; v < nv; v++) pre[v] = ch[v % CH], ch[v % CH] = mulq(ch[v % CH], norm[v]);
  u64 t[8 * CH], run[8 * CH], all = 1;
  memcpy(t, ch, sizeof t);
  for (int i = 0; i < 8 * CH; i++) run[i] = all, all = mu(all, t[i]);
  all = inv(all);
  for (int i = 8 * CH - 1; i >= 0; i--) run[i] = mu(run[i], all), all = mu(all, t[i]);
  memcpy(ch, run, sizeof t);
  KV out(8 * nv);
  const __m512i i0 = _mm512_setr_epi64(0, 8, 0, 1, 9, 0, 2, 10),
                j0 = _mm512_setr_epi64(0, 1, 8, 3, 4, 9, 6, 7);
  const __m512i i1 = _mm512_setr_epi64(0, 3, 11, 0, 4, 12, 0, 5),
                j1 = _mm512_setr_epi64(10, 1, 2, 11, 4, 5, 12, 7);
  const __m512i i2 = _mm512_setr_epi64(13, 0, 6, 14, 0, 7, 15, 0),
                j2 = _mm512_setr_epi64(0, 13, 2, 3, 14, 5, 6, 15);
  for (int v = nv - 1; v >= 0; v--) {
    __m512i d = mulq(ch[v % CH], pre[v]), r[3];
    ch[v % CH] = mulq(ch[v % CH], norm[v]);
    for (int k = 0; k < 3; k++) {  // A w + B w^2 + f w^3
      __m512i lo = _mm512_setzero_si512(), hi = lo;
      mac(lo, hi, W(1, v), _mm512_set1_epi64(A.a[k])), mac(lo, hi, W(2, v), _mm512_set1_epi64(B.a[k]));
      mac(lo, hi, W(3, v), _mm512_set1_epi64(f.a[k]));
      r[k] = mulq(rd0(lo, hi), d);
    }
    u64* o = out[8 * v].a;
    _mm512_storeu_si512(o, _mm512_permutex2var_epi64(_mm512_permutex2var_epi64(r[0], i0, r[1]), j0, r[2]));
    _mm512_storeu_si512(o + 8,
                        _mm512_permutex2var_epi64(_mm512_permutex2var_epi64(r[0], i1, r[1]), j1, r[2]));
    _mm512_storeu_si512(o + 16,
                        _mm512_permutex2var_epi64(_mm512_permutex2var_epi64(r[0], i2, r[1]), j2, r[2]));
  }
  out.resize(n);
  return out;
}
