// front.cpp: see front.h
#include "front.h"
#include <memory>

namespace wrap {
void Witness::fill(const Layout &L) {
  row.assign(L.dropped.size(), 0);
  for (size_t c = 0; c < L.padded(); c++) {
    if (L.slot[c] == NOL) continue;
    u64 s[25], *r = &row[c * L.lanes];
    for (int i = 0; i < 25; i++) r[i] = s[i] = m.lane[50 * L.slot[c] + 2 * i];
    for (int i = 0; i < 18; i++)
      if (round_forward(s, i), i % 9 == 8) memcpy(r + 25 * (i / 9 + 1), s, 200);
  }
  for (auto &e : L.extra) row[e.first] = m.lane[e.second] & ~L.dropped[e.first];
}
K end_value(const Layout &L, const Witness &w, const EndClaim &e) {
  auto q = eq_table(e.r.data(), L.l);
  K v = 0;
  size_t m = std::max(L.unit, 1);
  for (size_t c = 0; c < L.padded(); c++) {
    K s = 0;
    for (int j = 0; j < L.lanes; j++)
      s ^= pick(&e.U[64 * (c % m * L.lanes + j)], w.row[c * L.lanes + j] & ~L.dropped[c * L.lanes + j]);
    v ^= mul(q[c / m], s);
  }
  for (size_t i = 0; i < e.lanes.size(); i++) v ^= pick(&e.late[64 * i], w.row[e.lanes[i]] & ~L.dropped[e.lanes[i]]);
  return v;
}

namespace {
// value at x of the quadratic with values a, b at 0, 1 and leading coefficient c
inline K quadratic(K a, K b, K c, K x) { return a ^ mul(x, a ^ b ^ c ^ mul(x, c)); }
void fold_rows(K *t, size_t width, size_t rows, K r) { // rows is even
  K4 x = splat(r);
  for (size_t p = 0; 2 * p < rows; p++) {
    const K *a = t + 2 * p * width, *b = a + width;
    K *o = t + p * width;
#pragma omp parallel for if (width > 2000)
    for (size_t i = 0; i < width; i += 4) store4(o + i, load4(a + i) ^ mul4(x, load4(a + i) ^ load4(b + i)));
  }
}

// A part of the summand P(c), as the prover holds it while the calls are folded. Rows past its end are zero.
// For a pair of rows it gives the coefficients of X^2 and X^3; for four rows, of degree 2 in X and Y, the coefficient
// of X^2 at Y = 0, 1, of Y^2 at X = 0, 1, and of X^2 Y^2.
struct Part {
  size_t rows;
  virtual void totals(K *t) = 0;
  virtual void pairs(K *c2, K *c3) = 0;
  virtual void quads(K *d) = 0;
  virtual void fold(K r) = 0;
  virtual ~Part() {}
};
// differences of four rows a[0..3] for the five coefficients
template <class T> inline T difference(int k, T a, T b, T c, T d) {
  return k == 0 ? a ^ b : k == 1 ? c ^ d : k == 2 ? a ^ c : k == 3 ? b ^ d : a ^ b ^ c ^ d;
}

struct Bilinear : Part { // <P(c), Q(c)>
  size_t width;
  Big<K> P, Q;
  Bilinear(size_t n, size_t width) : width(width), P((n + 4) * width), Q((n + 4) * width) { rows = n; }
  void totals(K *t) override {
#pragma omp parallel for
    for (size_t c = 0; c < rows; c++) t[c] ^= dot(&P[c * width], &Q[c * width], width);
  }
  void pairs(K *c2, K *) override {
#pragma omp parallel for
    for (size_t p = 0; p < (rows + 1) / 2; p++) {
      Acc s;
      const K *a = &P[2 * p * width], *b = &Q[2 * p * width];
      for (size_t i = 0; i < width; i += 4) s.mac(load4(a + i) ^ load4(a + width + i), load4(b + i) ^ load4(b + width + i));
      c2[p] ^= sum4(s.get());
    }
  }
  void quads(K *d) override {
#pragma omp parallel for
    for (size_t p = 0; p < (rows + 3) / 4; p++) {
      Acc s[5];
      const K *a = &P[4 * p * width], *b = &Q[4 * p * width];
      for (size_t i = 0; i < width; i += 4) {
        K4 x[4], y[4];
        for (int k = 0; k < 4; k++) x[k] = load4(a + k * width + i), y[k] = load4(b + k * width + i);
        for (int k = 0; k < 5; k++) s[k].mac(difference(k, x[0], x[1], x[2], x[3]), difference(k, y[0], y[1], y[2], y[3]));
      }
      for (int k = 0; k < 5; k++) d[5 * p + k] ^= sum4(s[k].get());
    }
  }
  void fold(K r) override {
    size_t n = (rows + 1) / 2;
    for (auto t : {P.p, Q.p}) fold_rows(t, width, 2 * n, r), memset(t + n * width, 0, 48 * width);
    rows = n;
  }
};

// <U, gates(c)> for weights that all calls share. The first two rounds run on bits.
struct Shared : Part {
  const Gates &g;
  const K *U;
  int skip_from, skip_to; // left factors that another part handles
  const Trace *trace;
  int d, stage = 0;
  size_t calls, width;
  K first;
  Big<K> table, X; // subset sums of U by bytes; the folded operands
  vector<K> cache;
  Shared(int d, const K *U, const Trace *trace, size_t n, bool top)
      : g(gates_of(d)), U(U), skip_from(top ? 30 : 0), skip_to(top ? 45 : 0), trace(trace), d(d), calls(n),
        width(64 * g.operands), table(size_t(g.gates) * 2048) {
    rows = n;
#pragma omp parallel for
    for (int b = 0; b < 8 * g.gates; b++) {
      K *t = &table[256 * b];
      for (int k = 0; k < 8; k++)
        for (int i = 0; i < 1 << k; i++) t[(1 << k) + i] = t[i] ^ U[8 * b + k];
    }
  }
  K weigh(int gate, u64 m) const {
    K s = 0;
    for (int b = 0; b < 8; b++, m >>= 8) s ^= table[2048 * gate + 256 * b + (m & 255)];
    return s;
  }
  void totals(K *t) override {
#pragma omp parallel for
    for (size_t c = 0; c < calls; c++)
      for (int u = 0; u < g.gates; u++)
        if (!skip_to || u < 50 || u >= 75) t[c] ^= weigh(u, trace[c].gate[d][u]);
  }
  void bit_quads() {
    cache.assign(5 * ((calls + 3) / 4), 0);
#pragma omp parallel for
    for (size_t p = 0; p < (calls + 3) / 4; p++)
      for (int k = 0; k < 5; k++) {
        u64 x[135];
        const Trace *t = trace + 4 * p;
        for (int i = 0; i < g.operands; i++) x[i] = difference(k, t[0].op[d][i], t[1].op[d][i], t[2].op[d][i], t[3].op[d][i]);
        K s = 0;
        for (int a = 0; a < int(g.left.size()); a++)
          if (a < skip_from || a >= skip_to)
            for (auto &r : g.right[a]) s ^= weigh(r.gate, x[g.left[a]] & x[r.operand]);
        cache[5 * p + k] = s;
      }
  }
  K form(const K *x) const {
    Acc s;
    for (int a = 0; a < int(g.left.size()); a++)
      if (a < skip_from || a >= skip_to)
        for (int z = 0; z < 64; z += 4) {
          Acc b;
          for (auto &r : g.right[a]) b.mac(load4(U + 64 * r.gate + z), load4(x + 64 * r.operand + z));
          s.mac(load4(x + 64 * g.left[a] + z), b.get());
        }
    return sum4(s.get());
  }
  template <class F> void each(size_t n, int m, F f) { // f(p, k, buffer) for p < n, k < m
#pragma omp parallel
    {
      Big<K> b(width);
#pragma omp for schedule(dynamic)
      for (size_t i = 0; i < n * m; i++) f(i / m, i % m, b.p);
    }
  }
  void pairs(K *c2, K *) override {
    if (stage == 0) {
      bit_quads();
      for (size_t p = 0; p < (rows + 1) / 2; p++) c2[p] ^= cache[5 * (p / 2) + p % 2];
    } else if (stage == 1)
      for (size_t p = 0; p < (rows + 1) / 2; p++) c2[p] ^= quadratic(cache[5 * p + 2], cache[5 * p + 3], cache[5 * p + 4], first);
    else
      each((rows + 1) / 2, 1, [&](size_t p, int, K *b) {
        const K *a = &X[2 * p * width];
        for (size_t i = 0; i < width; i += 4) store4(b + i, load4(a + i) ^ load4(a + width + i));
        c2[p] ^= form(b);
      });
  }
  void quads(K *o) override {
    if (stage == 0) {
      bit_quads();
      for (size_t i = 0; i < cache.size(); i++) o[i] ^= cache[i];
    } else
      each((rows + 3) / 4, 5, [&](size_t p, int k, K *b) {
        const K *a = &X[4 * p * width];
        for (size_t i = 0; i < width; i += 4)
          store4(b + i, difference(k, load4(a + i), load4(a + width + i), load4(a + 2 * width + i), load4(a + 3 * width + i)));
        o[5 * p + k] ^= form(b);
      });
  }
  void fold(K r) override {
    size_t n = (rows + 1) / 2;
    if (stage == 0) first = r;
    if (stage == 1) {
      K x[2] = {first, r}, t[16] = {};
      auto e = eq_table(x, 2);
      for (int i = 1; i < 16; i++) t[i] = t[i & (i - 1)] ^ e[__builtin_ctz(i)];
      X.reset((n + 4) * width);
#pragma omp parallel for
      for (size_t p = 0; p < n; p++)
        for (int i = 0; i < g.operands; i++) {
          const Trace *c = trace + 4 * p;
          u64 a = c[0].op[d][i], b = c[1].op[d][i], u = c[2].op[d][i], w = c[3].op[d][i];
          K *o = &X[p * width + 64 * i];
          for (int z = 0; z < 64; z++) o[z] = t[(a >> z & 1) | (b >> z & 1) << 1 | (u >> z & 1) << 2 | (w >> z & 1) << 3];
        }
    }
    if (stage > 1) fold_rows(X.p, width, 2 * n, r), memset(&X[n * width], 0, 48 * width);
    stage++, rows = n;
  }
};

// The top layer's gates on Out, whose weights T_c differ from call to call: degree 3.
struct Varying : Part {
  Big<K> T, B, G; // weights, inputs of chi, and gates
  Varying(const Trace *trace, size_t n) : T((n + 2) * 1600), B((n + 2) * 1600), G((n + 2) * 1600) {
    rows = n;
#pragma omp parallel for
    for (size_t c = 0; c < n; c++)
      for (int i = 0; i < 1600; i++)
        B[1600 * c + i] = trace[c].op[6][50 + i / 64] >> i % 64 & 1, G[1600 * c + i] = trace[c].gate[6][50 + i / 64] >> i % 64 & 1;
  }
  void totals(K *t) override {
#pragma omp parallel for
    for (size_t c = 0; c < rows; c++) t[c] ^= dot(&T[1600 * c], &G[1600 * c], 1600);
  }
  Big<K> lead;
  void pairs(K *c2, K *c3) override {
    if (!lead.p) lead.reset((rows / 2 + 1) * 1600);
#pragma omp parallel for
    for (size_t p = 0; p < (rows + 1) / 2; p++) {
      Acc two, three;
      const K *t = &T[3200 * p], *b = &B[3200 * p], *g = &G[3200 * p];
      for (int i = 0; i < 1600; i += 4) {
        int j = i / 320 * 320 + (i + 64) % 320, k = i / 320 * 320 + (i + 128) % 320;
        K4 o2 = mul4(load4(b + j) ^ load4(b + 1600 + j), load4(b + k) ^ load4(b + 1600 + k));
        K4 t0 = load4(t + i), t1 = t0 ^ load4(t + 1600 + i);
        store4(&lead[1600 * p + i], o2);
        three.mac(t1, o2), two.mac(t0, o2), two.mac(t1, xor3(load4(g + i), load4(g + 1600 + i), o2));
      }
      c2[p] ^= sum4(two.get()), c3[p] ^= sum4(three.get());
    }
  }
  void quads(K *) override { abort(); }
  void fold(K r) override {
    size_t n = (rows + 1) / 2;
    for (auto t : {T.p, B.p, G.p}) fold_rows(t, 1600, 2 * n, r), memset(t + n * 1600, 0, 16 * 1600);
#pragma omp parallel for
    for (size_t p = 0; p < n; p++) axpy(&G[1600 * p], r ^ sqr(r), &lead[1600 * p], 1600);
    rows = n;
  }
};

// o[z] += w map(bit z of a half)
inline void spread(const Layout &L, K *o, K w, u32 map, u32 half) {
  u64 m = L.need[2 * map + half];
  if (!m) return;
  int from = __builtin_ctzll(m) & ~3, to = (67 - __builtin_clzll(m)) & ~3;
  axpy(o + from, w, &L.g.mp[128 * map + 64 * half + from], to - from);
}
inline K present(const vector<K> &e, int n) {
  K s = 0;
  for (int c = 0; c < n; c++) s ^= e[c];
  return s;
}

// The weights on the program's values. Constants move into v.
struct Rider {
  const Layout &L;
  const Program &g;
  const Machine &pub;
  const vector<K> &nu;
  K &v;
  vector<K> om, coefficient; // by place
  size_t views;              // the place of the first view
  Rider(const Layout &L, const Machine &pub, const vector<K> &nu, K &v) : L(L), g(L.g), pub(pub), nu(nu), v(v), coefficient(g.kc) {
    views = L.early.size();
    for (auto &s : L.sums) views += s.size();
    om.resize(views + L.views.size());
    for (u32 x : L.coefficients) coefficient.push_back(pub.wire[x]);
    for (size_t i = 0; i < L.zero.size(); i++) om[L.place_of[L.zero[i]]] ^= nu[i];
    pull(8);
  }
  void add(u32 at, __m128i x) { *(__m128i *)&om[at] ^= x; }
  // om[to(i)] += o from(i) for i < n, four at a time
  template <class F, class G> void scatter(K o, u32 n, F to, G from) {
    u32 i = 0;
    for (K4 x = splat(o); i + 4 <= n; i += 4) {
      K4 y = _mm512_inserti32x4(_mm512_castsi128_si512(toX(from(i))), toX(from(i + 1)), 1);
      y = mul4(x, _mm512_inserti32x4(_mm512_inserti32x4(y, toX(from(i + 2)), 2), toX(from(i + 3)), 3));
      add(to(i), _mm512_castsi512_si128(y)), add(to(i + 1), _mm512_extracti32x4_epi32(y, 1));
      add(to(i + 2), _mm512_extracti32x4_epi32(y, 2)), add(to(i + 3), _mm512_extracti32x4_epi32(y, 3));
    }
    for (; i < n; i++) add(to(i), toX(mul(o, from(i))));
  }
  void pull(int list) { // the sums of layer list, or for 8 those that feed no product
    for (const u32 *p = L.code[list].data(), *end = p + L.code[list].size(); p < end;) {
      K o = om[p[0]], c = 0;
      u32 plain = p[1], scaled = p[2], fixed = p[3];
      p += 4;
      for (u32 j = 0; j < plain; j++) add(p[j], toX(o));
      p += plain;
      scatter(o, scaled, [&](u32 j) { return p[2 * j]; }, [&](u32 j) -> const K & { return coefficient[p[2 * j + 1]]; });
      p += 2 * scaled;
      for (u32 j = 0; j < fixed; j++, p += 2) c ^= mul(coefficient[p[0]], coefficient[p[1]]);
      if (fixed) v ^= mul(o, c);
    }
  }
  void clear_last() { std::fill(om.begin() + views - L.sums[0].size(), om.end(), 0); } // sums of depth 0, and views
  template <class F> void forms(F f) { // every linear form with its weight
    for (size_t i = 0; i < L.rows.size(); i++) f(L.rows[i], nu[L.zero.size() + i]);
    for (size_t i = 0; i < L.views.size(); i++) f(L.view_form[i], om[views + i]);
  }
  // the prover's left factors and weighted right sums of a stage, width of them at a point of the cube
  void load(const Stage &S, const Witness &w, const vector<K> &over, size_t width, Bilinear &b) {
#pragma omp parallel for schedule(dynamic, 64)
    for (size_t e = 0; e < S.left.size(); e++) {
      K s = 0;
      for (u32 i = S.first[e]; i < S.first[e + 1]; i++) s ^= mul(om[S.owner_at[i]], w.m.wire[S.right[i]]);
      b.P[e] = w.m.wire[S.left[e]], b.Q[e] = mul(s, over[e / width]);
    }
  }
  void substitute(const Stage &S, const vector<K> &after, const vector<K> &ratio, size_t width, const K *alpha, const K *beta) {
    for (size_t e = 0; e < S.left.size(); e++) {
      K b = mul(ratio[e / width], beta[e % width]);
      const u32 *right = &S.right_at[S.first[e]], *owner = &S.owner_at[S.first[e]];
      add(S.left_at[e], toX(mul(after[e / width], alpha[e % width])));
      scatter(b, S.first[e + 1] - S.first[e], [&](u32 j) { return right[j]; }, [&](u32 j) -> const K & { return om[owner[j]]; });
    }
  }
  // puts a form's weights into the part of the end claim that is not a product
  vector<u32> at;
  void late(EndClaim &e, const Form &f, K o) {
    if (at.empty()) at.resize(L.dropped.size(), NOL), e.late.reserve(64 * L.padded() * (25 + L.Z));
    v ^= mul(o, L.value(pub, f));
    for (auto &t : f.terms) {
      u32 &p = at[t.call * L.lanes + t.j];
      if (p == NOL) p = e.lanes.size(), e.lanes.push_back(t.call * L.lanes + t.j), e.late.resize(64 * p + 64);
      spread(L, &e.late[64 * p], o, t.map, t.half);
    }
  }
  void close(EndClaim &e) {
    for (size_t i = 0; i < e.lanes.size(); i++)
      if (u32 p = e.lanes[i], j = p % L.lanes; j < W1) v ^= pick(&e.late[64 * i], pub.lane[50 * L.slot[p / L.lanes] + 2 * j] & L.dropped[p]);
    e.v = v;
  }
};
vector<Trace> traces(const Layout &L, const Witness *w) {
  vector<Trace> t(w ? L.padded() + 4 : 0);
#pragma omp parallel for
  for (size_t c = 0; c < t.size(); c++)
    if (c < L.padded())
      t[c].run(&w->row[c * L.lanes], L.slot[c] != NOL);
    else
      memset(&t[c], 0, sizeof(Trace));
  return t;
}
vector<K> inverses(const vector<K> &tau, vector<K> e) {
  for (K t : tau)
    if (t < 2) throw Refuse("a coordinate of tau is 0 or 1");
  return inv_many(e.data(), e.size()), e;
}

// The rounds E on all bits of c. Returns r.
vector<K> fold_calls(Channel &ch, const vector<K> &tau, int degree, bool paired, vector<Part *> parts, K &v) {
  int l = tau.size();
  vector<K> r, T, c2, c3;
  if (ch.prover) {
    T.assign(size_t(1) << l, 0);
    for (auto p : parts) p->totals(T.data());
  }
  for (int b = 0; b < l;) {
    size_t n = size_t(1) << (l - b);
    if (paired && degree == 2 && b + 1 < l) {
      K h[9] = {}; // h[i + 3 j], first the values at 0, 1, infinity and then the coefficients of X^i Y^j
      if (ch.prover) {
        auto e = eq_table(&tau[b + 2], l - b - 2);
        c2.assign(5 * n / 4, 0);
        for (auto p : parts) p->quads(c2.data());
        for (size_t p = 0; p < n / 4; p++) {
          K *t = &T[4 * p], *d = &c2[5 * p], a[9] = {t[0], t[1], d[0], t[2], t[3], d[1], d[2], d[3], d[4]};
          axpy(h, e[p], a, 9);
        }
        for (int i = 0; i < 3; i++) h[3 * i + 1] ^= h[3 * i] ^ h[3 * i + 2];
        for (int i = 0; i < 3; i++) h[3 + i] ^= h[i] ^ h[6 + i];
      }
      K x = ch.round(h + 1, 8, 10, 1)[0], y = sqr(sqr(x)), px[3] = {1, x, sqr(x)}, py[3] = {1, y, sqr(y)};
      for (int i = 1; i < 9; i++)
        v ^= mul(h[i], mul(px[i % 3], py[i / 3]) ^ mul(i % 3 ? tau[b] : 1, i / 3 ? tau[b + 1] : 1));
      if (ch.prover) {
        for (size_t p = 0; p < n / 4; p++) {
          K *t = &T[4 * p], *d = &c2[5 * p];
          T[p] = quadratic(quadratic(t[0], t[1], d[0], x), quadratic(t[2], t[3], d[1], x), quadratic(d[2], d[3], d[4], x), y);
        }
        for (auto p : parts) p->fold(x), p->fold(y);
      }
      r.push_back(x), r.push_back(y), b += 2;
      continue;
    }
    K h[4] = {};
    if (ch.prover) {
      auto e = eq_table(&tau[0] + b + 1, l - b - 1);
      c2.assign(n / 2, 0), c3.assign(n / 2, 0);
      for (auto p : parts) p->pairs(c2.data(), c3.data());
      for (size_t p = 0; p < n / 2; p++) h[1] ^= mul(e[p], T[2 * p] ^ T[2 * p + 1]);
      h[2] = dot(e.data(), c2.data(), n / 2), h[3] = dot(e.data(), c3.data(), n / 2), h[1] ^= h[2] ^ h[3];
    }
    K x = ch.round(h + 1, degree, degree, 1)[0], p = 1;
    for (int j = 1; j <= degree; j++) p = mul(p, x), v ^= mul(p ^ tau[b], h[j]);
    if (ch.prover) {
      K cube = mul(x, sqr(x)) ^ x;
      for (size_t p = 0; p < n / 2; p++) T[p] = quadratic(T[2 * p], T[2 * p + 1], c2[p], x) ^ mul(cube, c3[p]);
      for (auto p : parts) p->fold(x);
    }
    r.push_back(x), b++;
  }
  return r;
}
} // namespace

void halve(Channel &ch, K *A, K *B, size_t n, int rounds, bool paired, K &v, vector<K> &xs, vector<K> &xi) {
  for (int b = 0; b < rounds;) {
    int k = paired && b + 1 < rounds ? 4 : 2, m = k == 4 ? 9 : 3; // c[i + 3 j]: the coefficient of x^(i-1) y^(j-1)
    K c[9] = {};
    for (size_t p = 0; A && p < n; p += k)
      for (int i = 0; i < k; i++)
        for (int j = 0; j < k; j++)
          if (i != j) c[1 + (i & 1) - (j & 1) + (k / 4) * 3 * (1 + i / 2 - j / 2)] ^= mul(A[p + i], B[p + j]);
    std::swap(c[m / 2], c[m - 1]);
    K x = ch.round(c, m - 1, k == 4 ? 10 : 2, 1)[0];
    if (!x) throw Refuse("zero challenge");
    c[m - 1] = c[m / 2], c[m / 2] = 0;
    K y = inv(x), px[3] = {y, 1, x}, py[3] = {sqr(sqr(y)), 1, sqr(sqr(x))};
    for (int i = 0; i < m; i++) v ^= mul(c[i], k == 4 ? mul(px[i % 3], py[i / 3]) : px[i]);
    for (int s = 0; s < k / 2; s++, n /= 2, b++) {
      K u = s ? py[2] : x, w = s ? py[0] : y;
      xs.push_back(u), xi.push_back(w);
      for (size_t p = 0; A && p < n / 2; p++) A[p] = A[2 * p] ^ mul(u, A[2 * p + 1]), B[p] = B[2 * p] ^ mul(w, B[2 * p + 1]);
    }
  }
}
void sumcheck(Channel &ch, K *A, K *B, size_t n, size_t stride, int rounds, bool paired, K &v, vector<K> &r) {
  vector<K> s(stride), t(stride);
  auto cross = [&](size_t p, int m) { // inner product of the sums of the rows p + i, i in m
    std::fill(s.begin(), s.end(), 0), std::fill(t.begin(), t.end(), 0);
    for (int i = 0; i < 4; i++)
      for (size_t k = 0; m >> i & 1 && k < stride; k++) s[k] ^= A[(p + i) * stride + k], t[k] ^= B[(p + i) * stride + k];
    return dot(s.data(), t.data(), stride);
  };
  auto fold = [&](K x) {
    for (size_t p = 0; A && p < n / 2; p++)
      for (K *q : {A, B})
        for (size_t k = 0; k < stride; k++)
          q[p * stride + k] = q[2 * p * stride + k] ^ mul(x, q[2 * p * stride + k] ^ q[(2 * p + 1) * stride + k]);
    n /= 2, r.push_back(x);
  };
  for (int b = 0; b < rounds;)
    if (paired && b + 1 < rounds) { // the coefficient of X Y follows from v
      static const int mask[9] = {1, 2, 3, 4, 8, 12, 5, 10, 15};
      K h[9] = {};
      for (size_t p = 0; A && p < n; p += 4)
        for (int i = 0; i < 9; i++) h[i] ^= cross(p, mask[i]);
      for (int i = 0; i < 3; i++) h[3 * i + 1] ^= h[3 * i] ^ h[3 * i + 2];
      for (int i = 0; i < 3; i++) h[3 + i] ^= h[i] ^ h[6 + i];
      h[4] = h[8];
      K x = ch.round(h, 8, 10, 1)[0], y = sqr(sqr(x)), px[3] = {1, x, sqr(x)}, py[3] = {1, y, sqr(y)};
      h[8] = h[4], h[4] = v ^ h[5] ^ h[7] ^ h[8], v = 0;
      for (int i = 0; i < 9; i++) v ^= mul(h[i], mul(px[i % 3], py[i / 3]));
      fold(x), fold(y), b += 2;
    } else {
      K h[2] = {};
      for (size_t p = 0; A && p < n; p += 2) h[0] ^= cross(p, 1), h[1] ^= cross(p, 3);
      K x = ch.round(h, 2, 2, 1)[0];
      v = h[0] ^ mul(x, v ^ h[1] ^ mul(x, h[1]));
      fold(x), b++;
    }
}

EndClaim front(const Layout &L, const Machine &pub, const Witness *w, Channel &ch, bool paired) {
  const Prog &g = L.g;
  int l = L.l;
  auto nothing = [](K &) {};
  vector<Trace> trace = traces(L, w);
  // step 0
  auto coins = ch.expand(32, l + 6 + L.weight_bits);
  vector<K> tau(&coins[0], &coins[l]), lambda = monomials(&coins[l + 1], 5), nu = monomials(&coins[0] + l + 6, L.weight_bits);
  K v = 0;
  Rider R(L, pub, nu, v);
  auto forms = [&](auto f) { R.forms(f); };
  vector<K> U(64 * 185), below(64 * 185), op(64 * 135);
  for (int t = 0; t < 2; t++) {
    for (int i = 0; i < 1600; i++) {
      int bit = 1600 * t + i;
      U[bit] = bit % 128 ? times_x(U[bit - 1]) : mul(coins[l], lambda[bit / 128]);
    }
    linear_generic(&U[1600 * t], &U[4800 + 1600 * t], true, true, nothing);
  }
  forms([&](const Form &f, K o) {
    for (auto &t : f.terms)
      if (t.out && !t.j) v ^= mul(o, apply_map(g, t.map, K(RC[23]) << 64 * t.half));
  });
  vector<K> r, W;
  for (int d = 6; d >= 1; d--) {
    auto &G = gates_of(d);
    auto &S = L.stage[d];
    R.pull(d);
    vector<K> before = eq_table(tau.data(), l), over = inverses(tau, before);
    K rc = 0;
    for (int s = 0; s < 3 - (d == 6); s++) rc ^= pick(&U[1600 * s], RC[forward_round(s, d)]);
    v ^= mul(rc, present(before, L.N));
    if (d == 1) R.pull(0), forms([&](const Form &f, K o) { v ^= mul(o, L.value(pub, f)); });
    std::unique_ptr<Shared> shared;
    std::unique_ptr<Varying> varying;
    std::unique_ptr<Bilinear> rider, views;
    vector<Part *> parts;
    int in = 64 * (25 + L.Z);
    if (w) {
      shared.reset(new Shared(d, U.data(), trace.data(), L.padded(), d == 6)), parts.push_back(shared.get());
      rider.reset(new Bilinear(S.calls(), WIDTH)), parts.push_back(rider.get());
      R.load(S, *w, over, WIDTH, *rider);
      if (d == 6) {
        varying.reset(new Varying(trace.data(), L.padded())), parts.push_back(varying.get());
        forms([&](const Form &f, K o) {
          for (auto &t : f.terms)
            if (t.out) spread(L, &varying->T[1600 * t.call + 64 * t.j], mul(o, over[t.call]), t.map, t.half);
        });
      }
      if (d == 1) {
        views.reset(new Bilinear(L.padded(), in)), parts.push_back(views.get());
        forms([&](const Form &f, K o) {
          for (auto &t : f.terms)
            if (!t.out) spread(L, &views->P[in * t.call + 64 * (t.j < W1 ? t.j : t.j - 50)], mul(o, over[t.call]), t.map, t.half);
        });
#pragma omp parallel for
        for (size_t c = 0; c < L.padded(); c++)
          for (int i = 0; i < in; i++) views->Q[in * c + i] = w->row[c * L.lanes + i / 64 + (i < 1600 ? 0 : 50)] >> i % 64 & 1;
      }
    }
    r = fold_calls(ch, tau, d == 6 ? 3 : 2, paired, parts, v);
    vector<K> after = eq_table(r.data(), l), ratio(after.size());
    for (size_t c = 0; c < after.size(); c++) ratio[c] = mul(after[c], over[c]);
    // the weights on outputs (d = 6) or on inputs and extra lanes (d = 1), folded over the calls
    auto gather = [&](bool out, K *o) {
      vector<K> sum(L.groups[out].size());
      forms([&](const Form &f, K x) {
        for (auto &t : f.terms)
          if (t.out == out) sum[t.group] ^= mul(x, ratio[t.call]);
      });
      for (size_t i = 0; i < sum.size(); i++) spread(L, o + 64 * L.groups[out][i][0], sum[i], L.groups[out][i][1], L.groups[out][i][2]);
    };
    if (d == 6) gather(true, &U[3200]);
    if (d == 1) W.assign(64 * L.lanes, 0), gather(false, W.data());
    int n = G.left.size(), tail = (n + 5 + 15) / 16;
    vector<K> A, B, x, xi;
    if (w) {
      A.assign(1024 * tail, 0), B = A;
      K *X = shared->X.p;
      if (d == 6) memcpy(X + 3200, varying->B.p, 16 * 1600);
      for (int a = 0; a < n; a++) {
        memcpy(&A[64 * a], X + 64 * G.left[a], 1024);
        for (auto &t : G.right[a])
          for (int z = 0; z < 64; z++) B[64 * a + z] ^= mul(U[64 * t.gate + z], X[64 * t.operand + z]);
      }
      if (S.left.size()) memcpy(&A[64 * n], rider->P.p, 16 * WIDTH), memcpy(&B[64 * n], rider->Q.p, 16 * WIDTH);
    }
    halve(ch, w ? A.data() : nullptr, B.data(), 1024 * tail, 10, paired, v, x, xi);
    A.resize(tail);
    auto rho = ch.round(A.data(), tail, paired ? 128 : 1, paired ? 1 : tail);
    for (int i = 1; paired && i < tail; i++) rho.push_back(sqr(rho[i - 1]));
    v ^= dot(rho.data(), A.data(), tail);
    vector<K> alpha(1024 * tail), beta(1024 * tail), tx = monomials(x.data(), 10), ti = monomials(xi.data(), 10);
    for (int t = 0; t < tail; t++) axpy(&alpha[1024 * t], rho[t], tx.data(), 1024), axpy(&beta[1024 * t], A[t], ti.data(), 1024);
    std::fill(op.begin(), op.end(), 0);
    for (int a = 0; a < n; a++)
      for (int z = 0; z < 64; z += 4) {
        K *o = &op[64 * G.left[a] + z];
        store4(o, load4(o) ^ load4(&alpha[64 * a + z]));
        for (auto &t : G.right[a])
          o = &op[64 * t.operand + z], store4(o, load4(o) ^ mul4(load4(&beta[64 * a + z]), load4(&U[64 * t.gate + z])));
      }
    if (d == 1) R.clear_last(); // what follows is the late part of the weights, which only products in stage 1 give
    R.substitute(S, after, ratio, WIDTH, &alpha[64 * n], &beta[64 * n]);
    pull_layer(d, op.data(), U.data(), below.data(), nothing);
    if (d & 1) {
      rc = pick(&op[4800], RC[backward_round(0, d)]) ^ pick(&op[6400], RC[backward_round(1, d)]);
      v ^= mul(rc, present(after, L.N));
    }
    U.swap(below), tau = r;
    if (d > 1) continue;
    for (int i = 0; i < 4800; i++) W[i] ^= U[i];
    for (auto &b : L.constant_bits) {
      K s = 0;
      for (u32 c : b.second) s ^= after[c];
      v ^= mul(s, pick(&W[64 * b.first.first], b.first.second));
    }
    for (auto [c, j] : L.public_bits)
      v ^= mul(after[c], pick(&W[64 * j], pub.lane[50 * L.slot[c] + 2 * j] & L.dropped[c * L.lanes + j]));
  }
  EndClaim e{r, W, v};
  R.pull(0);
  for (size_t i = 0; i < L.views.size() && L.opt.first_stage; i++)
    if (K o = R.om[R.views + i]) R.late(e, L.view_form[i], o);
  return R.close(e), e;
}

namespace {
// The unit option's summand: sum_s Y_s B_s, with Y_s a pack of 128 left factors and B_s = sum_k W_k r_k, for the
// gates k with those left factors, their weights W_k and their right factors r_k.
struct Packed : Part {
  size_t symbols, terms; // of a unit
  vector<u32> first;     // lanes of terms, by symbol
  Big<K> Y, B, lead, W, r;
  vector<u64> bits; // the right factors before the first fold
  bool folded = false;
  vector<K> linear;
  void totals(K *t) override {
    for (size_t i = 0; i < rows; i++) t[i] ^= linear[i] ^ dot(&Y[i * symbols], &B[i * symbols], symbols);
  }
  void pairs(K *c2, K *c3) override {
    for (size_t p = 0; p < rows / 2; p++) {
#pragma omp parallel for schedule(dynamic, 16)
      for (size_t s = 0; s < symbols; s++) {
        Acc a;
        K4 b = K4{};
        for (size_t t = first[s]; t < first[s + 1]; t++) {
          size_t at = 2 * p * terms + t;
          u64 m = folded ? 0 : bits[at] ^ bits[at + terms];
          for (int z = 0; z < 64; z += 4) {
            K4 d = load4(&W[64 * at + z]) ^ load4(&W[64 * (at + terms) + z]);
            if (folded)
              a.mac(d, load4(&r[64 * at + z]) ^ load4(&r[64 * (at + terms) + z]));
            else
              b = _mm512_mask_xor_epi64(b, _pdep_u32(m >> z & 15, 0x55) * 3, b, d);
          }
        }
        lead[p * symbols + s] = sum4(a.get() ^ b);
      }
      const K *y = &Y[2 * p * symbols], *b = &B[2 * p * symbols], *o = &lead[p * symbols];
      for (size_t s = 0; s < symbols; s++) {
        K d = y[s] ^ y[symbols + s];
        c3[p] ^= mul(d, o[s]), c2[p] ^= mul(y[s], o[s]) ^ mul(d, b[s] ^ b[symbols + s] ^ o[s]);
      }
    }
  }
  void quads(K *) override { abort(); }
  void fold(K x) override {
    fold_rows(Y.p, symbols, rows, x), fold_rows(B.p, symbols, rows, x), axpy(B.p, x ^ sqr(x), lead.p, rows / 2 * symbols);
    if (rows > 2) {
      fold_rows(W.p, 64 * terms, rows, x);
      if (folded)
        fold_rows(r.p, 64 * terms, rows, x);
      else {
        K t[4] = {0, 1 ^ x, x, 1};
        r.reset(rows / 2 * 64 * terms);
#pragma omp parallel for
        for (size_t i = 0; i < rows / 2 * terms; i++) {
          u64 a = bits[i / terms * 2 * terms + i % terms], b = bits[(i / terms * 2 + 1) * terms + i % terms];
          for (int z = 0; z < 64; z++) r[64 * i + z] = t[(a >> z & 1) | (b >> z & 1) << 1];
        }
      }
    }
    folded = true, rows /= 2;
  }
};
struct Powers { // conj[o][k] = (x^k)^(2^-o); dual is trace-dual to the basis x^k
  vector<K> conj;
  K dual[128], basis[128];
  Powers() : conj(128 * 128) {
    K trace = 0, col[128];
    for (int k = 0; k < 128; k++) {
      K a = basis[k] = K(1) << k, t = 0;
      for (int o = 0; o < 128; o++) conj[(128 - o) % 128 * 128 + k] = a, t ^= a, a = sqr(a);
      trace |= t << k;
    }
    for (int i = 0; i < 128; i++) {
      col[i] = 0;
      for (int j = 0; j < 128; j++) {
        K t = mul(basis[i], basis[j]) & trace;
        col[i] |= K(__builtin_parityll(u64(t) ^ u64(t >> 64))) << j;
      }
    }
    if (!invert_map(col, dual)) abort();
  }
};
} // namespace

EndClaim front_in_units(const Layout &L, const Machine &pub, const Witness *w, Channel &ch) {
  static const Powers T;
  int l = L.l, m = L.unit, units = 1 << l, packs = ceil_log2(38 * m);
  auto nothing = [](K &) {};
  vector<Trace> trace = traces(L, w);
  auto coins = ch.expand(32, l + 1 + packs + L.weight_bits);
  vector<K> tau(&coins[0], &coins[l]), lambda = monomials(&coins[l + 1], packs);
  vector<K> nu = monomials(&coins[0] + l + 1 + packs, L.weight_bits), first = eq_table(tau.data(), l), r;
  for (K &a : lambda) a = mul(a, coins[l]);
  K v = 0;
  Rider R(L, pub, nu, v);
  const size_t S = 64 * 185;
  auto present = [&](const vector<K> &e, int p) {
    K s = 0;
    for (int i = 0; i < units; i++) s ^= L.slot[i * m + p] != NOL ? e[i] : 0;
    return s;
  };
  auto start = [&](int p, K *u) {
    memset(u, 0, 16 * 4864);
    for (int j = 0; j < 38; j++) axpy(u + 128 * j, lambda[38 * p + j], T.basis, j < 37 ? 128 : 64);
    for (int i = 0; i < 1600; i++)
      if (!(L.read[25 * p + i / 64] >> i % 64 & 1)) u[3200 + i] = 0;
    for (int t = 0; t < 2; t++) linear_generic(u + 1600 * t, u + 4800 + 1600 * t, true, true, nothing);
  };
  struct Step { // what carries the weights of a call through layer d
    vector<K> before, after, alpha, beta;
    std::unique_ptr<WideMap> psi;
  } step[7];
  // from the weights u on the gates of call p in layer d to those below; returns the constants
  auto descend = [&](int d, int p, const K *u, K *below, K *op) {
    auto &G = gates_of(d);
    auto &Y = step[d];
    size_t n = G.left.size();
    K rc = 0;
    for (int s = 0; s < 3; s++) rc ^= pick(u + 1600 * s, RC[forward_round(s, d)]);
    rc = mul(rc, present(Y.before, p)), memset(op, 0, 1024 * G.operands);
    for (size_t a = 0; a < n; a++) {
      size_t s = (p * n + a) / 2, half = (p * n + a) % 2;
      alignas(64) K scale[64], t[64];
      axpy(op + 64 * G.left[a], Y.alpha[s], T.basis + 64 * half, 64);
      for (int z = 0; z < 64; z += 4) store4(scale + z, mul4(splat(Y.beta[s]), load4(T.dual + 64 * half + z)));
      for (auto &k : G.right[a]) {
        (*Y.psi)(u + 64 * k.gate, t, 64);
        K *o = op + 64 * k.operand;
        for (int z = 0; z < 64; z += 4) store4(o + z, load4(o + z) ^ mul4(load4(scale + z), load4(t + z)));
      }
    }
    pull_layer(d, op, u, below, nothing);
    if (d & 1) rc ^= mul(pick(op + 4800, RC[backward_round(0, d)]) ^ pick(op + 6400, RC[backward_round(1, d)]), present(Y.after, p));
    return rc;
  };
  Big<K> U(w ? m * S : 0), below(w ? m * S : 0); // the prover needs them layer by layer, the verifier only at the end
  for (int p = 0; w && p < m; p++) start(p, &U[p * S]);
  for (int d = 6; d >= 1; d--) {
    auto &G = gates_of(d);
    auto &St = L.stage[d];
    R.pull(d);
    vector<K> before = eq_table(tau.data(), l), over = inverses(tau, before);
    size_t n = G.left.size(), symbols = ((m * n + 1) / 2 + 3) & ~size_t(3), width = (((St.left.size() + units - 1) >> l) + 3) & ~size_t(3);
    struct Lane {
      u32 p, operand, gate, half;
    };
    vector<Lane> term;
    Packed P;
    K Q[128] = {};
    if (w) {
      for (size_t a = 0; a < 2 * symbols; a++) {
        if (a % 2 == 0) P.first.push_back(term.size());
        for (size_t k = 0; a < m * n && k < G.right[a % n].size(); k++)
          term.push_back({u32(a / n), u32(G.right[a % n][k].operand), u32(G.right[a % n][k].gate), u32(a % 2)});
      }
      P.first.push_back(term.size());
      P.rows = units, P.symbols = symbols, P.terms = term.size(), P.linear.assign(units, 0), P.bits.resize(units * term.size());
      P.Y.reset(units * symbols), P.B.reset(units * symbols), P.lead.reset(units * symbols), P.W.reset(units * 64 * term.size());
      vector<K> gram(128 * 128); // gram[c][j]: the sum of the right sums j over the packs whose bit c is set
#pragma omp parallel for schedule(dynamic)
      for (int job = 0; job < 8 * units; job++) {
        int i = job / 8;
        Big<K> g(128 * 128);
        K lin = 0;
        for (size_t s = job % 8; s < symbols; s += 8) {
          alignas(64) K b[128] = {};
          K y = 0;
          for (size_t a = 2 * s; a < 2 * s + 2 && a < m * n; a++) y |= K(trace[i * m + a / n].op[d][G.left[a % n]]) << 64 * (a % 2);
          for (size_t t = P.first[s]; t < P.first[s + 1]; t++) {
            u64 x = P.bits[i * term.size() + t] = trace[i * m + term[t].p].op[d][term[t].operand];
            const K *u = &U[term[t].p * S + 64 * term[t].gate];
            K *o = b + 64 * term[t].half;
            for (int z = 0; z < 64; z += 4)
              store4(o + z, _mm512_mask_xor_epi64(load4(o + z), _pdep_u32(x >> z & 15, 0x55) * 3, load4(o + z), load4(u + z)));
            lin ^= pick(u, x & u64(y >> 64 * term[t].half));
          }
          P.Y[i * symbols + s] = y;
          for (int h = 0; h < 2; h++)
            for (u64 x = y >> 64 * h; x; x &= x - 1) {
              K *o = &g[128 * (64 * h + __builtin_ctzll(x))];
              for (int j = 0; j < 128; j += 4) store4(o + j, load4(o + j) ^ load4(b + j));
            }
        }
        for (int p = job % 8; p < m; p += 8)
          for (int u = 0; u < G.gates; u++) lin ^= pick(&U[p * S + 64 * u], trace[i * m + p].gate[d][u]);
#pragma omp critical
        axpy(gram.data(), before[i], g.p, 128 * 128), P.linear[i] ^= lin;
      }
#pragma omp parallel for
      for (int t = 0; t < 128; t++) {
        K dual[128], a[128];
        for (int j = 0; j < 128; j++) dual[j] = sqr_n(T.dual[j], t);
        for (int c = 0; c < 128; c++) a[c] = dot(dual, &gram[128 * c], 128);
        Q[t] = dot(a, &T.conj[(128 - t) % 128 * 128], 128);
      }
    }
    K c[128] = {1}, b[128], image[128];
    auto shift = [&](K a, int o) { return pick(&T.conj[128 * o], u64(a)) ^ pick(&T.conj[128 * o + 64], u64(a >> 64)); };
    for (int h = 64; h; h /= 2) {
      K e = 0;
      for (int t = h; t < 2 * h; t++) e ^= Q[t];
      e = shift(e, h), b[h] = ch.round(&e, 1, 1, 1)[0], v ^= shift(e, 128 - h) ^ mul(b[h], e);
      for (int t = 0; w && t < h; t++) Q[t] ^= mul(b[h], shift(Q[t + h], h));
    }
    for (int h = 1; h < 128; h *= 2)
      for (int t = 0; t < h; t++) c[h + t] = mul(c[t], shift(b[h], t));
    memset(image, 0, sizeof image);
    for (int o = 0; o < 128; o++) axpy(image, c[o], &T.conj[128 * o], 128);
    WideMap phi(image);
    vector<K> scaled(128 * units); // phi(eq(tau, i) x^k)
    for (int i = 0; i < units; i++) axpy(&scaled[128 * i], before[i], T.basis, 128);
    phi(scaled.data(), scaled.data(), scaled.size());
    std::unique_ptr<Bilinear> rider;
    vector<Part *> parts;
    if (w) {
      for (int i = 0; i < units; i++) {
        memset(image, 0, sizeof image), axpy(image, over[i], &scaled[128 * i], 128);
        WideMap map(image);
#pragma omp parallel for schedule(dynamic, 16)
        for (size_t s = 0; s < symbols; s++) {
          K4 sum = K4{};
          for (size_t t = P.first[s]; t < P.first[s + 1]; t++) {
            K *o = &P.W[64 * (i * term.size() + t)];
            u64 x = P.bits[i * term.size() + t];
            map(&U[term[t].p * S + 64 * term[t].gate], o, 64);
            for (int z = 0; z < 64; z += 4) {
              K4 y = mul4(load4(o + z), load4(T.dual + 64 * term[t].half + z));
              store4(o + z, y), sum = _mm512_mask_xor_epi64(sum, _pdep_u32(x >> z & 15, 0x55) * 3, sum, y);
            }
          }
          P.B[i * symbols + s] = sum4(sum);
        }
      }
      rider.reset(new Bilinear(units, width)), R.load(St, *w, over, width, *rider), parts = {&P, rider.get()};
    }
    r = fold_calls(ch, tau, 3, false, parts, v);
    vector<K> after = eq_table(r.data(), l), ratio(units);
    memset(image, 0, sizeof image);
    for (int i = 0; i < units; i++) ratio[i] = mul(after[i], over[i]), axpy(image, ratio[i], &scaled[128 * i], 128);
    size_t used = (m * n + 1) / 2, length = used + width;
    int rounds = 0;
    while (size_t(5) << rounds < length) rounds++;
    size_t tail = (length + (size_t(1) << rounds) - 1) >> rounds;
    vector<K> A, B, x, xi;
    if (w) {
      A.assign(tail << rounds, 0), B = A;
      memcpy(&A[0], P.Y.p, 16 * used), memcpy(&B[0], P.B.p, 16 * used);
      memcpy(&A[used], rider->P.p, 16 * width), memcpy(&B[used], rider->Q.p, 16 * width);
    }
    halve(ch, w ? A.data() : nullptr, B.data(), tail << rounds, rounds, false, v, x, xi);
    A.resize(tail);
    auto rho = ch.round(A.data(), tail, 1, tail);
    v ^= dot(rho.data(), A.data(), tail);
    vector<K> alpha(tail << rounds), beta(tail << rounds), tx = monomials(x.data(), rounds), ti = monomials(xi.data(), rounds);
    for (size_t t = 0; t < tail; t++)
      axpy(&alpha[t << rounds], rho[t], tx.data(), tx.size()), axpy(&beta[t << rounds], A[t], ti.data(), ti.size());
    R.substitute(St, after, ratio, width, &alpha[used], &beta[used]);
    step[d] = {before, after, alpha, beta, std::make_unique<WideMap>(image)};
#pragma omp parallel if (w)
    {
      Big<K> op(64 * 135);
#pragma omp for
      for (int p = 0; p < (w ? m : 0); p++) {
        K c = descend(d, p, &U[p * S], &below[p * S], op.p);
#pragma omp critical
        v ^= c;
      }
    }
    std::swap(U.p, below.p), tau = r;
  }
  EndClaim e{r, vector<K>(size_t(64) * L.lanes * m), 0};
  Big<K> work(2 * S + 64 * 135);
  for (int p = 0; p < m; p++) {
    K *u = w ? &U[p * S] : work.p, *next = work.p + S;
    if (!w) start(p, u);
    for (int d = 6; d >= 1 && !w; d--) v ^= descend(d, p, u, next, work.p + 2 * S), std::swap(u, next);
    memcpy(&e.U[64 * L.lanes * p], u, 16 * 4800);
    for (int c = p; c < m * units; c += m)
      for (int j = 0; j < 25 && L.slot[c] != NOL; j++)
        if (u64 bits = pub.lane[50 * L.slot[c] + 2 * j] & L.dropped[c * L.lanes + j]) v ^= mul(step[1].after[c / m], pick(u + 64 * j, bits));
  }
  R.pull(0);
  R.forms([&](const Form &f, K o) { R.late(e, f, o); });
  for (auto &t : L.ties) R.late(e, t.form, mul(first[t.call / m], lambda[38 * (t.call % m) + 25 + t.pair]));
  return R.close(e), e;
}
} // namespace wrap
