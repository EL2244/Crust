// The commitment to an array over L, the pin, and the opening of one L-linear claim <B, array> = v
// (rows, samples, fold, residue and response, with the projected-quotient test).
#pragma once
#include <algorithm>
#include "hash.h"

namespace lp {
struct Shape {
  int k1, k2, q, samples;
  bool hash_first;
  int grind_fold = 5, grind_projection = 12, grind_points = 20, lg_columns = 16;
};
using Poly = vector<u16>;  // over F, lowest coefficient first

inline Poly poly_mul(const Poly& a, const Poly& b) {
  Poly c(a.size() + b.size() - 1);
  for (size_t i = 0; i < a.size(); i++)
    for (size_t j = 0; j < b.size(); j++) c[i + j] ^= fields().mul(a[i], b[j]);
  return c;
}
inline u16 poly_at(const u16* a, int n, u16 x) { u16 s = 0; while (n--) s = fields().mul(s, x) ^ a[n]; return s; }
inline L poly_at(const u16* a, int n, L x) { L s; while (n--) s = s * x + fields().embed(a[n]); return s; }
inline bool full_degree(L a) { return !(fields().up[6](a) == a); }  // degree 8 over F
// Row reduction over F. Returns the rank, and leaves the first 'cols' columns reduced.
inline int row_reduce(vector<Poly>& m, int cols) {
  const Fields& f = fields();
  int rank = 0;
  for (int c = 0; c < cols && rank < (int)m.size(); c++) {
    size_t p = rank;
    while (p < m.size() && !m[p][c]) p++;
    if (p == m.size()) continue;
    std::swap(m[p], m[rank]);
    u16 s = f.inv(m[rank][c]);
    for (u16& a : m[rank]) a = f.mul(a, s);
    for (size_t i = 0; i < m.size(); i++)
      if (u16 t = m[i][c]; t && (int)i != rank)
        for (size_t j = 0; j < m[i].size(); j++) m[i][j] ^= f.mul(t, m[rank][j]);
    rank++;
  }
  return rank;
}

struct Opening {
  Shape s;
  int J, per_row, data_rows, rows, blocks, groups, k, d, e0, hlen, width;
  vector<L> zeta;        // the points at which rows carry the array
  Poly M, Mminus;        // the product of their minimal polynomials, and the same without the first
  vector<Poly> basis;    // basis[8j + i] has the value beta^i at zeta[j] and 0 at the others
  vector<Scalar> basis_scalar;
  L Mminus_inv;
  Digest leaf_key = tag_key("lean payment proof leaf"), node_key[17];

  Opening(Shape shape, int entries) : s(shape) {
    const Fields& f = fields();
    J = s.k1 / 8; per_row = J * s.k2; data_rows = (entries + per_row - 1) / per_row; rows = data_rows + 5;
    blocks = rows / 32 + 1;  // the last entry of a leaf names its column
    groups = (rows + 7) / 8; k = s.k1 * s.k2 + s.q + 1; d = k - 1; e0 = s.q / s.k2 + 1; hlen = 2 * s.k1 - 1 + e0;
    width = s.samples + s.k2;
    if (s.k1 % 8 || J < 2 || s.k2 < 4 || blocks > 16) abort();
    M = Mminus = {1};
    for (int j = 0; j < J; j++) {
      zeta.push_back(f.power[1] + f.embed(j));
      vector<L> m = {ONE};
      L c = zeta[j];
      for (int i = 0; i < 8; i++, c = f.up[4](c)) {
        m.push_back(L());
        for (int t = i + 1; t >= 0; t--) m[t] = m[t] * c + (t ? m[t - 1] : L());
      }
      Poly p;
      for (L a : m) p.push_back(f.project(a));
      M = poly_mul(M, p);
      if (j) Mminus = poly_mul(Mminus, p);
    }
    vector<Poly> m(s.k1, Poly(2 * s.k1));  // row t: the values of Y^t at the zeta, then a unit vector
    for (int j = 0; j < J; j++) {
      L p = ONE;
      for (int t = 0; t < s.k1; t++, p *= zeta[j]) { L c = f.unpack(p); memcpy(&m[t][8 * j], &c, 16); m[t][s.k1 + t] = 1; }
    }
    if (row_reduce(m, s.k1) != s.k1) abort();
    for (auto& r : m) {
      basis.emplace_back(r.begin() + s.k1, r.end());
      for (u16 c : basis.back()) basis_scalar.emplace_back(c);
    }
    Mminus_inv = inverse(poly_at(Mminus.data(), Mminus.size(), zeta[0]));
    for (int h = 1; h <= 16; h++) node_key[h] = tag_key("lean payment proof node", h);
  }
  int capacity() const { return data_rows * per_row; }
  int entry(int row, int c, int j) const { return (row * s.k2 + c) * J + j; }

  // ---- the challenges, and the public tests on them ----
  struct Challenges {
    vector<L> xi, a, phi;      // samples; phi[e * samples + j] = a_j^e
    L zeta;
    vector<L> gamma;           // two lists of 'width' elements, then the matrix C
    u16 C[4];
    vector<u16> points;        // positions
  };
  L weight(const Challenges& c, int row, int j) const { return c.phi[row / 8 * s.samples + j] * fields().power[row % 8]; }
  void draw_samples(Transcript& t, Challenges& c) const {
    vector<L> raw(2 * s.samples);
    t.draw_ground(2, 0, raw.data(), 32 * s.samples, [&] {
      for (int j = 0; j < s.samples; j++) if (!full_degree(raw[j])) return false;
      if (!t.searches()) return true;
      vector<u128> seen;
      vector<L> conj(raw.begin(), raw.begin() + s.samples);
      for (int i = 0; i < 8; i++, fields().up[4].apply(conj.data(), conj.data(), s.samples)) for (L x : conj) seen.push_back(x.word());
      std::sort(seen.begin(), seen.end());
      for (int j = 0; j < s.samples; j++) if (raw[s.samples + j].zero()) return false;
      return std::adjacent_find(seen.begin(), seen.end()) == seen.end();
    });
    c.xi.assign(raw.begin(), raw.begin() + s.samples); c.a.assign(raw.begin() + s.samples, raw.end());
    c.phi.assign(groups * s.samples, ONE);
    for (int e = 1; e < groups; e++)
      for (int j = 0; j < s.samples; j++) c.phi[e * s.samples + j] = c.phi[(e - 1) * s.samples + j] * c.a[j];
  }
  bool fold_mask_unit(L zeta) const {  // psi_R is a unit of L[X]/(X^k2 + zeta)
    int n = s.k2;
    vector<L> psi(n);
    L p = ONE;
    for (int i = 0; i < s.k1 - 1; i++) { if (i == 8) psi[n - 3] = p; p *= zeta; }
    psi[n - 1] = p; psi[n - 2] = ONE;
    vector<vector<L>> m;
    for (int i = 0; i < n; i++) { m.push_back(psi); L top = psi[n - 1] * zeta; psi.insert(psi.begin(), top); psi.pop_back(); }
    for (int c = 0; c < n; c++) {
      int r = c;
      while (r < n && m[r][c].zero()) r++;
      if (r == n) return false;
      std::swap(m[r], m[c]);
      for (r = c + 1; r < n; r++) { L a = m[r][c], b = m[c][c]; for (int i = c; i < n; i++) m[r][i] = m[r][i] * b + m[c][i] * a; }
    }
    return true;
  }
  void draw_zeta(Transcript& t, Challenges& c) const {
    t.draw_ground(2, s.grind_fold, &c.zeta, 16, [&] { return full_degree(c.zeta) && (!t.searches() || fold_mask_unit(c.zeta)); });
  }
  void project(const Challenges& c, const L* u, int n, u16* out) const {  // gamma on the first n coordinates
    for (int l = 0; l < 2; l++) out[l] = fields().project(dot(&c.gamma[l * width], u, n));
  }
  bool covers_pin(const Challenges& c) const {  // condition (G)
    const Fields& f = fields();
    int n = 8 * s.samples, nb = (n + 31) / 32, rank = 0, l = s.samples;
    u16 det = f.inv(f.mul(c.C[0], c.C[3]) ^ f.mul(c.C[1], c.C[2]));
    vector<L> u[2], m[2], co(l);
    for (int i = 0; i < 2; i++)
      for (int j = 0; j < l; j++) u[i].push_back(weight(c, data_rows + 1 + i, j)), m[i].push_back(weight(c, data_rows + 3 + i, j));
    vector<V> pivots, v(nb);
    vector<int> column;
    for (int step = 0; step <= s.k1 * s.k2 && rank < n; step++)
      for (auto& w : u) {
        f.unpack.apply(w.data(), co.data(), l);
        std::fill(v.begin(), v.end(), _mm512_setzero_si512());
        for (int i = 0; i < n; i++) set_entry(v.data(), i, ((u16*)co.data())[i]);
        for (int p = 0; p < rank; p++)
          if (u16 a = get_entry(v.data(), column[p])) { Scalar sc(a); for (int b = 0; b < nb; b++) v[b] = sc.add(v[b], pivots[p * nb + b]); }
        int col = 0;
        while (col < n && !get_entry(v.data(), col)) col++;
        if (col < n) {
          Scalar sc(f.inv(get_entry(v.data(), col)));
          for (int b = 0; b < nb; b++) pivots.push_back(sc.add(_mm512_setzero_si512(), v[b]));
          column.push_back(col); rank++;
        }
        u16 g[2];
        project(c, w.data(), l, g);
        L m0 = f.embed(f.mul(det, f.mul(c.C[3], g[0]) ^ f.mul(c.C[1], g[1]))), m1 = f.embed(f.mul(det, f.mul(c.C[2], g[0]) ^ f.mul(c.C[0], g[1])));
        for (int j = 0; j < l; j++) w[j] = w[j] * c.xi[j] + m[0][j] * m0 + m[1][j] * m1;
      }
    return rank == n;
  }
  void draw_projection(Transcript& t, Challenges& c) const {
    c.gamma.resize(2 * width + 1);
    t.draw_ground(3, s.grind_projection, c.gamma.data(), 32 * width + 8, [&] {
      memcpy(c.C, &c.gamma[2 * width], 8);
      return fields().mul(c.C[0], c.C[3]) != fields().mul(c.C[1], c.C[2]) && (!t.searches() || covers_pin(c));
    });
  }
  vector<L> pole_inverses(const Challenges& c, const vector<u16>& points) const {  // 1/(x + xi_j), then 1/(x^k2 + zeta)
    const Fields& f = fields();
    vector<L> r;
    for (u16 p : points) {
      L x = f.embed(f.point[p]), xk = ONE;
      for (L xi : c.xi) r.push_back(x + xi);
      for (int i = 0; i < s.k2; i++) xk *= x;
      r.push_back(xk + c.zeta);
    }
    invert_all(r.data(), r.size());
    return r;
  }
  bool masks_solvable(const Challenges& c, const vector<L>& inv) const {  // T(x) is invertible at every point
    const Fields& f = fields();
    int l = s.samples;
    vector<L> m(2 * l), u(l);
    for (int i = 0; i < 2 * l; i++) m[i] = weight(c, data_rows + 3 + i / l, i % l);
    for (int p = 0; p < s.q; p++) {
      u16 T[2][2];
      for (int i = 0; i < 2; i++) {
        for (int j = 0; j < l; j++) u[j] = m[i * l + j] * inv[p * (l + 1) + j];
        project(c, u.data(), l, T[i]);
        T[i][0] ^= c.C[i]; T[i][1] ^= c.C[2 + i];
      }
      if (f.mul(T[0][0], T[1][1]) == f.mul(T[0][1], T[1][0])) return false;
    }
    return true;
  }
  bool full_rank(const vector<u16>& points) const {
    const Fields& f = fields();
    int b = s.k1 - (s.k2 <= s.q + 1 ? 7 : 8);
    vector<Poly> m;
    for (u16 p : points) {
      m.emplace_back();
      for (int i = 0; i < b; i++)
        for (int c = 3; c < s.k2; c++) m.back().push_back(f.ex[(u32)f.lg[f.point[p]] * (c + s.k2 * i) % 65535]);
    }
    return row_reduce(m, m[0].size()) == s.q;
  }
  bool distinct(vector<u16> p) const {
    std::sort(p.begin(), p.end());
    return p[0] && std::adjacent_find(p.begin(), p.end()) == p.end() && !(p.back() >> s.lg_columns);
  }
  void draw_points(Transcript& t, const Challenges& c, vector<u16>& points) const {
    points.resize(s.q);
    t.draw_ground(4, s.grind_points, points.data(), 2 * s.q, [&] {
      for (u16& p : points) p &= (1u << s.lg_columns) - 1;
      return distinct(points) && (!t.searches() || (masks_solvable(c, pole_inverses(c, points)) && full_rank(points)));
    });
  }

  // ---- arrays and rows ----
  // Adds to out[c + k2 t] (a vector over rows) coefficient t of the polynomial that carries the entries (row, c, .).
  void interpolate(const L* array, int nrows, V* out) const {
    vector<L> co(nrows * per_row);
    fields().unpack.apply(array, co.data(), co.size());
    vector<V> u(blocks);
    for (int c = 0; c < s.k2; c++)
      for (int ji = 0; ji < s.k1; ji++) {
        for (int i = 0; i < nrows; i++) set_entry(u.data(), i, ((u16*)&co[entry(i, c, 0)])[ji]);
        for (int t = 0; t < s.k1; t++)
          for (int b = 0; b < blocks; b++) { V& o = out[(c + s.k2 * t) * blocks + b]; o = basis_scalar[ji * s.k1 + t].add(o, u[b]); }
      }
  }
  // psi[i * k2 + c] is the coefficient of theta^c in the claim's weight for row i <= data_rows.
  vector<L> claim_weights(const L* B, L zeta) const {
    const Fields& f = fields();
    vector<L> psi((data_rows + 1) * s.k2), co(B, B + capacity()), part(data_rows * s.k2);
    f.unpack.apply(co.data(), co.data(), co.size());
    for (int j = 0; j < J; j++) {
      L image[128];
      for (int i = 0; i < 8; i++) {
        L at = poly_at(basis[8 * j + i].data(), s.k1, zeta);
        for (int b = 0; b < 16; b++) image[16 * i + b] = at * f.embed(1 << b);
      }
      for (size_t e = 0; e < part.size(); e++) part[e] = co[e * J + j];
      LinearMap(image).apply(part.data(), part.data(), part.size());
      for (size_t e = 0; e < part.size(); e++) psi[e - e % s.k2 + s.k2 - 1 - e % s.k2] += part[e];
    }
    L p = ONE, *r = &psi[data_rows * s.k2];
    for (int i = 0; i < s.k1 - 1; i++) { if (i == 8) r[s.k2 - 3] = p; p *= zeta; }
    r[s.k2 - 1] = p; r[s.k2 - 2] = ONE;
    return psi;
  }
  // For a vector v over the rows: its weighted sums for the samples, and for the claim if psi is given.
  void combine(const Challenges& c, const u16* v, const L* psi, L* out) const {
    const Fields& f = fields();
    L packed[64];
    memcpy(packed, v, 16 * groups);
    f.pack.apply(packed, packed, groups);
    int l = s.samples;
    if (!psi) { std::fill(out, out + l, L()); for (int e = 0; e < groups; e++) add_scaled(out, &c.phi[e * l], packed[e], l); return; }
    for (int c0 = 0; c0 < s.k2; c0 += 4) {
      Acc a;
      __mmask8 m = s.k2 - c0 >= 4 ? 0xff : (1 << 2 * (s.k2 - c0)) - 1;
      for (int i = 0; i <= data_rows; i++) a.add(_mm512_maskz_loadu_epi64(m, psi + i * s.k2 + c0), spread(f.embed(v[i])));
      _mm512_mask_storeu_epi64(out + l + c0, m, a.lanes());
    }
  }
  L sum_at_zetas(const u16* h, int n) const { L t; for (L z : zeta) t += poly_at(h, n, z); return t; }
  Digest leaf(const u16* column, u16 position) const {
    V v[16] = {};
    for (int i = 0; i < rows; i++) set_entry(v, i, column[i]);
    set_entry(v, 32 * blocks - 1, position);
    return hash(leaf_key, v, 64 * blocks);
  }
  // Walks up from the points. sibling(height, index) gives a digest that the points do not determine.
  template <class S> Digest root_from(vector<std::pair<u32, Digest>> level, S sibling) const {
    std::sort(level.begin(), level.end(), [](auto& a, auto& b) { return a.first < b.first; });
    for (int h = 0; h < s.lg_columns; h++) {
      vector<std::pair<u32, Digest>> next;
      for (size_t i = 0; i < level.size(); i++) {
        u32 p = level[i].first;
        Digest pair[2];
        pair[p & 1] = level[i].second;
        pair[~p & 1] = i + 1 < level.size() && level[i + 1].first == (p ^ 1) ? level[++i].second : sibling(h, p ^ 1);
        next.push_back({p >> 1, hash(node_key[h + 1], pair, 64)});
      }
      level = next;
    }
    return level[0].second;
  }
};
}  // namespace lp
