// The prover's and the verifier's sides of the opening.
#pragma once
#include "opening.h"

namespace lp {
struct OpeningProver {
  const Opening& o;
  Opening::Challenges c;
  int stride;              // entries per coefficient in 'coef'
  vector<u16> coef;        // coef[t * stride + i] is coefficient t of row i
  vector<Digest> tree[17];
  vector<L> u;             // u[t * width + j]: Horner's rule for the quotients, from coefficient t up

  // 'array' fills the data rows, and 'fold_sum' is the value that <B_R, fold mask> must take.
  OpeningProver(const Opening& op, const L* array, L fold_sum, Tape& tape, bool with_tree = true) : o(op), stride(32 * op.blocks) {
    const Fields& f = fields();
    int nb = o.blocks, r0 = o.data_rows, k = o.k, k2 = o.s.k2, lg = 0;
    while (1 << lg < k) lg++;
    vector<V> rows((size_t)nb << lg), tail(nb);
    o.interpolate(array, r0, rows.data());
    vector<u16> random(r0 * (o.s.q + 1) + 5 * k);
    tape.fill(random.data(), 2 * random.size());
    for (int t = 0; t <= o.s.q; t++) {  // tails: M(X^k2) eta
      for (int i = 0; i < r0; i++) set_entry(tail.data(), i, random[t * r0 + i]);
      for (int m = 0; m <= o.s.k1; m++) { Scalar sc(o.M[m]); for (int b = 0; b < nb; b++) { V& x = rows[(t + k2 * m) * nb + b]; x = sc.add(x, tail[b]); } }
    }
    u16* mask = &random[r0 * (o.s.q + 1)];
    mask[4 * k - 1] = mask[5 * k - 1] = 0;  // response masks have degree below k - 1
    Poly h(o.hlen);
    for (int t = 0; t < k; t++) {
      if (t % k2 == 0) h[t / k2 + o.s.k1 - 1] ^= mask[t];
      if (t % k2 == 1) h[t / k2] ^= mask[t];
      if (t % k2 == 2) h[t / k2 + 8] ^= mask[t];
    }
    L fix = f.unpack(fold_sum + o.sum_at_zetas(h.data(), o.hlen));
    for (int i = 0; i < 8; i++)
      for (int t = 0; t < o.s.k1; t++) mask[1 + k2 * t] ^= f.mul(((u16*)&fix)[i], o.basis[i][t]);
    coef.assign(k * stride, 0);
    for (int t = 0; t < k; t++) {
      for (int j = 0; j < 5; j++) set_entry(&rows[t * nb], r0 + j, mask[j * k + t]);
      for (int i = 0; i < o.rows; i++) coef[t * stride + i] = get_entry(&rows[t * nb], i);
    }
    if (with_tree) encode_and_hash(rows, lg); else for (int h = 0; h <= o.s.lg_columns; h++) tree[h].resize(1 << (o.s.lg_columns - h));
  }
  void encode_and_hash(vector<V>& rows, int lg) {
    const Fields& f = fields();
    int nb = o.blocks, size = 1 << lg, n = 1 << o.s.lg_columns;
    for (int m = lg - 1; m > 0; m--)  // to the basis of the additive FFT: divide by X^(2^m) + ..., whose coefficients are bits
      for (int base = 0; base < size; base += 2 << m)
        for (int i = base + (2 << m) - 1; i >= base + (1 << m); i--)
          for (int j = 0; j < m; j++)
            if ((j & m) == j) for (int b = 0; b < nb; b++) { V& x = rows[(i - (1 << m) + (1 << j)) * nb + b]; x = vxor(x, rows[i * nb + b]); }
    tree[0].resize(n);
    vector<V> a(rows.size());
    W16 key[8], cv[16], m[16];
    spread_words(o.leaf_key.w, 8, key);
    for (int base = 0; base < n; base += size) {
      a = rows;
      for (int j = lg - 1; j >= 0; j--)
        for (int s = 0; s < size; s += 2 << j) {
          Scalar t(f.point[(base + s) >> j]);
          V *x = &a[s * nb], *y = x + (nb << j);
          for (int i = 0; i < nb << j; i++) { x[i] = t.add(x[i], y[i]); y[i] = vxor(y[i], x[i]); }
        }
      for (int p = 0; p < size; p++) set_entry(&a[p * nb], 32 * nb - 1, base + p);
      for (int p = 0; p < size; p += 16) {
        memcpy(cv, key, sizeof key);
        for (int b = 0; b < nb; b++) {
          gather_blocks(&a[p * nb + b], 64 * nb, (V*)m);
          compress16(cv, m, W16{}, 64, KEYED | (b ? 0 : START) | (b == nb - 1 ? END | ROOT : 0), cv);
        }
        scatter_digests(cv, &tree[0][base + p]);
      }
    }
    for (int h = 1; h <= o.s.lg_columns; h++) {
      int count = n >> h, p = 0;
      tree[h].resize(count);
      spread_words(o.node_key[h].w, 8, key);
      for (; p + 16 <= count; p += 16) {
        gather_blocks(&tree[h - 1][2 * p], 64, (V*)m);
        compress16(key, m, W16{}, 64, KEYED | START | END | ROOT, cv);
        scatter_digests(cv, &tree[h][p]);
      }
      for (; p < count; p++) tree[h][p] = hash(o.node_key[h], &tree[h - 1][2 * p], 64);
    }
  }
  const Digest& root() const { return tree[o.s.lg_columns][0]; }

  void pin(Transcript& t) {
    o.draw_samples(t, c);
    int w = o.width;
    u.assign((o.k + 1) * w, L());
    for (int m = o.k - 1; m >= 0; m--) {
      o.combine(c, &coef[m * stride], nullptr, &u[m * w]);
      for (int j = 0; j < o.s.samples; j++) u[m * w + j] += c.xi[j] * u[(m + 1) * w + j];
    }
    t.send(u.data(), 16 * o.s.samples);
  }
  Poly fold(const L* B) const {  // h, by carry-less products of pairs of coefficients
    int k1 = o.s.k1, k2 = o.s.k2, nb = o.blocks, len = (k1 + o.e0 + 1) / 2;
    vector<V> b(k1 * k2 * nb);
    o.interpolate(B, o.data_rows, b.data());
    set_entry(&b[k2 * (k1 - 1) * nb], o.data_rows, 1); set_entry(&b[nb], o.data_rows, 1); set_entry(&b[(2 + 8 * k2) * nb], o.data_rows, 1);
    vector<L> acc(k1 / 2 + len), x(k1 / 2), y(len);
    for (int i = 0; i <= o.data_rows; i++)
      for (int cc = 0; cc < k2; cc++) {
        auto f = [&](int t) -> u64 { return cc + k2 * t < o.k ? coef[(cc + k2 * t) * stride + i] : 0; };
        for (int t = 0; t < k1 / 2; t++)
          x[t] = L((u128)(get_entry(&b[(cc + k2 * 2 * t) * nb], i) | (u64)get_entry(&b[(cc + k2 * (2 * t + 1)) * nb], i) << 32));
        for (int t = 0; t < len; t++) y[t] = L((u128)(f(2 * t) | f(2 * t + 1) << 32));
        for (int s = 0; s < k1 / 2; s++)
          for (int t = 0; t < len; t++) acc[s + t] += _mm_clmulepi64_si128(x[s].v, y[t].v, 0);
      }
    vector<u32> wide(2 * acc.size() + 2);
    for (size_t s = 0; s < acc.size(); s++) for (int i = 0; i < 3; i++) wide[2 * s + i] ^= ((u32*)&acc[s])[i];
    Poly h(o.hlen);
    for (int t = 0; t < o.hlen; t++) h[t] = (wide[t] & 0xffff) ^ fields().mul(wide[t] >> 16, 0x100B);
    return h;
  }
  // Sends the fold, the residue and the response, and returns the positions, columns and paths.
  Bytes open(Transcript& t, const L* B) {
    const Fields& f = fields();
    int w = o.width, l = o.s.samples, k1 = o.s.k1, k2 = o.s.k2, q = o.s.q;
    Poly h = fold(B), sent = h;
    if (!o.s.hash_first) {  // drop the multiple of M^- that clears coefficients k1 - 8 .. k1 - 1
      for (int i = 7; i >= 0; i--) { u16 a = sent[k1 - 8 + i]; for (int j = 0; j <= k1 - 8; j++) sent[i + j] ^= f.mul(a, o.Mminus[j]); }
      sent.erase(sent.begin() + k1 - 8, sent.begin() + k1);
    }
    t.raw(sent.data(), 2 * sent.size()); t.known(h.data(), 2 * h.size());
    o.draw_zeta(t, c);
    vector<L> psi = o.claim_weights(B, c.zeta);
    for (int m = o.k - 1; m >= 0; m--) {
      L *x = &u[m * w + l], *y = x + w;
      o.combine(c, &coef[m * stride], psi.data(), &u[m * w]);
      x[0] += c.zeta * y[k2 - 1];
      for (int i = 1; i < k2; i++) x[i] += y[i - 1];
    }
    t.send(&u[l], 16 * (k2 - 1));
    o.draw_projection(t, c);
    Poly z[2] = {Poly(o.d), Poly(o.d)};
    for (int m = 0; m < o.d; m++) {
      u16 g[2], *mask = &coef[m * stride + o.data_rows + 3];
      o.project(c, &u[(m + 1) * w], w, g);
      for (int i = 0; i < 2; i++) z[i][m] = g[i] ^ f.mul(c.C[2 * i], mask[0]) ^ f.mul(c.C[2 * i + 1], mask[1]);
    }
    size_t at = t.out->size();
    int len = o.s.hash_first ? o.d : o.d - q;
    t.out->resize(at + 4 * len);
    for (auto& p : z) t.known(p.data(), 2 * o.d);
    o.draw_points(t, c, c.points);
    if (t.failed) return {};
    for (int i = 0; i < 2; i++) {
      if (!o.s.hash_first)  // the quotient by the polynomial that vanishes on the points
        for (u16 p : c.points) {
          for (int m = z[i].size() - 2; m >= 0; m--) z[i][m] ^= f.mul(f.point[p], z[i][m + 1]);
          z[i].erase(z[i].begin());
        }
      memcpy(t.out->data() + at + 2 * len * i, z[i].data(), 2 * len);
    }
    Bytes out((u8*)c.points.data(), (u8*)(c.points.data() + q));
    vector<std::pair<u32, Digest>> leaves;
    for (u16 p : c.points) {
      vector<u16> column(stride);
      for (int i = 0; i < o.rows; i++) { u16 s = 0; for (int m = o.k; m--;) s = f.mul(s, f.point[p]) ^ coef[m * stride + i]; column[i] = s; }
      out.insert(out.end(), (u8*)column.data(), (u8*)(column.data() + o.rows));
      leaves.push_back({p, tree[0][p]});
    }
    o.root_from(leaves, [&](int height, u32 p) { auto* d = (u8*)&tree[height][p]; out.insert(out.end(), d, d + 32); return tree[height][p]; });
    return out;
  }
};

struct OpeningVerifier {
  const Opening& o;
  Opening::Challenges c;
  vector<u16> points, columns;
  vector<L> pin_value, residue, quotient;
  Poly h, z[2];
  explicit OpeningVerifier(const Opening& op) : o(op) {}

  bool read_columns(Transcript& t, Digest& root) {
    int stride = 32 * o.blocks;
    points.resize(o.s.q); columns.assign(o.s.q * stride, 0);
    t.raw(points.data(), 2 * o.s.q);
    if (t.failed || !o.distinct(points)) return false;
    vector<std::pair<u32, Digest>> leaves;
    for (int i = 0; i < o.s.q; i++) { t.raw(&columns[i * stride], 2 * o.rows); leaves.push_back({points[i], o.leaf(&columns[i * stride], points[i])}); }
    root = o.root_from(leaves, [&](int, u32) { Digest d; t.raw(&d, 32); return d; });
    return !t.failed;
  }
  void pin(Transcript& t) { o.draw_samples(t, c); pin_value.resize(o.s.samples); t.send(pin_value.data(), 16 * o.s.samples); }
  // The three messages, hashed in turn. Without hash first, v and B are needed on the way.
  void read_fold(Transcript& t, L v) {
    const Fields& f = fields();
    int k1 = o.s.k1;
    h.assign(o.hlen, 0);
    if (o.s.hash_first) t.raw(h.data(), 2 * o.hlen);
    else {
      t.raw(h.data(), 2 * (k1 - 8)); t.raw(&h[k1], 2 * (o.hlen - k1));
      L h1 = f.unpack((v + o.sum_at_zetas(h.data(), o.hlen)) * o.Mminus_inv);
      for (int i = 0; i < 8; i++) for (int j = 0; j <= k1 - 8; j++) h[i + j] ^= f.mul(((u16*)&h1)[i], o.Mminus[j]);
    }
    t.known(h.data(), 2 * o.hlen);
    o.draw_zeta(t, c);
    residue.resize(o.s.k2);
    t.send(residue.data(), 16 * (o.s.k2 - 1));
    residue.back() = poly_at(h.data(), o.hlen, c.zeta);
    o.draw_projection(t, c);
  }
  // The values that the response must take at the points.
  bool expected(const L* B, vector<u16> (&value)[2]) {
    const Fields& f = fields();
    int l = o.s.samples, k2 = o.s.k2, stride = 32 * o.blocks;
    vector<L> psi = o.claim_weights(B, c.zeta), inv = o.pole_inverses(c, points), u(o.width), s(k2);
    if (!o.masks_solvable(c, inv)) return false;
    for (int p = 0; p < o.s.q; p++) {
      const u16* v = &columns[p * stride];
      o.combine(c, v, nullptr, u.data()); o.combine(c, v, psi.data(), u.data());
      for (int j = 0; j < l; j++) u[j] = (u[j] + pin_value[j]) * inv[p * (l + 1) + j];
      L x = f.embed(f.point[points[p]]), top;
      for (int i = k2 - 1; i >= 0; i--) s[i] = u[l + i] + residue[i], top = top * x + s[i];
      u[l + k2 - 1] = top * inv[p * (l + 1) + l];
      for (int i = k2 - 1; i > 0; i--) u[l + i - 1] = s[i] + x * u[l + i];
      u16 g[2];
      o.project(c, u.data(), o.width, g);
      for (int i = 0; i < 2; i++) value[i].push_back(g[i] ^ f.mul(c.C[2 * i], v[o.data_rows + 3]) ^ f.mul(c.C[2 * i + 1], v[o.data_rows + 4]));
    }
    return true;
  }
  bool read_response(Transcript& t, const L* B) {
    const Fields& f = fields();
    int q = o.s.q, len = o.s.hash_first ? o.d : o.d - q;
    for (auto& p : z) { p.assign(len, 0); t.raw(p.data(), 2 * len); }
    if (t.failed) return false;
    if (!o.s.hash_first) {  // Newton's form: the values fix the remainder
      vector<u16> value[2];
      if (!expected(B, value)) return false;
      for (int i = 0; i < 2; i++) {
        auto& a = value[i];
        for (int j = 1; j < q; j++)
          for (int m = q - 1; m >= j; m--) a[m] = f.mul(a[m] ^ a[m - 1], f.inv(f.point[points[m]] ^ f.point[points[m - j]]));
        for (int j = q - 1; j >= 0; j--) {
          z[i].insert(z[i].begin(), a[j]);
          for (size_t m = 0; m + 1 < z[i].size(); m++) z[i][m] ^= f.mul(f.point[points[j]], z[i][m + 1]);
        }
      }
    }
    for (auto& p : z) t.known(p.data(), 2 * o.d);
    o.draw_points(t, c, c.points);
    return !t.failed && c.points == points && t.in == t.end;
  }
  bool check(const L* B, L v) {  // with hash first: the checks that the other format builds into its messages
    vector<u16> value[2];
    if (!(o.sum_at_zetas(h.data(), o.hlen) == v) || !expected(B, value)) return false;
    for (int i = 0; i < 2; i++)
      for (int p = 0; p < o.s.q; p++) if (poly_at(z[i].data(), o.d, fields().point[points[p]]) != value[i][p]) return false;
    return true;
  }
};
}  // namespace lp
