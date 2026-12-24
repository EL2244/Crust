#include "lane_prover.h"

namespace lane {
ProverTables::ProverTables(const Lane& l) : lane(l), groups((l.nodes + 7) / 8) {
  for (int g = 0; g < groups; g++) {
    first[g] = c.size();
    int dep = l.group_dep[g];
    for (int v = 0; v < variants(dep); v++)
      for (int ab = 0; ab < 16; ab++) {
        F8 x[4];
        for (int k = 0; k < 4; k++)
          for (int n = 0; n < 8; n++) x[k].set(n, l.leaves[LEAVES * (8 * g + n) + 4 * ab + k].weight(dep == ON_J ? 16 * v : v));
        for (F8 y : {x[0], x[1], x[0] * x[1], x[2], x[3], x[2] * x[3]}) c.push_back(y);
      }
  }
  for (auto* v : {&base, &base2, &by_j, &by_x}) v->assign(LEAVES * NODES, 0);
  for (int n = 0; n < NODES; n++)
    for (int i = 0; i < LEAVES; i++) {
      const Address& a = l.leaves[LEAVES * n + i].at;
      int at = i * NODES + n, block = (a.block(0) + 1) * l.stride;
      base2[at] = 1;  // a byte that is 0
      if (a.kind == Address::ONE) continue;
      base[at] = block + a.pos, by_j[at] = a.j0 < 0 ? 16 * l.stride : 1, by_x[at] = a.x0 < 0 ? l.stride : 1;
      if (a.kind == Address::XOR) base2[at] = block + a.pos2;
    }
  slot_x.assign(l.stride / 8, -1), slot_j = slot_x;
  for (auto& leaf : l.leaves) {
    const Address& a = leaf.at;
    first_across.push_back(across.size());
    if (a.x0 >= 0 && slot_x[a.pos / 8] < 0) slot_x[a.pos / 8] = slots_x++, slot_x[a.pos / 8 + 1] = slots_x++;
    if (a.j0 >= 0 && slot_j[a.pos / 8] < 0) slot_j[a.pos / 8] = slots_j++;
    for (int v = 0; v < (a.x0 >= 0 ? 2 : a.j0 >= 0 && leaf.dep ? 16 : 0); v++) {
      across.emplace_back();
      for (int n = 0; n < 8; n++) across.back().set(n, leaf.weight(a.x0 >= 0 ? 8 * v + n : 16 * n + v));
    }
  }
}

static INLINE F8 pair(const F8* c, u8 m0, u8 m1, F8 one) { return add_if(m0 & m1, add_if(m1, add_if(m0, one, c[0]), c[1]), c[2]); }

Prover::Prover(const ProverTables& tables) : tb(tables), ln(tables.lane), G(tables.groups), mask(ND * LEAVES * 16), kept(8 * 16 * G * 5), kept_variant(8 * G) {
  for (int k = 0; k < 4; k++) T[3][k].resize(ND / 8 * 16 * G), T[2][k].resize(ND / 2 * 4 * G), T[1][k].resize(ND * G);
  for (auto& m : T[0]) m.resize(ND * ((ln.rows.size() + 7) / 8));
  for (int dep = 0; dep < 3; dep++) own[dep].resize(variants(dep) * ln.stride / 8);
  across_x.resize(16 * tb.slots_x), across_j.resize(128 * tb.slots_j), before.resize(128 * 5);
}

// The products of four leaves under child a of a node
INLINE void Prover::four_leaves(F8* x, int g, int d, int a) const {
  for (int b = 0; b < 4; b++) {
    const F8* c = tb.at(g, d, 4 * a + b);
    const u8* m = &mask[(d * LEAVES + 16 * a + 4 * b) * 16 + g];
    x[b] = pair(c, m[0], m[16], F8::all(1)) * pair(c + 3, m[32], m[48], F8::all(1));
  }
}

void Prover::load(const Lane::Bits& bits) {
  for (int d = 0; d < ND; d++)
    for (int i = 0; i < LEAVES; i++) {
      int j = d >> 4 & 7, x = d & 15, key = (d & 128) * ln.stride;
      u8* m = &mask[(d * LEAVES + i) * 16];
      const int32_t *b = &tb.base[i * NODES], *b2 = &tb.base2[i * NODES], *bj = &tb.by_j[i * NODES], *bx = &tb.by_x[i * NODES];
#ifdef XOR3
      for (int n = 0; n < 8 * G; n += 16) {
        __m512i vj = _mm512_loadu_si512(bj + n), v2 = _mm512_loadu_si512(b2 + n), one = _mm512_set1_epi32(1);
        __m512i move = _mm512_add_epi32(_mm512_mullo_epi32(vj, _mm512_set1_epi32(j)), _mm512_mullo_epi32(_mm512_loadu_si512(bx + n), _mm512_set1_epi32(x)));
        move = _mm512_maskz_add_epi32(_mm512_test_epi32_mask(vj, vj), move, _mm512_set1_epi32(key));
        __m512i v = _mm512_i32gather_epi32(_mm512_add_epi32(_mm512_loadu_si512(b + n), move), bits.data(), 1);
        if (__mmask16 two = _mm512_cmpneq_epi32_mask(v2, one))
          v = _mm512_xor_si512(v, _mm512_mask_i32gather_epi32(_mm512_setzero_si512(), two, _mm512_add_epi32(v2, move), bits.data(), 1));
        __mmask16 r = _mm512_test_epi32_mask(v, one);
        memcpy(m + n / 8, &r, 2);
      }
#else
      memset(m, 0, 16);
      for (int n = 0; n < 8 * G; n++) {
        int move = bj[n] ? bj[n] * j + bx[n] * x + key : 0;
        m[n / 8] |= (bits[b[n] + move] ^ bits[b2[n] == 1 ? 1 : b2[n] + move]) << n % 8;
      }
#endif
    }
  // the trees, from the leaves up: T[1][a] holds the children at level 1, and those below are made again when they are needed
  F8 one = F8::all(1);
  int w0 = (ln.rows.size() + 7) / 8;
  for (auto& m : T[0]) std::fill(m.begin(), m.end(), F8::zero());
  std::vector<F8> node(NODES / 8, one);
  for (int d = 0; d < ND; d++) {
    for (int g = 0; g < G; g++) {
      F8 up[4];
      for (int a = 0; a < 4; a++) {
        F8 x[4];
        four_leaves(x, g, d, a);
        T[1][a][d * G + g] = up[a] = (x[0] * x[1]) * (x[2] * x[3]);
      }
      node[g] = (up[0] * up[1]) * (up[2] * up[3]);
    }
    for (size_t r = 0; r < ln.rows.size(); r++)
      for (int a = 0; a < 10; a++) T[0][a][d * w0 + r / 8].set(r % 8, node[ln.rows[r].node[a] / 8].get(ln.rows[r].node[a] % 8));
  }
}

void Prover::start(const F* xi, F mu, F om, const F* bl) {
  std::copy(xi, xi + D, pd), pt.assign(xi + D, xi + D + 5), std::copy(bl, bl + BLINDS, blind);
  s0 = mu, omega = om, level = 0;
  open_level();
}

// Weights of a row's entries: s0 eq(pt, index), or c(n) at level 1. With s = 2^(2 level - 2), entry (s g + ab, lane) has index s (8 g + lane) + ab.
void Prover::open_level() {
  round = 0;
  int sub = level ? 1 << (2 * level - 2) : 1, g = level ? G : (ln.rows.size() + 7) / 8;
  width = sub * g;
  std::vector<F> w = level == 1 ? t[4] : eq_table(pt.data(), pt.size(), s0);
  column.resize(width);
  for (int i = 0; i < width; i++)
    for (int n = 0; n < 8; n++) column[i].set(n, w[sub * (8 * (i / sub) + n) + i % sub]);
}

F Prover::coordinate() const { return round < D ? pd[D - 1 - round] : pt[pt.size() - 1 - (round - D)]; }

// Coefficients 1 to 4 of a sum of products of two quadratics
struct Quartic {
  Sum8 s[6];
  INLINE void add(F8 p0, F8 p1, F8 p2, F8 q0, F8 q1, F8 q2) {
    s[0].add(p0, q0), s[1].add(p1, q1), s[2].add(p2, q2), s[3].add(p0 + p1, q0 + q1), s[4].add(p0 + p2, q0 + q2), s[5].add(p1 + p2, q1 + q2);
  }
  INLINE void flush(F w, F* out) {
    F a = s[0].value(), b = s[1].value(), c = s[2].value();
    out[0] += w * (s[3].value() + a + b), out[1] += w * (s[4].value() + a + b + c), out[2] += w * (s[5].value() + b + c), out[3] += w * c;
  }
};
// p times (a + b Y), p of degree n
template <class E> static INLINE void times_line(E* p, int n, E a, E b) {
  p[n + 1] = p[n] * b;
  for (int i = n; i > 0; i--) p[i] = p[i] * a + p[i - 1] * b;
  p[0] = p[0] * a;
}

void Prover::message(F* out) {
  int n = tables(), bits = INDEX_BITS[level];
  if (round == D + bits) {
    for (int k = 0; k < n; k++) out[k] = t[k][0];
    return;
  }
  int degree = level < (round < D ? 1 : 2) ? 5 : 4;
  std::fill(out, out + degree, F());
  if (round >= D) {  // on the level's own index
    int left = bits - 1 - (round - D), half = 1 << left, products = level ? 1 : 2, factors = level < 2 ? 5 : 4;
    std::vector<F> w = eq_table(pt.data(), left, level == 1 ? F(1) : s0);
    for (int i = 0; i < half; i++)
      for (int s = 0; s < products; s++) {
        F p[6] = {w[i]};
        for (int k = 0; k < factors; k++) { const F* f = &t[5 * s + k][i]; times_line(p, k, f[0], f[0] + f[half]); }
        for (int k = 0; k < degree; k++) out[k] += p[k + 1];
      }
    return;
  }
  if (level == 3 && round == 0) return first_round(out);
  if (level == 3 && round < 4) return round == 1 ? quartic_round<3, 1>(out) : round == 2 ? quartic_round<3, 2>(out) : quartic_round<3, 3>(out);
  if (level == 2 && round < 2) return round ? quartic_round<2, 1>(out) : quartic_round<2, 0>(out);
  if (level) return round ? quartic_round<0, 1>(out) : quartic_round<0, 0>(out);
  int left = D - 1 - round, half = 1 << left;
  std::vector<F> w = eq_table(pd, left, F(1));
  for (int d = 0; d < half; d++) {
    size_t lo = size_t(d) * width, hi = size_t(d + half) * width;
    F8 sum[6] = {};
    for (int i = 0; i < width; i++)
      for (int s = 0; s < 2; s++) {
        F8 p[6] = {column[i]};
        for (int k = 0; k < 5; k++) { auto& f = T[0][5 * s + k]; times_line(p, k, f[lo + i], f[lo + i] + f[hi + i]); }
        for (int k = 1; k < 6; k++) sum[k] += p[k];
      }
    for (int k = 0; k < 5; k++) { Sum8 s; s.add(sum[k + 1], F8::all(w[d])); out[k] += s.value(); }
  }
}

// After the first round at the leaves, a factor is 1 + c b + y c (b + b'). Keeps e c0, and y times e c0, c1, c2 and c3, where e is the entry's weight.
void Prover::keep_first_fold(int g, int d, int slot) {
  int v = variant(ln.group_dep[g], d);
  if (kept_variant[8 * g + slot] == v) return;
  kept_variant[8 * g + slot] = v;
  F8 y = F8::all(pd[D - 1]);
  for (int ab = 0; ab < 16; ab++) {
    const F8* c = tb.at(g, d, ab);
    F8* s = &kept[((8 * g + slot) * 16 + ab) * 5];
    s[0] = c[0] * column[16 * g + ab], s[1] = s[0] * y, s[2] = c[1] * y, s[3] = c[3] * y, s[4] = c[4] * y;
  }
}
INLINE void Prover::after_first_fold(F8* f, int g, int d, int ab, int slot) const {
  const F8 *c = tb.at(g, d, ab), *s = &kept[((8 * g + slot) * 16 + ab) * 5];
  const u8 *m = &mask[(d * LEAVES + 4 * ab) * 16 + g], *m2 = m + ND / 2 * LEAVES * 16;
  for (int k = 0; k < 4; k++) f[k] = add_if(m[16 * k] ^ m2[16 * k], add_if(m[16 * k], k ? F8::all(1) : column[16 * g + ab], k ? c[k + k / 2] : s[0]), s[k + 1]);
}

// The four children at row d, after the first 'folds' rounds, made from the bits of level 'made'
template <int made, int folds> INLINE void Prover::entry(F8* f, int g, int d, int ab, int slots, const F8* y) const {
  if constexpr (made == 2 && folds == 0) four_leaves(f, g, d, ab);
  else if constexpr (made == 3 && folds == 1) after_first_fold(f, g, d, ab, d >> 4 & slots);
  else {
    F8 other[4];
    entry<made, folds - 1>(f, g, d, ab, slots, y), entry<made, folds - 1>(other, g, d + (ND >> folds), ab, slots, y);
    for (int k = 0; k < 4; k++) f[k] += y[folds - 1] * (f[k] + other[k]);
  }
}

// A round on d below the lane rows. The first rounds of levels 2 and 3 make their entries from bits, and the last of them stores what it made.
// Other rounds (made = 0) read the tables, and first fold them by the challenge before. At the leaves the first table carries the weights.
template <int made, int folds> void Prover::quartic_round(F* out) {
  int left = D - 1 - round, half = 1 << left, sub = width / G;
  std::vector<F> w = eq_table(pd, left, F(1));
  F8 y[3] = {F8::all(pd[made ? D - 1 : std::min(left + 1, D - 1)]), F8::all(pd[D - 2]), F8::all(pd[D - 3])};
  for (int d = 0; d < half; d++) {
    Quartic q;
    for (int g = 0; g < G; g++) {
      int slots = ln.group_dep[g] & ON_J ? 7 : 0;  // rows that differ in j may need constants of their own
      for (int e = d; made == 3 && e < ND / 2; e += half) keep_first_fold(g, e, e >> 4 & slots);
      for (int i = sub * g; i < sub * (g + 1); i++) {
        F8 f[2][4];
        for (int s = 0; s < 2; s++) {
          size_t at = size_t(d + s * half) * width + i;
          if constexpr (made) entry<made, folds>(f[s], g, d + s * half, i - sub * g, slots, y);
          for (int k = 0; k < 4; k++) {
            F8* p = &T[level][k][at];
            if (made && folds == 2 * made - 3) *p = f[s][k];
            if (!made) f[s][k] = folds ? *p += y[0] * (*p + p[size_t(2) * half * width]) : *p;
          }
        }
        if (level < 3) f[0][0] = f[0][0] * column[i], f[1][0] = f[1][0] * column[i];
        F8 p0 = f[0][0] * f[0][1], p2 = (f[0][0] + f[1][0]) * (f[0][1] + f[1][1]), p1 = f[1][0] * f[1][1] + p0 + p2;
        F8 q0 = f[0][2] * f[0][3], q2 = (f[0][2] + f[1][2]) * (f[0][3] + f[1][3]), q1 = f[1][2] * f[1][3] + q0 + q2;
        q.add(p0, p1, p2, q0, q1, q2);
      }
    }
    q.flush(w[d], out);
  }
}

// The first round at the leaves folds the key. Both keys have the same constants, so the factors come from bits by selection.
void Prover::first_round(F* out) {
  std::vector<F> w = eq_table(pd, D - 1, F(1));
  std::vector<F8> scaled(size_t(width) * 3);
  F8 one = F8::all(1), zero = F8::zero();
  for (int d = 0; d < ND / 2; d++) {
    Quartic q;
    for (int g = 0; g < G; g++) {
      bool fresh = d == 0 || variant(ln.group_dep[g], d) != variant(ln.group_dep[g], d - 1);
      for (int ab = 0; ab < 16; ab++) {
        const F8* c = tb.at(g, d, ab);
        F8 e = column[16 * g + ab], *s = &scaled[(16 * g + ab) * 3];
        if (fresh) s[0] = c[0] * e, s[1] = c[1] * e, s[2] = c[2] * e;
        const u8 *m = &mask[(d * LEAVES + 4 * ab) * 16 + g], *m2 = m + ND / 2 * LEAVES * 16;
        F8 p0 = pair(s, m[0], m[16], e), p2 = add_if((m[0] ^ m2[0]) & (m[16] ^ m2[16]), zero, s[2]);
        F8 q0 = pair(c + 3, m[32], m[48], one), q2 = add_if((m[32] ^ m2[32]) & (m[48] ^ m2[48]), zero, c[5]);
        q.add(p0, pair(s, m2[0], m2[16], e) + p0 + p2, p2, q0, pair(c + 3, m2[32], m2[48], one) + q0 + q2, q2);
      }
    }
    q.flush(w[d], out);
  }
}

// d is folded: the tables in the order of the level's index, with the idle nodes and the blinding entries
void Prover::close_rows() {
  int size = 1 << INDEX_BITS[level], sub = level ? 1 << (2 * level - 2) : 1, at = BLIND_AT[level];
  std::vector<F> undo;
  if (level == 3) {  // take the weights off the first table
    undo = {inv(s0)};
    for (F r : pt) {
      F i = inv(r * (r + 1)), a = i * r, b = i * (r + 1);
      size_t h = undo.size();
      undo.resize(2 * h);
      for (size_t u = 0; u < h; u++) undo[h + u] = undo[u] * b, undo[u] *= a;
    }
  }
  for (int k = 0; k < tables(); k++) {
    t[k].assign(size, F(level ? 1 : 0));
    for (int i = 0; i < width; i++)
      for (int n = 0, y; n < 8; n++)
        if (y = sub * (8 * (i / sub) + n) + i % sub, !level || y / sub < ln.nodes) t[k][y] = T[level][k][i].get(n) * (k == 0 && level == 3 ? undo[y] : F(1));
    // products of blinding entries one level down are 0
    for (int y = BLIND_AT[std::min(level + 1, 3)]; level && level < 3 && y < BLIND_AT[level + 1] + 2; y++) if (y % 4 == k) t[k][y / 4] = 0;
    if (level == 1 && k == BLIND_AT[3] / 4 % 4) t[k][BLIND_AT[3] / 16] = 0;
    bool last = level ? k == 3 : k % 5 == 4;
    F pad = blind[level ? 6 + 4 * level + k : k];
    t[k][at] = last ? F() : pad, t[k][at + 1] = last ? pad : F();
  }
  if (level == 1) {  // c(n) / eq(omega, n), so that the radix rounds are eq rounds at omega
    F i = inv(omega * (omega + 1)), a = i * omega, b = i * (omega + 1);
    for (int n = 0; n < NODES; n++)
      for (int u = 0; u < 7; u++) t[4][n] *= n >> u & 1 ? b : a;
  }
}

void Prover::bind(F y) {
  int bits = INDEX_BITS[level];
  if (round == D + bits) {
    if (level == 0) {
      std::vector<F> z = eq_table(pt.data(), 5, F(1));
      t[4].assign(NODES, F());
      F p = y;
      for (int a = 0; a < 10; a++, p *= y)
        for (size_t r = 0; r < ln.rows.size(); r++) t[4][ln.rows[r].node[a]] += p * z[r];
      pt.assign(7, omega);
    } else {
      F y2 = square(y);
      pt.insert(pt.begin(), {y2, square(y2)}), s0 = y;
    }
    if (++level < 4) open_level();
    return;
  }
  if (round >= D) {
    int left = bits - 1 - (round - D), half = 1 << left;
    for (int k = 0; k < tables() + (level == 1); k++)
      for (int i = 0; i < half; i++) t[k][i] += y * (t[k][i] + t[k][i + half]);
    pt[left] = y;
    if (level == 1 && left == 0) s0 = t[4][0];
  } else {
    size_t half = size_t(width) << (D - 1 - round);
    F8 y8 = F8::all(y);
    if (level == 3 && round == 0) std::fill(kept_variant.begin(), kept_variant.end(), -1);
    if (level == 0 || round == D - 1)  // otherwise the next round folds
      for (int k = 0; k < tables(); k++)
        for (F8 *f = T[level][k].data(), *end = f + half; f < end; f++) *f += y8 * (*f + f[half]);
    pd[D - 1 - round] = y;
    if (round == D - 1) close_rows();
  }
  round++;
}

F Prover::constant() const {
  std::vector<F> e = eq_table(pt.data(), 13, s0), ed = eq_table(pd, D - 1, F(1));
  F sum = s0;
  for (int i = 0; i < LEAVES * ln.nodes; i++)
    for (int d = 0; d < 128 && ln.leaves[i].at.kind == Address::ONE && ln.leaves[i].dep; d++) sum += e[i] * ed[d] * ln.leaves[i].weight(d);
  return sum;
}

void Prover::weights(const F* scale, F8* out, int width, const std::function<void(int, int, const F8&)>& on_h) {
  int w = ln.stride / 8, sums = ln.sums_pos / 8;
  std::vector<F> e = eq_table(pt.data(), 13, s0), ex = eq_table(pd, 4, F(1)), ej = eq_table(pd + 4, 3, F(1));
  // sums of eq(leaf) c by where the leaf reads: in its own block (by what c depends on), across x, across j, in the block before
  for (auto* t : {&own[0], &own[1], &own[2], &across_x, &across_j, &before}) std::fill(t->begin(), t->end(), F8::zero());
  auto add = [](F8* t, int pos, F z) { t[pos / 8].set(pos % 8, t[pos / 8].get(pos % 8) + z); };
  for (int i = 0; i < LEAVES * ln.nodes; i++) {
    const Leaf& l = ln.leaves[i];
    const Address& a = l.at;
    const F8* c = tb.across.data() + tb.first_across[i];
    F8 z = F8::all(e[i]);
    if (a.kind == Address::ONE) continue;
    if (a.kind == Address::PREVIOUS) for (int d = 1; d < 128; d++) add(&before[5 * (d - 1)], a.pos - 8 * (sums + 5), e[i] * l.weight(d) * ej[d >> 4] * ex[d & 15]);
    else if (a.x0 >= 0) for (int h = 0; h < 2; h++) across_x[a.x0 * tb.slots_x + tb.slot_x[a.pos / 8] + h] += z * c[h];
    else if (a.j0 >= 0) {
      F8 same = F8::all(e[i] * l.c[0]);
      for (int x = 0; x < 16; x++) across_j[(16 * a.j0 + x) * tb.slots_j + tb.slot_j[a.pos / 8]] += l.dep ? z * c[x] : same;
    } else
      for (int v = 0; v < variants(l.dep); v++) {
        F t = e[i] * l.c[v];
        add(&own[l.dep][v * w], a.pos, t);
        if (a.kind == Address::XOR) add(&own[l.dep][v * w], a.pos2, t);
      }
  }
  F8 vx[2], vj;
  for (int i = 0; i < 16; i++) vx[i / 8].set(i % 8, ex[i]);
  for (int i = 0; i < 8; i++) vj.set(i, ej[i]);
  for (size_t i = 0; i < across_x.size(); i++) across_x[i] = across_x[i] * vx[i & 1];
  for (int d = 0; d < 128; d++) {
    int j = d >> 4, x = d & 15;
    F8 both = F8::all(ej[j] * ex[x] * scale[d]), only_j = F8::all(ej[j] * scale[d]), moved = vj * F8::all(ex[x] * scale[d]);
    F8 k0 = F8::all(ej[j] * ex[x] * (pd[D - 1] + 1)), k1 = F8::all(ej[j] * ex[x] * pd[D - 1]);
    for (int i = 0; i < w; i++) {
      F8 z = own[0][i] + own[ON_X][x * w + i] + own[ON_J][j * w + i];
      if (i >= width) { if (j < ln.spec.rows) on_h(d, i - width, z * k0), on_h(128 + d, i - width, z * k1); continue; }
      z = z * both;
      if (tb.slot_x[i] >= 0) z += only_j * across_x[x * tb.slots_x + tb.slot_x[i]];
      if (tb.slot_j[i] >= 0) z += moved * across_j[d * tb.slots_j + tb.slot_j[i]];
      if (ln.spec.cap && i >= sums + 5 && i < sums + 10) z += before[5 * d + i - sums - 5] * F8::all(scale[d]);
      out[size_t(d) * width + i] = z;
    }
  }
}
}  // namespace lane
