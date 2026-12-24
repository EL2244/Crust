// The lane's bits for two keys
#include "lane.h"
#include "ring.h"

namespace lane {
// Bits with the given weights that sum to v: binary weights first, then one or two others. Out of range: the low bits of v.
static u32 digits(const std::vector<int>& w, int v) {
  int n = 0;
  while (n < (int)w.size() && w[n] == w[0] * (1 << n)) n++;
  for (u32 top = 0; top < 1u << (w.size() - n); top++) {
    int rest = v;
    for (size_t i = n; i < w.size(); i++) rest -= (top >> (i - n) & 1) * w[i];
    if (rest >= 0 && rest < 1 << n) return rest | top << n;
  }
  return v & ((1 << n) - 1);
}

Lane::Bits Lane::fill(const KeyWitness w[KEYS]) const {
  Bits b(size_t(ND + 1) * stride + 64);
  b[0] = 1;
  const Stages& st = *stages;
  auto put = [&](int key, int j, int x, const Array& a, int entry, u32 v) {
    u8* p = &b[size_t(128 * key + 16 * j + x + 1) * stride];
    for (int i = 0; i < a.planes; i++) p[a.bit(entry, i)] = v >> i & 1;
  };
  int front = std::min(spec.cols, 8);  // polynomials of r that go through stages 1 and 2
  for (int key = 0; key < KEYS; key++) {
    const KeyWitness& k = w[key];
    std::vector<std::array<u32, 256>> hat(spec.cols);
    for (int j = 0; j < spec.cols; j++) {
      u32 u1[256];
      st.forward(&k.r[256 * j], u1, hat[j].data());
      if (j >= front) continue;
      for (int n = 0; n < 256; n++) {
        put(key, j, n % 16, r, n / 16, digits(spec.w_r, k.r[256 * j + n]));
        put(key, j, n / 16, u[0], n % 16, u1[n]);
        put(key, j, n / 16, u[1], n % 16, hat[j][n]);
      }
    }
    for (int i = 0; i < 8; i++) {
      u32 u3[256], u4[256];
      bool from_r = i >= spec.rows;  // a polynomial of r in the place of one of y
      if (from_r) st.scale(hat[front + i - spec.rows].data(), u3);
      else st.multiply(i, hat, u3);
      st.backward(u3, u4);
      for (int n = 0; n < 256; n++) {
        put(key, i, n / 16, u[2], n % 16, u3[n]);
        put(key, i, n / 16, u[3], n % 16, u4[n]);
        put(key, i, n % 16, e, n / 16, digits(spec.w_e, from_r ? k.r[256 * (front + i - spec.rows) + n] : k.e[256 * i + n]));
        if (from_r) continue;
        put(key, i, n % 16, t1, n / 16, k.t1[256 * i + n]);
        put(key, i, n % 16, h, n / 16, k.h[256 * i + n]);
      }
    }
    if (!spec.cap) continue;
    long rest = spec.cap;
    for (int d = 128 * key; d < 128 * key + 128; d++) {
      u8* p = &b[size_t(d + 1) * stride];
      auto squares = [&](const Array& a, const std::vector<int>& wt, int from, int to) {
        long s = 0;
        for (int en = from; en < to; en++) {
          long v = 0;
          for (int i = 0; i < a.planes; i++) v += p[a.bit(en, i)] * wt[i];
          s += v * v;
        }
        return s;
      };
      long s1 = squares(r, spec.w_r, 0, 16), s2 = squares(e, spec.w_e, 0, SPLIT_E);
      rest -= s1 + s2 + squares(e, spec.w_e, SPLIT_E, 16);
      for (int i = 0; i < SUM1_BITS; i++) p[sums_pos + i] = s1 >> i & 1;
      for (int i = 0; i < SUM2_BITS; i++) p[sums_pos + SUM1_BITS + i] = s2 >> i & 1;
      for (int i = 0; i < REST_BITS; i++) p[sums_pos + SUM1_BITS + SUM2_BITS + i] = rest >> i & 1;
    }
  }
  fill_quotients(b);
  return b;
}

// Each equation's other terms, divided by q
void Lane::fill_quotients(Bits& b) const {
  typedef int64_t Four __attribute__((vector_size(32), aligned(8)));
  struct Place { int at, by_key, by_j, by_x, dep; const Digits* tau; };
  std::vector<Place> place;
  std::vector<int> end;
  for (int i = 0; i < LEAVES * nodes; i++) {
    const Leaf& l = leaves[i];
    int block = (l.at.block(0) + 1) * stride;
    bool one = l.at.kind == Address::ONE;
    if (!l.quotient && l.at.kind != Address::XOR && (l.dep || !one))
      place.push_back({one ? 0 : block + l.at.pos, one ? 0 : 128 * stride, one ? 0 : l.at.j0 < 0 ? 16 * stride : 1, one ? 0 : l.at.x0 < 0 ? stride : 1, l.dep, l.tau.data()});
    if (i % LEAVES == LEAVES - 1) end.push_back(place.size());
  }
  for (int d = 0; d < ND; d++) {
    Four sum[NODES] = {};
    int j = d >> 4 & 7, x = d & 15, key = d >> 7, v[4] = {0, x, j, d & 127};
    for (int n = 0, i = 0; n < nodes; n++)
      for (; i < end[n]; i++) {
        const Place& p = place[i];
        sum[n] += *(const Four*)&p.tau[v[p.dep]] & -long(b[p.at + key * p.by_key + j * p.by_j + x * p.by_x]);
      }
    for (const Row& row : rows) {
      if (row.quotient_pos < 0) continue;
      for (int o = 0; o < 4; o++) {
        long s = 0;
        for (int a = 0; a < 2 * SIDE; a++) s += a < SIDE ? sum[row.node[a]][o] : -sum[row.node[a]][o];
        long k = s / Q;
        for (int i = 0; i < row.quotient_bits; i++) b[size_t(d + 1) * stride + row.quotient_pos + 16 * i + o] = k >> i & 1;
      }
    }
  }
}

int Lane::false_rows(const Bits& b) const {
  int bad = 0;
  for (int d = 0; d < ND; d++) {
    std::vector<F> node(NODES, F(1));
    for (int i = 0; i < LEAVES * nodes; i++)
      if (read(b, leaves[i].at, d)) node[i / LEAVES] *= leaves[i].weight(d) + 1;
    for (const Row& row : rows) {
      F side[2] = {1, 1};
      for (int a = 0; a < 2 * SIDE; a++) side[a / SIDE] *= node[row.node[a]];
      bad += side[0] != side[1];
    }
  }
  return bad;
}
}  // namespace lane
