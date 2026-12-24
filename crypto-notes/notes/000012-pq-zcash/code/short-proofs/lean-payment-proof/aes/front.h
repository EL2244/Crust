// The front with one sumcheck: from a circuit's equations to one L-linear claim <B, t> = v about the array.
#pragma once
#include "../lib/hash.h"
#include "circuit.h"

namespace lp::aes {
// The array holds the witness elements, the pads p_j and p'_j, alpha, beta, pi and sigma_0..sigma_6.
struct Layout {
  int m, pads, product, sigma, size;
  explicit Layout(const Circuit& c) : m(c.rounds()), pads(c.elements()), product(pads + 2 * m), sigma(product + 3), size(sigma + 7) {}
  int messages() const { return 2 * m + 2 + 7; }
};
inline bool get_bit(const Bytes& w, int i) { return w[i / 8] >> i % 8 & 1; }

// The number of false equations, counting each S-box as one.
inline int violations(const Circuit& c, const Table& f, const Bytes& w, const Bytes& v) {
  vector<L> e;
  for (auto& l : c.linear) e.push_back(Circuit::value(l, v));
  for (auto& p : c.products) e[p.equation] += Circuit::value(p.a, v) * Circuit::value(c.slot_b[p.slot], v);
  int bad = 0;
  for (auto& l : c.lookups) {
    int ones[2] = {};
    for (int i = 0; i < c.side; i++) ones[0] += get_bit(w, l.e1 + i), ones[1] += get_bit(w, l.e2 + i);
    bad += (ones[0] > 1) + (ones[1] > 1);
    for (int j = 0; j < c.side; j++)
      for (int i = 0; i < c.side && get_bit(w, l.e2 + j); i++)
        for (int k = 0; k < c.width && get_bit(w, l.e1 + i); k++) e[l.equation + k] += f.line(j, k)[i];
  }
  for (L x : e) bad += !x.zero();
  for (int n : c.boxes) bad += v[n] != bytes().inv[v[c.nodes[n].in[0]]];
  return bad;
}

// The factors a_i and b_i of all slots but the spare one. Eight S-boxes share an equation: box i has
// its two equations over GF(2^8) at the coefficients beta^(2i) and beta^(2i+1).
inline void factors(const Circuit& c, const Table& f, const Bytes& w, const Bytes& v, const L* tau, L* a, L* b) {
  const L* power = fields().power;
  int n = c.lookups.size();
  for (int u = 0; u < n; u++) {
    auto& l = c.lookups[u];
    for (int half = 0; half < 2; half++) {  // e_i times the sum of the earlier entries is zero
      int e = half ? l.e2 : l.e1, first = (half * n + u) * c.side;
      bool prefix = false;
      for (int i = 0; i < c.side; i++) {
        if (prefix) a[first + i] = tau[(half ? l.unit2 : l.unit1) + i / 128] * power[i % 128];
        if (get_bit(w, e + i)) b[first + i] = ONE, prefix = !prefix;
      }
    }
    for (int j = 0; j < c.side; j++)
      for (int k = 0; k < c.width && get_bit(w, l.e2 + j); k++) add_scaled(a + u * c.side, f.line(j, k), tau[l.equation + k], c.side);
  }
  for (size_t s = 0; s < c.slot_b.size(); s++) b[c.glue_slot(s)] = Circuit::value(c.slot_b[s], v);
  for (auto& p : c.products) a[c.glue_slot(p.slot)] += tau[p.equation] * Circuit::value(p.a, v);
  const Byte& g = bytes();
  for (size_t s = 0; s < c.boxes.size(); s++) {
    int y = c.boxes[s];
    a[c.box_slot(s)] = tau[c.linear.size() + s / 8] * power[2 * (s % 8)] * g.left[v[c.nodes[y].in[0]]];
    b[c.box_slot(s)] = g.image[v[y]];
  }
}

// The weight of each committed bit in sum_i eq_i (t1 a_i + t2 b_i) + t3 sum_e tau_e C_e. Returns the constant term.
inline L weights(const Circuit& c, const Table& f, const Bytes& statement, const L* tau, const L* r, const L* eq,
                 L t1, L t2, L t3, L* out) {
  const L* power = fields().power;
  const Byte& g = bytes();
  vector<L> room(8 * c.scratch);
  auto of = [&](int n) { return c.place[n] >= 0 ? &room[8 * c.place[n]] : out + 8 * c.nodes[n].index; };
  auto pull = [&](const Form& form, L x) {
    for (const Term& t : form)
      if (t.mask == 0xff) add_scaled(of(t.node), power + t.shift, x, 8);
      else { int k = __builtin_ctz(t.mask); of(t.node)[k] += x * power[k + t.shift]; }
  };
  int n = c.lookups.size(), m = c.rounds();
  if (n) {  // one pass over the table serves all lookups, since their slots are aligned
    int t = __builtin_ctz(c.side);
    vector<L> low(c.side), sums(c.side * c.width), high(1 << (m - t));
    eq_table(r, t, ONE, low.data());
    eq_table(r + t, m - t, t1, high.data());
    for (int j = 0; j < c.side; j++)
      for (int k = 0; k < c.width; k++) sums[k * c.side + j] = dot(f.line(j, k), low.data(), c.side);
    for (int u = 0; u < n; u++) {
      auto& l = c.lookups[u];
      for (int k = 0; k < c.width; k++) add_scaled(out + l.e2, &sums[k * c.side], high[u] * tau[l.equation + k], c.side);
      for (int half = 0; half < 2; half++) {
        int e = half ? l.e2 : l.e1, first = (half * n + u) * c.side;
        L suffix;
        for (int i = c.side; i--;) {
          out[e + i] += suffix + t2 * eq[first + i];
          suffix += t1 * eq[first + i] * tau[(half ? l.unit2 : l.unit1) + i / 128] * power[i % 128];
        }
      }
    }
  }
  for (size_t s = 0; s < c.slot_b.size(); s++) pull(c.slot_b[s], t2 * eq[c.glue_slot(s)]);
  for (auto& p : c.products) pull(p.a, t1 * eq[c.glue_slot(p.slot)] * tau[p.equation]);
  for (size_t e = 0; e < c.linear.size(); e++) pull(c.linear[e], t3 * tau[e]);

  size_t boxes = c.boxes.size();
  vector<L> wa(boxes + 8), wb(boxes), wc(boxes + 8);  // per S-box: t1 eq w, t2 eq and t3 w
  L even[8];
  for (int i = 0; i < 8; i++) even[i] = power[2 * i];
  for (size_t s = 0; s < boxes; s += 8) {
    scale(&wa[s], even, t1 * tau[c.linear.size() + s / 8], 8);
    scale(&wc[s], even, t3 * tau[c.linear.size() + s / 8], 8);
  }
  for (size_t s = 0; s < boxes; s++) wa[s] *= eq[c.box_slot(s)];
  scale(wb.data(), eq + c.box_slot(0), t2, boxes);

  V known[2] = {};
  auto fixed = [&](u8 x, V lo, V hi) { known[0] = vxor(known[0], keep(x & 15, lo)); known[1] = vxor(known[1], keep(x >> 4, hi)); };
  auto give = [&](int to, V lo, V hi) { L* p = of(to); store(p, vxor(load(p), lo)); store(p + 4, vxor(load(p + 4), hi)); };
  for (size_t n = c.nodes.size(), s = boxes; n-- > 1;) {
    const Circuit::Node& x = c.nodes[n];
    if (x.op == Circuit::ZERO || x.op == Circuit::FREE) continue;
    L* w = of(n);
    if (x.op == Circuit::INV) {
      s--;
      V a = spread(wa[s]), b = spread(wb[s]), d = spread(wc[s]), r[4];
      for (int h = 0; h < 2; h++) {
        Acc p, q;
        p.add(a, load(g.bit_left + 4 * h)); p.add(d, load(g.bit_image + 4 * h));
        q.add(b, load(g.bit_image + 4 * h)); q.add(d, load(g.bit_right + 4 * h));
        r[h] = p.lanes(); r[2 + h] = q.lanes();
      }
      give(x.in[0], r[0], r[1]); give(n, r[2], r[3]);
      continue;
    }
    V lo = load(w), hi = load(w + 4);
    store(w, V{}); store(w + 4, V{});
    switch (x.op) {
      case Circuit::PUBLIC: fixed(statement[x.index], lo, hi); break;
      case Circuit::XOR: for (int i : x.in) if (i) give(i, lo, hi); break;
      case Circuit::CONST: fixed(x.c, lo, hi); give(x.in[0], lo, hi); break;
      case Circuit::XTIME: {  // bit k feeds bit k + 1, and bit 7 feeds bits 0, 1, 3 and 4
        L top = lane_sum(keep(0xb, lo)) + L(_mm512_castsi512_si128(hi));
        give(x.in[0], _mm512_alignr_epi64(hi, lo, 2), _mm512_alignr_epi64(spread(top), hi, 2));
        break;
      }
      case Circuit::AFFINE: {  // bit k feeds bits k, ..., k + 4
        fixed(0x63, lo, hi);
        V l1 = _mm512_alignr_epi64(hi, lo, 2), h1 = _mm512_alignr_epi64(lo, hi, 2), s = vxor(lo, hi);
        V l2 = vxor(lo, l1), h2 = vxor(hi, h1);  // bits k and k + 1
        V l3 = _mm512_alignr_epi64(vxor(hi, h1), vxor(lo, l1), 4), h3 = _mm512_alignr_epi64(l2, h2, 4);  // k + 2 and k + 3
        give(x.in[0], vxor(s, l1, l3), vxor(s, h1, h3));
        break;
      }
      case Circuit::BITS: {
        L t[8];
        store(t, lo); store(t + 4, hi);
        for (int k = 0; k < 8; k++)
          for (int i : c.gathers[x.index][k]) out[i] += t[k];
        break;
      }
      default: break;
    }
  }
  return lane_sum(vxor(known[0], known[1]));
}

// Fills the array from the witness and the prover's randomness. Returns the value <B_R, t_R> that makes U zero.
inline L make_array(const Circuit& c, const Bytes& witness, Tape& tape, vector<L>& t) {
  Layout y(c);
  t.resize(y.size);
  fields().to_element.apply((const L*)witness.data(), t.data(), y.pads);
  tape.fill(&t[y.pads], 16 * (y.size - y.pads));
  t[y.product + 2] = t[y.product] * t[y.product + 1];
  L u;
  for (int l = 0; l < 7; l++) u += fields().up[l](t[y.sigma + l]);
  return u;
}

struct Secret { const Bytes &witness, &values; const vector<L>& array; };

// Runs the front as prover (secret given) or as verifier. Writes B on the data entries and returns v.
inline L front(const Circuit& c, const Table& f, const Bytes& statement, Transcript& tr, const Secret* secret, vector<L>& B) {
  const Fields& fl = fields();
  Layout y(c);
  size_t slots = (size_t)1 << y.m;
  vector<L> tau(c.equations() + 1), r(y.m), a, b;
  tr.draw(tau.data(), 16 * tau.size());
  L wr = tau.back(), W;
  if (secret) {
    a.resize(slots); b.resize(slots);
    factors(c, f, secret->witness, secret->values, tau.data(), a.data(), b.data());
    a.back() = wr * secret->array[y.product]; b.back() = secret->array[y.product + 1];
  }
  for (int j = 0; j < y.m; j++) {  // round j binds the highest bit of the slot index that is left
    size_t h = slots >> (j + 1);
    L mu[2];
    if (secret) {
      mu[0] = dot(a.data(), b.data(), h);
      add_to(&a[h], a.data(), h); add_to(&b[h], b.data(), h);
      mu[1] = dot(&a[h], &b[h], h);
      mu[0] += secret->array[y.pads + 2 * j]; mu[1] += secret->array[y.pads + 2 * j + 1];
    }
    tr.send(mu, 32);
    L x = r[y.m - 1 - j] = tr.draw();
    W = x * W + mu[0] + (x + x * x) * mu[1];
    if (secret) add_scaled(a.data(), &a[h], x, h), add_scaled(b.data(), &b[h], x, h);
  }
  L last[2], theta[3];
  if (secret) last[0] = a[0], last[1] = b[0];
  tr.send(last, 32);
  tr.draw(theta, 48);

  B.assign(y.size, L());
  L later = theta[2];
  for (int j = y.m; j--;) {
    L x = r[y.m - 1 - j];
    B[y.pads + 2 * j] = later; B[y.pads + 2 * j + 1] = later * (x + x * x);
    later *= x;
  }
  vector<L> eq(slots), w(128 * y.pads);
  eq_table(r.data(), y.m, ONE, eq.data());
  if (secret && (wr * eq.back()).zero()) tr.failed = true;
  B[y.product] = theta[0] * eq.back() * wr; B[y.product + 1] = theta[1] * eq.back(); B[y.product + 2] = later * wr;
  L v = theta[0] * last[0] + theta[1] * last[1] + theta[2] * (W + last[0] * last[1]) +
        weights(c, f, statement, tau.data(), r.data(), eq.data(), theta[0], theta[1], later, w.data());

  // Descent. Bit u of an element t is Tr(beta^u t). After a transpose, the claim is sum_l beta^l Tr(S_l),
  // where S_l is the sum of w[128 j + l] t_j.
  L trace[8][128], xi[128], down[128];
  for (int j = 0; j < y.pads; j++) {
    transpose(&w[128 * j], down);
    memcpy(&w[128 * j], down, sizeof down);
    if (secret) add_scaled(trace[7], down, secret->array[j], 128);
  }
  for (int l = 6; l >= 1 && secret; l--) {
    fl.up[l].apply(trace[l + 1], trace[l], 128);
    add_to(trace[l], trace[l + 1], 128);
  }
  memcpy(xi, fl.power, sizeof xi);
  for (int l = 0; l < 7; l++) {
    fl.down[l].apply(xi, down, 128);
    L nu;
    if (secret) nu = dot(down, trace[l + 1], 128) + secret->array[y.sigma + l];
    tr.send(&nu, 16);
    L delta = B[y.sigma + l] = tr.draw();
    v += fl.up[l](nu) + delta * nu;
    add_scaled(xi, down, delta, 128);
  }
  for (int j = 0; j < y.pads; j++) B[j] = dot(xi, &w[128 * j], 128);
  return v;
}
}  // namespace lp::aes
