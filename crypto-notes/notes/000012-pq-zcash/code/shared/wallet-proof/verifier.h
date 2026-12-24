// verifier.h: the verifier of the wallet proof, written once for two kinds of value.
// On field elements (ValueChannel, below) it checks a record. On terms (TermChannel, in terms.h) it lists the hash calls and the
// equations from which compile.h makes the verifier's program. It follows Lean's ReferenceVerifier.NL.run product by product;
// the names in brackets are Lean's.
#pragma once
#include <functional>
#include <map>
#include "circuit.h"

namespace wallet {
template <class T>
using Vec = std::vector<T>;

// A linear map with a key that names its content.
struct Map : LinearMap {
  F key;
  Map() = default;
  explicit Map(const std::function<F(int)>& f) : LinearMap(LinearMap::of(f)) {
    for (const F& x : image) key = (key + x + F(1, 1)) * THETA * CANTOR[15] + F(x.hi, key.hi);
  }
};

// The operations on values that the verifier uses besides + and *.
inline F scale(const F& c, const F& x) { return c * x; }
inline F view(const Map& m, const F& x) { return m(x); }
inline F inverse(const F& x) { return inv(x); }
inline F sum(const Vec<F>& v) {
  F s;
  for (const F& x : v) s += x;
  return s;
}

template <class T>
T at(const Vec<T>& v, size_t i) { return i < v.size() ? v[i] : T(); }
template <class T>
Vec<T> slice(const Vec<T>& v, size_t from, size_t n = size_t(-1)) {
  from = std::min(from, v.size());
  return Vec<T>(v.begin() + from, v.begin() + from + std::min(n, v.size() - from));
}
template <class T>
void append(Vec<T>& a, const Vec<T>& b) { a.insert(a.end(), b.begin(), b.end()); }
template <class Fn>
auto table(int n, Fn f) {
  Vec<decltype(f(0))> v;
  v.reserve(n);
  for (int i = 0; i < n; i++) v.push_back(f(i));
  return v;
}
template <class T>
T inner(const Vec<T>& a, const Vec<T>& b, size_t from = 0) {  // [ipk] a against b from this place on
  Vec<T> terms;
  for (size_t i = 0; i < a.size() && from + i < b.size(); i++) terms.push_back(a[i] * b[from + i]);
  return sum(terms);
}
template <class T>
Vec<T> tensor(const Vec<T>& a, const Vec<T>& b) {  // [tn] the index into a is the high part
  Vec<T> v;
  for (const T& x : a)
    for (const T& y : b) v.push_back(x * y);
  return v;
}
template <class T>
Vec<T> bit_tensor(const Vec<Vec<T>>& f, int from, int to) {  // [bt] of the pairs f[from..to), low bit first
  if (to <= from) return {T(F(1))};
  if (to == from + 1) return f[from];
  return tensor(bit_tensor(f, (from + to) / 2, to), bit_tensor(f, from, (from + to) / 2));
}
template <class T>
T pack(const Vec<T>& lanes, size_t i) { return at(lanes, 2 * i) + scale(F(0, 1), at(lanes, 2 * i + 1)); }  // [prs2] two lanes as one element
template <class T>
Vec<T> frob_all(const Vec<T>& v, int j) { return table(v.size(), [&](int i) { return frob(v[i], j); }); }
template <class T>
Vec<Vec<T>> eq_pairs(const Vec<T>& r) { return table(r.size(), [&](int i) { return Vec<T>{r[i] + T(F(1)), r[i]}; }); }
// [dgt] p0 + p1 x + p2 y + p3 x y, with the first n entries of p
template <class T>
T digit(const Vec<T>& p, const T& x, const T& y, int n = 4) {
  if (n == 1) return p[0];
  T low = p[0] + p[1] * x;
  return n > 2 ? low + (n > 3 ? p[2] + p[3] * x : p[2]) * y : low;
}

// Constants of a radix round on the points omega(0..m-1).
inline F radix_weight(int m, int d) { return m % 2 || d + 2 < m ? F(1) : point(4 + d - m); }  // [ad]
inline Vec<F> lagrange(int m, int d) {                                                        // [lag] coefficients
  Vec<F> c{F(1)};
  for (int e = 0; e < m; e++) {
    if (e == d) continue;
    F u = inv(point(e ^ d));
    c.push_back(F());
    for (int i = c.size(); i--;) c[i] = ((i ? c[i - 1] : F()) + c[i] * point(e)) * u;
  }
  return c;
}
inline F radix_mean(int m, int power) {  // sum_d a_d omega(d)^power
  F s;
  for (int d = 0; d < m; d++) {
    F t = radix_weight(m, d);
    for (int i = 0; i < power; i++) t *= point(d);
    s += t;
  }
  return s;
}

// One step of the transcript: the lanes of the message and the 25 lanes of the answer.
template <class T>
struct Step {
  Vec<T> lanes, answer;
  T message(int i) const { return pack(lanes, i); }      // [ms]
  T challenge(int i) const { return pack(answer, i + 2); }  // [co]
};

// A channel has a type Value and these members:
//   head()                          absorbs the statement, the key and the roots; gives the lanes before the roots
//   step(bytes, lag)                reads a message and its nonce
//   seed(j)                         squeeze j from the state after the roots
//   column(stratum, lane, shift)    the words of the column whose point is in these bits of an answer's lane
//   decompose(t, basis, symbol)     two lanes that hold eight symbols c_j with t = sum c_j basis_j
//   check(t, name), nonzero(t, name), finish()
template <class Channel>
struct Verifier {
  using T = typename Channel::Value;
  using V = Vec<T>;
  struct Round {  // [Rd] term of the claim, weights of its pads, folds of secret and of public tables
    T claim;
    V pads, secret, open;
  };

  const Circuit& circuit;
  const Format& f;
  Channel& channel;
  const T one{F(1)};
  Vec<Map> word_power;  // [me] a word as an element of K, raised to 2^n
  Vec<Map> symbol;      // [S4] symbol q of a lane

  // State of the descent [St].
  V head, first, claim, pads, r, weight, high, glue_weight, public_weight;
  Vec<V> low, points;
  Step<T> response, quotient;
  V seeds;
  T eta;
  Vec<int> ground;  // ground bits of the rounds so far

  Verifier(const Circuit& c, Channel& ch) : circuit(c), f(c.format), channel(ch) {
    for (int n = 0; n < 10 + Format::bits_for(f.row_parts()); n++) word_power.emplace_back([&](int i) { return i < 64 ? frob(constants().theta[i], n) : F(); });
    for (int q = 0; q < 4; q++) symbol.emplace_back([&](int i) { return i / 16 == q ? CANTOR[i % 16] : F(); });
  }

  Step<T> step(int bytes, int ground_bits, int lag = 0) {
    Step<T> y = channel.step(bytes, lag);
    ground.push_back(ground_bits);
    channel.check(view(Map([&](int i) { return i < ground_bits ? F::bit(i) : F(); }), y.answer[TAG_LANE]), "grinding");
    return y;
  }

  // [rnd] folds a digit below m of a product of s tables
  Round radix_round(int m, int s) {
    int n = s * (m - 1);
    Step<T> y = step(16 * n, f.grind(n));
    V x{one, y.challenge(0)};
    for (int i = 2; i <= n; i++) {
      int log = 31 - __builtin_clz(i), top = 1 << log;
      x.push_back(i == top ? frob(x[1], log) : i == 6 ? frob(x[3], 1) : x[top] * x[i - top]);
    }
    Round o;
    o.pads = table(n, [&](int i) { return x[i + 1] + T(radix_mean(m, i + 1)); });
    o.claim = inner(o.pads, table(n, [&](int i) { return y.message(i); }));
    for (int d = 0; d < m; d++) {
      Vec<F> c = lagrange(m, d);
      o.secret.push_back(sum(table(m, [&](int i) { return scale(c[i], x[i]); })));
      o.open.push_back(scale(inv(radix_weight(m, d)), o.secret[d]));
    }
    return o;
  }
  Vec<Round> radix_rounds(const Vec<int>& radices, int s) { return table(radices.size(), [&](int i) { return radix_round(radices[i], s); }); }
  Vec<Round> symbol_rounds() {
    auto m = f.symbol_radix();
    return radix_rounds({m.begin(), m.end()}, 2);
  }
  static V tensor3(const Vec<Round>& a, int o, V Round::*t) { return tensor(tensor(a[o].*t, a[o + 1].*t), a[o + 2].*t); }  // [t3]
  static V tensor4(const Vec<Round>& a, V Round::*t) { return tensor(tensor(a[0].*t, a[1].*t), tensor(a[2].*t, a[3].*t)); }  // [t4]
  void take(const Vec<Round>& rounds) {
    for (auto& o : rounds) claim.push_back(o.claim), append(pads, o.pads);
  }

  // The commitment, the response g, the first challenges, and step 1.
  void weigh() {
    head = channel.head();
    response = step(8 * f.response_length(), f.grind(10), Format::RESPONSE_LAG);
    for (int j = 0; j < f.seed_calls(); j++) append(seeds, slice(channel.seed(j), 0, TAG_LANE));
    for (int i = 0; i <= f.first_steps(); i++) {
      Step<T> y = i ? step(0, f.grind(10)) : response;
      for (int j = 0; j < 8; j++) first.push_back(y.challenge(j));
    }
    Step<T> y = quotient = step(32, f.grind(4));
    eta = y.challenge(0);
    T m = frob(eta, 1) * eta + eta + one;
    claim = {m * y.message(0) + m * eta * y.message(1)};
    pads = {m, m * eta};
    r = slice(first, 0, f.layer_bits());
    weight.assign(FIRST_NODE, T());
  }

  // Eq rounds on two bits at once; they renew r.
  void eq_rounds() {
    for (int b = 0; b < f.layer_bits(); b += 2) {
      bool two = b + 1 < f.layer_bits();
      int n = two ? 8 : 2;
      Step<T> y = step(16 * n, f.grind(two ? 4 : 2));
      T p = y.challenge(0), q = y.challenge(1), both = r[b] * at(r, b + 1);
      V xp{one, p, frob(p, 1)}, yp{one, q, frob(q, 1)};
      V u = table(n, [&](int k) {
        int i = k + 1;
        return xp[i % 3] * yp[i / 3] + (i < 3 ? r[b] : i % 3 ? both : r[b + 1]);
      });
      claim.push_back(inner(u, table(n, [&](int i) { return y.message(i); })));
      append(pads, u);
      r[b] = p;
      if (two) r[b + 1] = q;
    }
    points.push_back(r);
  }

  // The weights on the positions of layer l, folded by (hp, lp).
  T folded_weight(int l, const V& hp, const V& lp) {
    if (l == 3) {  // [uTop]
      V kappa = bit_tensor(table(6, [&](int i) { return V{one, first[f.layer_bits() + i]}; }), 0, 6);
      T bits = sum(table(64, [&](int i) { return scale(F::bit(i), lp[i]); }));
      V glue = table(16, [&](int j) { return j < 4 ? sum(slice(lp, 8 * j, 8)) : lp[28 + j]; });
      return inner(slice(kappa, 0, GLUE_ROW), hp) * bits + inner(glue, kappa) * (hp[GLUE_ROW] * first[f.layer_bits() + 6]);
    }
    V terms = table(56, [&](int h) { return inner(lp, weight, 64 * h) * hp[h]; });  // [uLow]
    // Check positions of layer l, and the carries that layer l + 1 reads at their own position: rows with one pattern are taken together.
    std::map<std::pair<int, Vec<int>>, V> rows;
    for (int h = 0; h < GLUE_ROW; h++) {
      Vec<int> checks, carries;
      for (int i = 0; i < 64; i++) {
        if (circuit.layers[l].check[64 * h + i]) checks.push_back(i);
        if (circuit.layers[l + 1].gate[3][64 * h + i] >= 0) carries.push_back(i);
      }
      if (checks.size()) rows[{4, checks}].push_back(high[h] * hp[h]);
      else if (carries.size()) rows[{3, carries}].push_back(high[h] * hp[h]);
    }
    for (auto& [key, hs] : rows) {
      auto& [k, places] = key;
      terms.push_back(sum(table(places.size(), [&](int i) { return low[k][places[i]] * lp[places[i]]; })) * sum(hs));
    }
    return sum(terms);
  }

  // [pull] the weights high x low[k] on the forms of layer l, pulled back to the bits and to the layer below
  void pull(int l) {
    const Layer& L = circuit.layers[l];
    Vec<V> w(FIRST_NODE + L.nodes.size());
    for (int i = POSITIONS; i < FIRST_NODE; i++) w[i] = {weight[i]};
    for (int k = 0; k < 5; k++)
      for (int p = 0; p < POSITIONS; p++)
        if (L.gate[k][p] >= 0 && (k != 3 || l == 0)) w[L.gate[k][p]].push_back(high[p / 64] * low[k < 4 ? k : 2][p % 64]);
    for (size_t i = L.nodes.size(); i--;) {
      T z = sum(w[FIRST_NODE + i]);
      for (int c : L.nodes[i])
        if (c >= 0) w[c].push_back(z);
    }
    for (int i = 0; i < FIRST_NODE; i++) weight[i] = sum(w[i]);
  }

  // [layer] step 2 for layer l
  void descend(int l) {
    eq_rounds();
    Vec<Round> rounds = radix_rounds({4, 4, 4, 4, 4, 4}, 3);
    T u = folded_weight(l, tensor3(rounds, 0, &Round::open), tensor3(rounds, 3, &Round::open));
    Step<T> y = step(16, f.grind(4));
    T a = y.message(0), gamma = y.challenge(0), ua = u * a;
    high = tensor3(rounds, 0, &Round::secret);
    V t = tensor(rounds[3].secret, rounds[4].secret);
    low.clear();
    for (const T& z : {gamma, ua, u, gamma + ua + u, y.challenge(1)}) low.push_back(tensor(t, tensor(rounds[5].secret, V{z})));
    pull(l);
    take(rounds);
    claim.push_back(gamma * a);
    pads.push_back(high[63] * low[0][63]);
    if (l < 3) return;
    V y8 = bit_tensor(table(3, [&](int i) { return V{one, y.challenge(3 + i)}; }), 0, 3);
    public_weight = tensor(y8, V{y.challenge(2)});
    append(public_weight, tensor(slice(y8, 0, f.extra_words), V{y.challenge(6)}));
    V x = table(4 + f.extra_words, [&](int i) { return view(word_power[0], head[i]); });
    claim.push_back(inner(public_weight, V{one, x[0], x[1], x[2], x[3], T(embed_word(f.id))}));
    claim.push_back(inner(slice(x, 4), public_weight, 8));
    for (int k = 0; k < 3; k++)
      for (int s = 0; s < GLUE_SLOTS; s++) glue_weight.push_back(low[k][s] * high[GLUE_ROW]);
  }

  // [glue] the term of the glue and of the statement, given the folded value word[j] of word 44 + j
  T glue(const V& word) {
    int kb = f.copy_bits, ni = f.layer_bits(), middle = (kb + ni) / 2;
    const V &r3 = points[0], &r2 = points[1];
    Vec<V> e3 = eq_pairs(r3), ratio = table(ni, [&](int i) {  // eq(r2, .) / eq(r3, .), bit by bit
      T q = inverse(r3[i] * (r3[i] + one));
      return V{(r2[i] + one) * (q * r3[i]), r2[i] * (q * (r3[i] + one))};
    });
    V el = bit_tensor(e3, 0, kb), tl = bit_tensor(ratio, 0, kb);
    T ka = inner(el, tl), eta2 = frob(eta, 1);
    V eh = tensor(bit_tensor(e3, middle, ni), bit_tensor(e3, kb, middle)), th = tensor(bit_tensor(ratio, middle, ni), bit_tensor(ratio, kb, middle));
    V ef = tensor(eh, el), tt = tensor(th, tl);
    Vec<V> scaled;  // word[j] eta^i, and with the sum over the copies for entries that move
    for (const T& z : {one, ka, eta, ka * eta, eta2, ka * eta2}) scaled.push_back(table(word.size(), [&](int j) { return word[j] * z; }));
    auto value = [&](int k) { return scaled[k / 64][k % 64]; };
    Vec<V> forms(3 * GLUE_SLOTS), linear(8 * 512);
    for (const GlueRow& q : circuit.rows) {
      T eq = q.repeated ? eh[q.instance >> kb] : ef[q.instance];
      V terms;
      for (const Entry& e : q.entries)
        for (int j = 0; j < 3; j++) {
          if (!e.coefficient[j]) continue;
          F c = embed_word(e.coefficient[j]);
          const T& t = e.moved ? th[e.block >> kb] : tt[e.block];
          int k = 64 * (2 * j + e.moved) + e.word - WIRES;
          if (q.slot < PRODUCT_SLOTS) terms.push_back(scale(c, t * value(k)));
          else linear[512 * (q.slot - PRODUCT_SLOTS) + k].push_back(scale(c, t * eq));
        }
      if (q.slot < PRODUCT_SLOTS) forms[GLUE_SLOTS * q.kind + q.slot].push_back(sum(terms) * eq);
    }
    for (int s = 0; s < 8; s++)
      for (int k = 0; k < 512; k++)
        if (linear[512 * s + k].size()) forms[2 * GLUE_SLOTS + PRODUCT_SLOTS + s].push_back(sum(linear[512 * s + k]) * value(k));
    V terms;
    for (int i = 0; i < 3 * GLUE_SLOTS; i++)
      if (forms[i].size()) terms.push_back(glue_weight[i] * sum(forms[i]));
    return sum(terms) + inner(public_weight, word, MESSAGE - WIRES) * tt[0];
  }

  // Step 3. It leaves the weights of the rows (row_fold, block_fold) and the sixteen factors of alpha.
  V row_fold, alpha_factor;
  Vec<Round> block_fold;
  std::function<T(const V&, const V&)> own_bits;  // for another layout of the table: the term on the bits, given s and the fold of the symbols
  V weigh_symbols(const V& s, int from, int symbols) {  // the weights on the symbols from word 'from' on
    return table(symbols, [&](int i) {
      return inner(table(16, [&](int j) { return weight[POSITIONS + 64 * (from + 2 * (i / 8) + j / 8) + 8 * (i % 8) + j % 8]; }), s);
    });
  }
  V fold_words(const V& s, const V& fold, int from) {  // the values of the words after the wires, when the folded symbols start at word 'from'
    auto& theta = constants().theta;
    return table(f.words, [&](int j) {
      return sum(table(8, [&](int i) { return scale(theta[8 * i], fold[(WIRES + j - from) / 2 * 8 + i]); })) *
             sum(table(8, [&](int i) { return scale(theta[i], s[j % 2 * 8 + i]); }));
    });
  }
  static T twisted(const V& a, const V& b, int j) { return inner(a, frob_all(b, j)); }  // [tw]
  void ring_switch() {
    int symbols = 8 * f.block_cells();
    Vec<Round> before = symbol_rounds();
    Step<T> y = step(16 * 16, f.grind(2));
    V s = table(16, [&](int i) { return y.message(i); });
    V sigma = table(16, [&](int j) { return y.challenge(j % 4) * y.challenge(4 + j / 4); });
    V fold = slice(tensor4(before, &Round::open), 0, symbols);
    for (const T& z : points[0]) channel.nonzero(z * (z + one), "a coordinate of r is 0 or 1");
    V by_symbol = own_bits ? V() : weigh_symbols(s, 0, symbols);
    V conjugates = table(16, [&](int j) { return sum(table(16, [&](int i) { return scale(CANTOR[i], frob(s[i], j)); })); });
    V word = own_bits ? V() : fold_words(s, fold, 0);
    claim.push_back(own_bits ? own_bits(s, fold) : inner(by_symbol, fold));
    claim.push_back(inner(conjugates, sigma));
    if (!own_bits) claim.push_back(glue(word));
    take(before);
    Vec<Round> after = symbol_rounds();
    if (f.block_bits) block_fold = {radix_round(1 << f.block_bits, 2)};
    take(after), take(block_fold);
    row_fold = slice(tensor4(after, &Round::secret), 0, symbols + 4);
    V blocks = bit_tensor(eq_pairs(r), 0, f.block_bits);
    alpha_factor = table(16, [&](int j) {
      V t = table(4, [&](int i) { return twisted(after[i].open, before[i].secret, j); });
      T z = sigma[j] * t[0] * (t[1] * t[2]) * t[3];
      for (auto& o : block_fold) z = z * twisted(o.open, blocks, j);
      return z;
    });
  }
  // [crf] the combination of the data and ring rows
  T combine_rows(const V& v) {
    if (block_fold.empty()) return inner(row_fold, v);
    int symbols = 8 * f.block_cells();
    return inner(table(1 << f.block_bits, [&](int u) {
      V rows = slice(v, symbols * u, symbols);
      if (u == 0) append(rows, slice(v, 8 * f.data_cells(), 4));
      return inner(row_fold, rows);
    }), block_fold[0].secret);
  }

  // Step 4.
  T beta, beta2;
  Round coarse, fine;  // [A], [B] the two rounds that fold n mod 16
  Step<T> folded;      // [h]
  struct Run { int from, length; T weight; };  // sixteens of places whose weights continue the low bits of r
  Vec<Run> runs;
  void shorten() {
    int cb = f.block_bits, ni = f.instance_bits, length = f.folded_length(), cut = std::min(ni, cb + 7);
    Step<T> y = step(48, f.grind(3));
    beta = y.challenge(0), beta2 = frob(beta, 1);
    coarse = radix_round(4, 2), fine = radix_round(4, 2);
    folded = step(16 * length, f.grind(f.seeds - 1 + length));
    V h = table(length, [&](int i) { return folded.message(i); });
    V lambda(f.mask_places() + 1 + pads.size());
    for (size_t i = 0; i < pads.size(); i++) lambda[f.pad_place(i)] = pads[i];
    V fold = tensor(coarse.open, fine.open);
    Vec<V> e = eq_pairs(r);
    V q0 = bit_tensor(e, cb, cb + 2), q1 = bit_tensor(e, cb + 2, cb + 4), q2 = bit_tensor(e, cb + 4, cut);
    if (runs.empty()) {
      V q3 = bit_tensor(e, cut, ni);
      for (size_t i = 0; i < q3.size(); i++) runs.push_back({int(i * q2.size()), int(q2.size()), q3[i]});
    }
    T alpha = sum(table(16, [&](int j) {
      V p = frob_all(q2, j);
      T upper = sum(table(runs.size(), [&](int i) { return inner(slice(p, 0, runs[i].length), h, runs[i].from + f.mask_places() / 16) * frob(runs[i].weight, j); }));
      return upper * (alpha_factor[j] * twisted(fine.open, q0, j) * twisted(coarse.open, q1, j));
    }));
    T padded = inner(table(length, [&](int i) { return inner(fold, lambda, 16 * i); }), h);
    channel.check(sum(V{y.message(0), beta * sum(claim), beta2 * y.message(1), beta2 * beta * y.message(2), coarse.claim, fine.claim, padded, beta * alpha}),
                  "claim on h");
  }

  // Step 5.
  void open() {
    auto& theta = constants().theta;
    int length = f.folded_length(), cells = f.data_cells(), salt = f.salt_words(), rows = f.tested_rows(), nb = f.stratum_bits();
    T zeta = folded.challenge(0);
    channel.nonzero(frob(zeta, 64) + zeta, "zeta lies in K");
    V power{one, zeta};
    for (int i = 2; i < 8; i++) power.push_back(i % 2 ? power[i - 1] * zeta : frob(power[i / 2], 1));
    int zeta_bits = std::max(8, f.sent_bits() - 4), point_levels = std::max(12, f.sent_bits());
    Vec<V> basis = table(zeta_bits, [&](int k) { return V{one, view(Map([&](int i) { return subspace(k, F::bit(i)); }), zeta)}; });
    Step<T> packed = step(2 * f.packed_length(), f.point_grind);
    V tied = table(length + 7, [&](int i) { return view(symbol[3], packed.lanes[4 * i + 3]) + (i < length ? folded.message(i) : T()); });
    V below = bit_tensor(basis, 0, 4);
    channel.check(inner(table((length + 22) / 16, [&](int i) { return inner(below, tied, 16 * i); }), bit_tensor(basis, 4, zeta_bits)), "g2 against h");
    V gamma{packed.challenge(0)};
    for (int i = 1; i < f.queries; i++) gamma.push_back(gamma.back() * gamma[0]);

    Round top = radix_round(4, 2);                  // [M]
    Vec<Round> rest = radix_rounds({4, 4, 4, 4}, 2);  // [N]
    V t = tensor4(rest, &Round::secret);
    auto fold = [&](const V& z, int from = 0) { return inner(table(4, [&](int i) { return inner(t, z, from + 256 * i); }), top.secret); };
    V z = table(std::max(f.response_length(), f.packed_length()), [&](int i) {
      T g = i < f.response_length() ? view(word_power[0], response.lanes[i]) : T();
      return i < f.packed_length() ? g + scale(F::bit(1), view(symbol[i % 4], packed.lanes[i / 4])) : g;
    });
    V sent = table(f.sent_parts(), [&](int q) { return fold(z, 1024 * q); });

    // The column key, read symbol by symbol.
    V key = table(f.key_words() / 2, [&](int i) { return pack(slice(head, 4 + f.extra_words + 2 * i, 2), 0); });
    Vec<Map> times = table(64, [&](int j) { return Map([&](int i) { return coordinate(F::bit(i) * F::bit(j / 8), j % 8); }); });  // [am]
    auto place = [&](int k) { return k < 8 * cells + 4 ? k : k + 4; };                                                          // [kro]
    V key_rows;
    Vec<V> key_folds(f.row_parts());
    for (int m = 0; m < 4 * salt; m++) {
      V ka = table(rows, [&](int k) { return view(times[m % 8 * 8 + place(k) % 8], at(key, place(k) / 8 + m / 8)); });
      key_rows.push_back(combine_rows(ka));
      for (int q = 0; q < f.row_parts(); q++) key_folds[q].push_back(fold(ka, 1024 * q));
    }
    Vec<V> multiplier = table(f.row_parts(), [&](int part) {  // [yp] xi_j times the folded powers of alpha_j, from row 1024 * part on
      return table(f.seeds, [&](int j) {
        auto x = [&](int n) { return view(word_power[n], seeds[2 * j + 1]); };
        auto q = [&](int i) { return digit(rest[i].open, x(6 - 2 * i), x(7 - 2 * i)); };
        T y = digit(top.open, x(8), x(9), (rows - 1024 * part + 255) / 256) * view(word_power[0], seeds[2 * j]) * (q(0) * q(1)) * (q(2) * q(3));
        for (int bits = part; bits; bits &= bits - 1) y = y * x(10 + __builtin_ctz(bits));
        return y;
      });
    });

    Vec<V> columns = table(f.queries, [&](int i) { return channel.column(i, packed.answer[f.point_lane(i)], f.point_shift(i)); });
    Vec<Map> in_cell = table(8, [&](int j) { return Map([&](int i) { return i % 64 / 8 == j ? CANTOR[i / 64 * 8 + i % 8] : F(); }); });  // [S8]
    Map cell([&](int i) { return constants().cell.image[i]; });                                                                        // [mc]
    Map offset([&](int i) { return i % 64 / 8 < 4 ? F() : theta[i % 64 / 8 - 4] * CANTOR[i / 64 * 8 + i % 8]; });                      // [mh]
    Map offset_mask([&](int i) { return sum(table(4, [&](int j) { return theta[j] * coordinate(F::bit(i), 4 + j); })); });             // [um]
    Vec<Map> point_bits = table(f.lane_points() * point_levels, [&](int k) {
      int from = f.point_shift(k / point_levels);
      return Map([&](int i) { return i >= from && i < from + nb ? point(1u << (i - from) >> k % point_levels) : F(); });
    });
    auto dual = [&](const V& u) { return V{sum(u), u[0] + u[2], u[0] + u[1], u[0]}; };  // [uh]
    V u0 = dual(fine.secret), u1 = dual(coarse.secret);
    V tests = table(f.queries, [&](int i) {
      const V& w = columns[i];
      V salts = table(salt / 2, [&](int j) { return pack(w, j); }), stored = table(cells + 3, [&](int j) { return pack(w, salt / 2 + j); });
      V salt_symbols = table(4 * salt, [&](int j) { return view(times[j % 8], salts[j / 8]); });
      auto mask = [&](int u) { return inner(salts, key, cells + u); };  // [kp]
      V symbols = table(rows, [&](int k) { return view(in_cell[place(k) % 8], stored[place(k) / 8]); });
      V x = table(point_levels, [&](int k) { return view(point_bits[point_levels * (i % f.lane_points()) + k], packed.answer[f.point_lane(i)]) + T(point(u32(i) << nb >> k)); });  // sigma_k of the point
      Vec<V> xf = table(point_levels, [&](int k) { return V{one, x[k]}; });
      T value = (beta * (view(cell, stored[cells + 1]) + mask(1)) + beta2 * (view(cell, stored[cells + 2]) + mask(2)) + inner(salt_symbols, key_rows) + combine_rows(symbols)) *
                (digit(u0, x[0], x[1]) * digit(u1, x[2], x[3]));
      V hint = channel.decompose(value, power, symbol[0]);
      V ca = table(8, [&](int j) { return view(symbol[j % 4], hint[j / 4]); });
      channel.check(value + inner(ca, power), "decomposition");
      T expected = inner(ca, bit_tensor(Vec<V>{{one, x[4]}, {one, x[4] + x[5]}, {one, x[4] + x[6]}}, 0, 3));  // S(x)
      T on_sent = digit(rest[0].open, x[6], x[7]) * digit(rest[1].open, x[4], x[5]) * (digit(rest[2].open, x[2], x[3]) * digit(rest[3].open, x[0], x[1])) *
                  (digit(top.open, x[8], x[9]) * inner(sent, bit_tensor(xf, 10, f.sent_bits())));
      V xl = bit_tensor(xf, 0, 4);
      T on_rows = sum(table(f.row_parts(), [&](int q) {
        return inner(table((f.seeds + 15) / 16, [&](int j) { return inner(xl, multiplier[q], 16 * j); }), bit_tensor(xf, 4, f.seed_bits())) *
               (fold(symbols, 1024 * q) + inner(salt_symbols, key_folds[q]));
      }));
      return sum(V{view(offset, stored[cells]), scale(F::bit(1), expected), view(offset_mask, mask(0)), on_sent, on_rows});
    });
    V last{inner(tests, gamma), top.claim};
    for (auto& o : rest) last.push_back(o.claim);
    channel.check(sum(last), "columns");
  }

  void run() {
    weigh();
    for (int l = 3; l >= 0; l--) descend(l);
    ring_switch();
    shorten();
    open();
    channel.finish();
  }
};

// Reads a record and runs the hash calls. The names of the checks that fail are collected.
struct ValueChannel {
  using Value = F;
  const Format& f;
  const u8* record;
  size_t at_byte = 0;
  int steps;
  Digest start, state{}, after_roots{};
  Vec<u64> cap;
  Vec<std::string> failed;
  LinearMap solver;
  bool have_solver = false;

  ValueChannel(const Circuit& c, const u8* record) : f(c.format), record(record), steps(Format::calls_for(f.cap_words())), start(c.digest), cap(f.cap_words()) {}
  u64 read(int bytes) {
    u64 w = 0;
    memcpy(&w, record + at_byte, bytes);
    at_byte += bytes;
    return w;
  }
  static Vec<F> lanes(const u64* w, int n) { return table(n, [&](int i) { return F(w[i]); }); }
  Vec<F> head() {
    for (int i = 0; i < f.head_words(); i++) cap[i] = read(8);
    for (u64& w : state) w = read(8);
    after_roots = state;
    return lanes(cap.data(), f.head_words());
  }
  Step<F> step(int bytes, int lag) {
    Step<F> y;
    int calls = Format::calls_for((bytes + 7) / 8) + lag;
    for (int j = 0; j < calls; j++) {
      u64 x[25] = {state[0], state[1], state[2], state[3]};
      for (int i = 0; i < MESSAGE_LANES && bytes > 0; i++, bytes -= 8) y.lanes.push_back(x[4 + i] = read(std::min(bytes, 8)));
      x[TAG_LANE] = f.tag(STEP, steps++, j + 1 == calls ? read(Format::NONCE_BYTES) : 0);
      keccak_f(x);
      memcpy(state.data(), x, 32);
      y.answer = lanes(x, 25);
    }
    return y;
  }
  Vec<F> seed(int j) {
    u64 x[25] = {after_roots[0], after_roots[1], after_roots[2], after_roots[3]};
    x[TAG_LANE] = f.tag(SEED, j);
    keccak_f(x);
    return lanes(x, 25);
  }
  Vec<F> column(int stratum, const F& lane, int shift) {
    int nb = f.stratum_bits();
    u32 index = u32(stratum) << nb | (lane.lo >> shift & ((1u << nb) - 1));
    Vec<u64> w = table(f.column_words(), [&](int) { return read(8); });
    u64 x[25];
    for (int j = 0, o = 0; j < f.column_calls(); j++) {
      std::fill(x + (j ? 4 : 0), x + 25, 0);
      for (int i = j ? 4 : 0; i < TAG_LANE && o < f.column_words(); i++) x[i] = w[o++];
      x[TAG_LANE] = f.tag(COLUMN, j, index);
      keccak_f(x);
    }
    for (int h = 1; h <= f.levels(); h++, index >>= 2) {  // sibling i stands at place i xor (the node's own place)
      u64 y[25] = {};
      for (u32 i = 0; i < 4; i++)
        for (int k = 0; k < 4; k++) y[4 * (i ^ (index & 3)) + k] = i ? read(8) : x[k];
      y[TAG_LANE] = f.tag(NODE, h, index >> 2);
      keccak_f(y);
      memcpy(x, y, 32);
    }
    memcpy(&cap[f.head_words() + 4 * index], x, 32);
    if (f.root_bits)
      for (int k = 0; k < 4; k++) cap[f.head_words() + 4 * (index ^ 1) + k] = read(8);
    return lanes(w.data(), w.size());
  }
  Vec<F> decompose(const F& t, const Vec<F>& basis, const Map& symbol) {
    if (!have_solver) have_solver = true, LinearMap::of([&](int j) { return symbol.image[j % 16] * basis[j / 16]; }).invert(solver);
    F c = solver(t);
    return {F(c.lo), F(c.hi)};
  }
  void check(const F& t, const char* name) {
    if (!t.zero()) failed.push_back(name + std::string(" (after step ") + std::to_string(steps) + ")");
  }
  void nonzero(const F& t, const char* name) { check(F(t.zero()), name); }
  void finish() {
    Digest s = start;
    for (int j = 0; j < Format::calls_for(f.cap_words()); j++) {
      u64 x[25] = {s[0], s[1], s[2], s[3]};
      for (int i = 0; i < MESSAGE_LANES && MESSAGE_LANES * j + i < f.cap_words(); i++) x[4 + i] = cap[MESSAGE_LANES * j + i];
      x[TAG_LANE] = f.tag(STEP, j);
      keccak_f(x);
      memcpy(s.data(), x, 32);
    }
    check(F(s != after_roots), "roots");
  }
};

// The checks that a record of format.record_bytes() bytes fails; empty if it is accepted.
inline Vec<std::string> reference_check(const Circuit& c, const u8* record) {
  ValueChannel channel(c, record);
  Verifier<ValueChannel>(c, channel).run();
  return channel.failed;
}
}  // namespace wallet
