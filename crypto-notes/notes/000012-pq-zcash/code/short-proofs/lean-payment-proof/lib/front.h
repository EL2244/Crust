// The front: from the circuit to one L-linear claim about the array, in the dense or the structured variant.
// Prover and verifier run the same code. The prover computes each message; the verifier has read them all.
#pragma once
#include <memory>
#include "circuit.h"
#include "hash.h"

namespace lp {
inline int ceil_log(size_t n) { int m = 0; while ((size_t)1 << m < n) m++; return m; }

struct Front {
  const Circuit& c;
  bool dense;
  int n, v, witness;                  // calls, their logarithm, witness words
  static constexpr int PRODUCTS = 0, UPSILON = 3 * LAYERS, PADS = UPSILON + 7;  // offsets after the witness
  struct Round { int messages, challenges; };
  vector<Round> schedule;
  int entries;                        // the size of the array

  static int lanes(int layer) { return layer == LAYERS - 1 ? SLOT_LANES - 3 : SLOT_LANES; }  // no output reads the state's last five lanes, which have three slot lanes
  int glue(int layer) const { return layer ? 0 : c.slots.size(); }
  // The products of a stage's sumcheck, without the random one: blocks of 128 slots, or the slots of one call.
  int products(int layer) const { return dense ? (n * lanes(layer) + (glue(layer) + 63) / 64 + 1) / 2 : 64 * lanes(layer) + glue(layer); }
  Front(const Circuit& circuit, bool d) : c(circuit), dense(d), n(c.calls.size()), v(ceil_log(n)), witness(c.word.size()) {
    auto add = [&](int times, int m, int k) { while (times--) schedule.push_back({m, k}); };
    add(1, 0, c.equations + (dense ? 26 + n + 1 : 0));
    if (!dense) add(v - 1, 2, 1), add(1, 2, 28);
    for (int l = LAYERS - 1; l >= 0; l--) { dense ? add(7, 1, 1) : add(v, 2, 1); add(ceil_log(products(l) + 1), 2, 1); add(1, 2, l ? 4 : 3); }
    add(7, 1, 1);
    entries = witness + PADS + messages() - 2 * LAYERS - 7;
  }
  int messages() const { int m = 0; for (auto r : schedule) m += r.messages; return m; }
  vector<L> make_array(Tape& tape, int capacity, L& fold_sum) const {
    vector<L> a(capacity);
    fields().to_element.apply((const L*)c.word.data(), a.data(), witness);
    tape.fill(&a[witness], 16 * (capacity - witness));
    for (int l = 0; l < LAYERS; l++) { L* p = &a[witness + 3 * l]; p[2] = p[0] * p[1]; }
    fold_sum = L();
    for (int t = 0; t < 7; t++) fold_sum += fields().up[t](a[witness + UPSILON + t]);
    return a;
  }
  struct Script { vector<L> sent, drawn; };
  Script read(Transcript& t) const {  // the verifier's pass over the hashes
    Script s;
    for (auto r : schedule) {
      s.sent.resize(s.sent.size() + r.messages); s.drawn.resize(s.drawn.size() + r.challenges);
      t.send(s.sent.data() + s.sent.size() - r.messages, 16 * r.messages);
      t.draw(s.drawn.data() + s.drawn.size() - r.challenges, 16 * r.challenges);
    }
    return s;
  }
};

struct FrontRun {
  const Front& f;
  const Circuit& c;
  const Fields& F = fields();
  const L* array = nullptr;           // prover only
  Transcript* t = nullptr;            // prover only
  Front::Script script;
  size_t round = 0, at_sent = 0, at_drawn = 0;
  int next_pad;
  // The claim is K + R = T. Terms of R wait in 'terms' for the factors that later rounds put on R.
  struct Term { int entry, power; L coef; size_t epoch; };  // entry -1: a constant; power t >= 0: phi^(2^t)
  vector<Term> terms;
  vector<L> factors, B;
  L T;
  vector<int> dense_index, dense_word;
  vector<std::array<L, 128>> bit_weights;
  bool masks_vanish = false;          // a random product got weight zero: the prover must start again

  FrontRun(const Front& front, int capacity) : f(front), c(front.c), next_pad(f.witness + Front::PADS), B(capacity), dense_index(f.witness, -1) {
    bit_weights.reserve(f.dense ? f.witness : 64);
  }
  L* weights_of(int word) {
    if (dense_index[word] < 0) dense_index[word] = dense_word.size(), dense_word.push_back(word), bit_weights.emplace_back();
    return bit_weights[dense_index[word]].data();
  }
  void add_bit(int bit, L w) { weights_of(bit / 128)[bit % 128] += w; }
  void add_term(int entry, L coef, int power = -1) { terms.push_back({entry, power, coef, factors.size()}); }
  void scale_rest(L s) { factors.push_back(s); T *= s; }
  // One round: m holds the prover's messages, or receives those that the verifier read. Returns the challenges.
  const L* exchange(L* m) {
    auto r = f.schedule[round++];
    if (array) {
      script.drawn.resize(at_drawn + r.challenges);
      t->send(m, 16 * r.messages);
      t->draw(&script.drawn[at_drawn], 16 * r.challenges);
    } else if (r.messages) memcpy((void*)m, &script.sent[at_sent], 16 * r.messages);
    at_sent += r.messages; at_drawn += r.challenges;
    return &script.drawn[at_drawn - r.challenges];
  }
  const L* product_round(L m0, L m2) {
    int p = next_pad; next_pad += 2;
    L m[2];
    if (array) m[0] = m0 + array[p], m[1] = m2 + array[p + 1];
    const L* ch = exchange(m);
    L rho = ch[0], q = rho + rho * rho;
    scale_rest(rho);
    T += m[0] + q * m[1];
    add_term(p, ONE); add_term(p + 1, q);
    return ch;
  }
  // Seven rounds on sum_i w[i] Tr(z[i]); the first 128 weights are the powers of beta. Returns the map on weights.
  LinearMap descend(vector<L> w, const vector<L>& z, bool last) {
    vector<L> trace[8], d(w.size());
    if (array) { trace[7] = z; for (int s = 6; s > 0; s--) { trace[s] = z; F.up[s].apply(trace[s + 1].data(), trace[s].data(), z.size()); add_to(trace[s].data(), trace[s + 1].data(), z.size()); } }
    for (int s = 0; s < 7; s++) {
      F.down[s].apply(w.data(), d.data(), w.size());
      L m;
      if (array) m = dot(d.data(), trace[s + 1].data(), w.size());
      int p = last ? -1 : next_pad++;
      if (array && !last) m += array[p];
      if (last) for (auto& x : terms) if (x.power == s) { x.coef = F.down[s](x.coef); if (array) m += x.coef * array[x.entry]; }
      L eta = *exchange(&m);
      T += F.up[s](m) + eta * m;
      if (last) { for (auto& x : terms) if (x.power == s) B[x.entry] += eta * x.coef; }
      else add_term(p, ONE, s), add_term(p, eta);
      add_scaled(w.data(), d.data(), eta, w.size());
    }
    return LinearMap(w.data());
  }
  struct Stage { LinearMap xi; vector<L> e1, e2; L rest; size_t before, after; };
  // The sumcheck over slots and the closing round. w_r is this stage's weight for the random product, and then the next one's.
  void close_stage(int layer, vector<L>& a, vector<L>& b, L& w_r, Stage& st) {
    int count = f.products(layer), m = ceil_log(count + 1), p = f.witness + 3 * layer;
    if (array) { a.resize(count); b.resize(count); a.resize(1 << m); b.resize(1 << m); a[count] = w_r * array[p]; b[count] = array[p + 1]; }
    vector<L> rho(m);
    st.rest = ONE;
    L mask = w_r;
    for (int j = m - 1; j >= 0; j--) {
      int h = 1 << j;
      L m0, m2;
      if (array) {
        m0 = dot(a.data(), b.data(), h);
        add_to(&a[h], a.data(), h); add_to(&b[h], b.data(), h);
        m2 = dot(&a[h], &b[h], h);
      }
      rho[j] = *product_round(m0, m2);
      st.rest *= rho[j];
      mask *= count >> j & 1 ? rho[j] : rho[j] + ONE;
      if (array) add_scaled(a.data(), &a[h], rho[j], h), add_scaled(b.data(), &b[h], rho[j], h);
    }
    masks_vanish |= mask.zero();
    L s[2];
    if (array) s[0] = a[0], s[1] = b[0];
    const L* th = exchange(s);
    T += s[0] * s[1];
    scale_rest(th[0]);
    T += th[1] * s[0] + th[2] * s[1];
    st.rest *= th[0]; st.after = factors.size();
    st.e1.resize(1 << m); st.e2.resize(1 << m);
    eq_table(rho.data(), m, th[1], st.e1.data()); eq_table(rho.data(), m, th[2], st.e2.data());
    add_term(p, st.e1[count] * w_r); add_term(p + 1, st.e2[count]);
    if (layer) { w_r = th[3]; add_term(p - 1, w_r); }
  }
  L slot_value(const Circuit::Slot& s, const vector<L>& alpha) const {
    L a;
    for (auto& x : s.terms) a += alpha[x.eq] * (x.type == Circuit::WORD ? array[x.index] : x.type == Circuit::CONSTANT || c.bit(x.index) ? x.value : L());
    return a;
  }
  static void set_words(Weights& w, int word, L coef, int from = 0, int to = 128) {  // weights coef * dual[u] on a word of a state
    if (word == 12) to = 64;
    scale(&w[2 * word][0] + from, fields().dual + from, coef, to - from);
  }
  static void top_weights(CallWeights& w, const L* parts, const L* meets, L factor) {
    for (int i = 20; i < 25; i++) w.seg[4][i] = {};
    set_words(w.seg[4], 0, parts[0], 0, 1); set_words(w.seg[4], 0, parts[1], 1);
    for (int j = 1; j < 10; j++) set_words(w.seg[4], j, parts[j + 1]);
    for (int j = 0; j < 26; j++) set_words(w.seg[j / 13 * 2], j % 13, meets[j] * factor);
    for (int s : {0, 2}) memcpy(&w.seg[s + 1], &w.seg[s], 25 * sizeof(WLane));
  }
  static void bottom_weights(const CallWeights& w, vector<L>& out) {  // 11 words of input, then 25 of committed states
    out.assign(36 * 128, L());
    memcpy((void*)out.data(), &w.seg[0], 21 * sizeof(WLane));
    for (int s = 1; s < 5; s++) add_to(&out[11 * 128 + (s > 2) * 1600], &w.seg[s][0][0], 1600);
  }
  void fixed_inputs(const Circuit::Call& call, const L* w, L factor) {  // constants and pieces in a call's input
    L k;
    for (int j = 0; j < 11; j++) {
      if (u128 x = call.in[j].constant) k += select_sum(w + 128 * j, x) + select_sum(w + 128 * j + 64, x >> 64);
      for (auto& p : call.in[j].pieces) add_scaled(weights_of(p.bit / 128) + p.bit % 128, w + 128 * j + p.at, factor, p.len);
    }
    T += k * factor;
  }
  vector<L> output_weights(const L* alpha) const {
    vector<L> d((size_t)Circuit::PARTS << f.v);
    for (auto& x : c.terms) if (x.type == Circuit::OUTPUT) d[x.index * Circuit::PARTS + x.part] += alpha[x.eq];
    return d;
  }
  vector<L> scaled(const L* alpha, size_t epochs) const {
    L s = ONE;
    for (size_t i = 0; i < epochs; i++) s *= factors[i];
    vector<L> r(c.equations);
    scale(r.data(), alpha, s, r.size());
    return r;
  }
  void run_dense(const vector<L>& tau);
  void run_structured(const vector<L>& tau);
  // Applies the waiting factors, runs the last descent and completes B. Each group is a call's words under a common factor.
  void finish(const L* alpha, const vector<L>& group_factor, const vector<L>& group_weights) {
    vector<L> later(factors.size() + 1, ONE), all = scaled(alpha, factors.size());
    for (size_t i = factors.size(); i--;) later[i] = later[i + 1] * factors[i];
    for (int s = 0; s < 7; s++) add_term(f.witness + Front::UPSILON + s, ONE, s);
    for (auto& x : terms) { x.coef *= later[x.epoch]; if (x.entry < 0) T += x.coef; else if (x.power < 0) B[x.entry] += x.coef; }
    for (auto& x : c.terms)
      if (x.type == Circuit::WORD) B[x.index] += all[x.eq];
      else if (x.type == Circuit::BIT) add_bit(x.index, all[x.eq] * x.value);
      else if (x.type == Circuit::CONSTANT) T += all[x.eq] * x.value;
    size_t groups = group_factor.size();
    vector<L> w(F.power, F.power + 128), z(128 * (groups + 1)), G(group_weights.size()), y(128);
    for (auto& x : bit_weights) { transpose(x.data(), y.data()); memcpy((void*)x.data(), y.data(), 2048); }
    for (size_t j = 0; j < G.size(); j += 128) transpose(&group_weights[j], &G[j]);
    auto word_of = [&](int g, int j) { return j < 11 ? c.calls[g].in[j].word : c.calls[g].states + j - 11; };
    if (array) {
      w.resize(z.size());
      vector<Acc> acc(32);
      auto add = [&](const L* g, L s) { V x = spread(s); for (int i = 0; i < 32; i++) acc[i].add(load(g + 4 * i), x); };
      auto flush = [&](L* o) { for (int i = 0; i < 32; i++) store(o + 4 * i, acc[i].lanes()), acc[i] = Acc(); };
      for (size_t i = 0; i < dense_word.size(); i++) add(bit_weights[i].data(), array[dense_word[i]]);
      flush(z.data());
      for (size_t g = 0; g < groups; g++) {
        for (int j = 0; j < 36; j++) if (int e = word_of(g, j); e >= 0) add(&G[128 * j], array[e]);
        flush(&z[128 * (g + 1)]);
        scale(&w[128 * (g + 1)], F.power, group_factor[g], 128);
      }
    }
    LinearMap xi = descend(w, z, true);
    xi.apply(F.power, y.data(), 128);
    for (size_t i = 0; i < dense_word.size(); i++) B[dense_word[i]] += dot(bit_weights[i].data(), y.data(), 128);
    for (size_t g = 0; g < groups; g++) {
      scale(y.data(), F.power, group_factor[g], 128);
      xi.apply(y.data(), y.data(), 128);
      for (int j = 0; j < 36; j++) if (int e = word_of(g, j); e >= 0) B[e] += dot(&G[128 * j], y.data(), 128);
    }
  }
  void run() {
    if (array) script.drawn.reserve(f.schedule[0].challenges + 4 * f.schedule.size() + 32);
    const L* ch = exchange(nullptr);
    vector<L> tau(ch, ch + f.schedule[0].challenges);
    f.dense ? run_dense(tau) : run_structured(tau);
  }
};
}  // namespace lp
#include "front_dense.h"
#include "front_structured.h"
