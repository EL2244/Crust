// prover.h: the prover of the wallet proof. The stages follow the steps of the protocol and can be called one by one.
#pragma once
#include "glue.h"
#include "rounds.h"
#include "transcript.h"
#ifndef WALLET_CODE_DIGEST
#define WALLET_CODE_DIGEST 0, 0, 0, 0  // the build puts a digest of the sources here
#endif

namespace wallet {
enum class Outcome { PROVED, INVALID_WITNESS, NO_NONCE, SELF_CHECK_FAILED };

struct Prover {
  const Circuit& circuit;
  const Format& f;
  int places;     // coefficients that hold blocks
  int instances;  // blocks, and further instances that only the ring rows use
  size_t stride;
  Buffer<u64> block;  // block[w * stride + I]: word w of block I; the last two words are the ring rows
  Commitment commitment;
  Layers layers;
  Glue glue;
  Multipliers multipliers;
  Transcript transcript;
  Buffer<F> pad, mask, lambda, alpha, chi;  // the vectors pi, mu, the weights on them, and the short vector
  F claim;                                  // the verifier's running value
  int pads_used = 0;
  // For tests.
  bool careless = false;                       // go on with an invalid table, and without the check of the claim
  std::function<void(Prover&)> after_draws;    // may change the masks
  const F* patch = nullptr;                    // the challenge beta that the patched prover expects
  std::function<void(const char*)> stage_done;

  explicit Prover(const Circuit& c)
      : circuit(c), f(c.format), places(std::min(f.dimension() - f.mask_places(), 1 << (f.instance_bits - f.block_bits))), instances(places << f.block_bits),
        stride((instances + 511) / 512 * 512), block(stride * (2 * f.call_cells() + 2)), commitment(f), layers(c, f.call_blocks ? f.call_blocks : instances), glue(c, stride), multipliers(f),
        pad(size_t(1) << f.sent_bits()), mask(pad.n), lambda(pad.n), alpha(pad.n), chi(pad.n),
        eq(std::max({size_t(1) << f.instance_bits, pad.n, size_t(multipliers.columns)})), other(eq.n), U(POSITIONS), A(POSITIONS), B(POSITIONS), C(POSITIONS), E(POSITIONS),
        space(std::max<size_t>(19 * 1024, 2 * pad.n)), open_table(std::max({36 * 1024, SYMBOLS * 16 << f.block_bits, 1024 * closing_terms()})), secret_table(open_table.n),
        response(pad.n), seeds(20 * f.seed_calls()), row_weight(SYMBOLS << f.block_bits) {
    transcript.domain = f.domain;
  }

  // witness: f.words words for each block, from the counter on. The record has f.record_bytes() bytes.
  Outcome prove(const u64* witness, const Digest& seed, const Digest& fresh, u8* record) {
    if (!load(witness, seed, fresh) && !careless) return Outcome::INVALID_WITNESS;
    done("load");
    commit(record), done("commit");
    if (!weigh()) return Outcome::NO_NONCE;
    for (int l = 3; l >= 0; l--)
      if (!descend(l)) return Outcome::NO_NONCE;
    if (!ring_switch()) return Outcome::NO_NONCE;
    done("ring switch");
    F error = claim_error();
    MARK_PUBLIC(&error, 16);
    if (!error.zero() && !careless) return Outcome::SELF_CHECK_FAILED;
    if (!shorten()) return Outcome::NO_NONCE;
    done("shorten");
    if (!open()) return Outcome::NO_NONCE;
    done("open");
    return Outcome::PROVED;
  }

  // Tries again on a new fresh word if an attempt stops or its record fails the check.
  Outcome prove_checked(const u64* witness, const Digest& seed, const std::function<Digest()>& fresh, const std::function<bool(const u8*)>& check, u8* record, int tries = 3) {
    Outcome o = Outcome::NO_NONCE;
    while (tries-- && o != Outcome::INVALID_WITNESS)
      if ((o = prove(witness, seed, fresh(), record)) == Outcome::PROVED) {
        if (check(record)) break;
        o = Outcome::SELF_CHECK_FAILED;
      }
    return o;
  }

  // Draws the masks, computes the wires, tests the witness and fills the table.
  bool load(const u64* witness, const Digest& seed, const Digest& fresh) {
    int cells = f.block_cells(), data = 2 * f.data_cells(), zn = f.mask_places();
    for (int I = 0; I < f.blocks; I++)
      for (int w = 0; w < f.words; w++) block[(WIRES + w) * stride + I] = witness[size_t(I) * f.words + w];
    Draws& draws = commitment.draws = {seed, fresh, input_digest(witness, size_t(f.blocks) * f.words)};
    std::vector<u64> low(size_t(data) * zn);
    draws.fill(low.data(), low.size(), 0), draws.fill(commitment.key, f.key_words(), 1);
    for (int w = 0; w < data; w++) memcpy(commitment.row(w), &low[size_t(w) * zn], 8 * zn);
    for (int w = data; w < data + 6; w++) draws.fill(commitment.row(w), commitment.length(w / 2), 2 + w - data);
    for (int h = 0; h < 2; h++)  // beyond the dimension, this cell holds only the offset
      for (int n = f.dimension(); n < commitment.length(data / 2); n++) commitment.row(data + h)[n] &= ~0ull << 32;
    if (after_draws) after_draws(*this);
    for (int h = 0; h < 2; h++)
      for (int c = 0; c < places; c++) block[(2 * cells + h) * stride + (c << f.block_bits)] = u32(commitment.row(data + h)[zn + c]);
    bool ok = layers.load(block, stride);
    ok &= glue.load(block);
    const u64 fixed[8] = {1, 0, 0, 0, 0, f.id, 0, 0};
    for (int i : {0, 5, 6, 7}) ok &= block[(MESSAGE + i) * stride] == fixed[i];
    for (int u = 0; u < 1 << f.block_bits; u++)
      for (int w = 0; w < 2 * cells; w++)
        for (int c = 0; c < places; c++) commitment.row(2 * cells * u + w)[zn + c] = block[w * stride + (c << f.block_bits) + u];
    static const ByteMap cell(constants().cell);
    for (int n = 0; n < f.dimension(); n += 8) {
      store_split(pad + n, cell({wallet::load(commitment.row(data + 2) + n), wallet::load(commitment.row(data + 3) + n)}));
      store_split(mask + n, cell({wallet::load(commitment.row(data + 4) + n), wallet::load(commitment.row(data + 5) + n)}));
    }
    MARK_PUBLIC(&ok, 1);
    return ok;
  }

  // The commitment and the first steps, which absorb the statement, the key and the roots.
  void commit(u8* record, bool encode = true) {
    if (encode) commitment.commit();
    std::vector<u64> cap;
    for (int i = 0; i < 4 + f.extra_words; i++) cap.push_back(block[(i < 4 ? MESSAGE + 1 + i : KEY + i - 4) * stride]);
    cap.insert(cap.end(), commitment.key.p, commitment.key + f.key_words());
    transcript.out = record;
    transcript.write(cap.data(), 8 * cap.size());
    MARK_PUBLIC(cap.data(), 8 * cap.size());
    statement.assign(cap.begin(), cap.begin() + 4 + f.extra_words);
    cap.insert(cap.end(), commitment.root(0), commitment.root(f.roots()));
    transcript.begin(circuit.digest, cap);
    transcript.write(transcript.state.data(), 32);
    claim = F(), pads_used = 0, lambda.clear(), alpha.clear();
  }

  // Sends n words under the next pads, or in the clear.
  bool send(F* m, int n, int degree, bool padded, const Transcript::Test& test = nullptr, int cap = 0) {
    for (int i = 0; i < n && padded; i++) m[i] += pad[f.pad_place(pads_used + i)];
    return transcript.send(m, 16 * n, f.grind(degree), test, 0, cap);
  }
  void absorb(const F& factor, const F& word) { claim += factor * word, lambda[f.pad_place(pads_used++)] = factor; }  // a padded word joins the claim
  F challenge(int i) const { return transcript.answer.challenge(i); }

  // The response g, the first challenges, and step 1.
  bool weigh() {
    int ni = f.layer_bits();
    if (!seeds_fixed) transcript.seeds(seeds, f.seed_calls()), multipliers.set(seeds);
    if (!skip_response) multipliers.respond(response, commitment);
    done("response");
    if (!transcript.send(response, 8 * f.response_length(), f.grind(10), nullptr, Format::RESPONSE_LAG)) return false;
    std::vector<F> first;
    for (int i = 0; i <= f.first_steps(); i++) {
      if (i && !send(nullptr, 0, 10, false)) return false;
      for (int j = 0; j < 8; j++) first.push_back(challenge(j));
    }
    r.assign(first.begin(), first.begin() + ni);
    F kappa[64], on_constraint[16], m[2];
    tensor_table(kappa, F(1), nullptr, &first[ni], 6);
    for (int j = 0; j < 16; j++) on_constraint[j] = kappa[j] * first[ni + 6];
    U.clear();
    for (int p = 0; p < 64 * GLUE_ROW; p++) U[p] = p % 64 ? times_x(U[p - 1]) : kappa[p / 64];
    for (int s = 0; s < GLUE_SLOTS; s++) U[64 * GLUE_ROW + s] = on_constraint[glue_constraint(s)];
    eq_table(eq, r.data(), ni);
    glue.quotients(m, eq, on_constraint);
    if (!send(m, 2, 4, true)) return false;
    F eta = challenge(0), modulus = square(eta) * eta + eta + F(1);
    absorb(modulus, m[0]), absorb(modulus * eta, m[1]);
    glue.evaluate(eta, on_constraint);
    weight.assign(FIRST_NODE, F());
    done("glue");
    return true;
  }

  // Step 2 for layer l.
  bool descend(int l) {
    if (!eq_rounds(l)) return false;
    eq_table(eq, r.data(), f.instance_bits);
    layers.finish(A, B, C, eq);
    if (l == 3) glue.finish(A + 64 * GLUE_ROW, B + 64 * GLUE_ROW, C + 64 * GLUE_ROW, eq);
    A[IDLE] = pad[f.pad_place(pads_used + 54)];
    done("fold");
    E[0] = F(1);
    for (size_t n = POSITIONS / 4, made = 1; n; n /= 4, made *= 4) {
      alignas(64) F h[10], secret[4], open[4];
      triple_product(h, U, A, B, C, n, space);
      if (!radix_message(h, 4, 9, true, secret, open)) return false;
      fold_digit(U, U, open, 4, n), fold_digit(A, A, secret, 4, n), fold_digit(B, B, secret, 4, n), fold_digit(C, C, secret, 4, n);
      for (size_t i = made; i--;)
        for (int d = 4; d--;) E[4 * i + d] = E[i] * secret[d];
    }
    F a = A[0], u = U[0];
    if (!send(&a, 1, 4, false)) return false;
    a = sent(0);
    F gamma = challenge(0), on[3] = {gamma, u * a, u};
    absorb(gamma * E[IDLE], F()), claim += gamma * a;
    for (int k = 0; k < 3; k++) fold_digit(k ? k > 1 ? C : B : A, E, &on[k], 1, POSITIONS);
    wallet::pull_back(circuit.layers[l], weight, [&](int k, int p) { return k == 0 ? A[p] : k == 1 ? B[p] : k == 2 ? C[p] : A[p] + B[p] + C[p]; });
    for (int p = 0; p < POSITIONS && l; p++) U[p] = circuit.layers[l - 1].check[p] ? challenge(1) * E[p] : weight[p];
    if (l == 3) {
      F on_form[3 * GLUE_SLOTS], on_public[16], y[3] = {challenge(3), challenge(4), challenge(5)}, low[Format::MAX_INSTANCE_BITS], high[Format::MAX_INSTANCE_BITS];
      for (int s = 0; s < GLUE_SLOTS; s++) on_form[s] = A[64 * GLUE_ROW + s], on_form[GLUE_SLOTS + s] = B[64 * GLUE_ROW + s], on_form[2 * GLUE_SLOTS + s] = C[64 * GLUE_ROW + s];
      tensor_table(on_public, challenge(2), nullptr, y, 3), tensor_table(on_public + 8, challenge(6), nullptr, y, 3);
      claim += on_public[0] + on_public[5] * embed_word(f.id);
      for (size_t i = 0; i < statement.size(); i++) claim += on_public[i < 4 ? 1 + i : 4 + i] * embed_word(statement[i]);
      for (int i = 0; i < f.instance_bits; i++) low[i] = inv(r[i] + F(1)), high[i] = inv(r[i]);
      tensor_table(other, F(1), low, high, f.instance_bits);
      glue.pull_back(on_form, on_public, 8 + f.extra_words, eq, other);
    }
    done("positions");
    return true;
  }

  bool ring_switch();
  F claim_error();  // zero for a valid table
  F weight_of_row(int row) const { return row_weight[row / (8 * f.block_cells()) * SYMBOLS + row % (8 * f.block_cells())]; }
  const F* folded_weights() const { return open_table; }
  bool shorten();
  bool open();

  std::vector<F> r, weight;       // the point, and the weights on the layer below and on the bits
  std::vector<u64> statement;
  std::vector<u32> points;
  bool seeds_fixed = false, skip_response = false;  // for tests that replay answers

 protected:
  Buffer<F> eq, other, U, A, B, C, E, space, open_table, secret_table;
  Buffer<u64> response, seeds;
  enum { SYMBOLS = 400 };  // at least those of a block
  Buffer<F> row_weight;    // [block * SYMBOLS + symbol]
  F beta, coarse[4], fine[4];

  int closing_terms() const { return (f.sent_parts() + f.queries * f.row_parts() + 3) / 4 * 4; }

  void done(const char* stage) { if (stage_done) stage_done(stage); }
  F sent(int i, int n = 1) const {  // word i of the last message of n words, as written
    F x;
    memcpy((void*)&x, transcript.out - Format::NONCE_BYTES - 16 * (n - i), 16);
    return x;
  }
  static F times_x(const F& a) { return F(a.lo << 1 ^ (0x87 & -(a.hi >> 63)), a.hi << 1 | a.lo >> 63); }
  Digest input_digest(const u64* witness, size_t n) const {  // of the format, the code and the witness, which holds the statement
    size_t calls = (n + 127) / 128;
    Simd s[25];
    for (int i = 0; i < 4; i++) s[i] = splat(circuit.digest[i]);
    for (size_t j = 0; j < calls; j++) {
      for (size_t i = 0, o = 128 * j; i < 21; i++, o += 8) s[4 + i] = i >= 16 ? zero() : o + 8 <= n ? wallet::load(witness + o) : vec_of([&](int e) { return o + e < n ? witness[o + e] : 0; });
      s[TAG_LANE] = vec_of([&](int e) { return tag(WITNESS, e, j); });
      keccak8(s);
    }
    hash_calls += 8 * calls;
    u64 all[36] = {WALLET_CODE_DIGEST};
    memcpy(all + 4, s, 256);
    Digest d = circuit.digest;
    chain(d, INPUT, all, 36);
    return d;
  }
  // Sends coefficients 1..degree of h, and gives the folds for the challenge.
  bool radix_message(F* h, int m, int degree, bool padded, F* secret, F* open, const Transcript::Test& test = nullptr, int cap = 0) {
    if (!send(h + 1, degree, degree, padded, test, cap)) return false;
    const Radix& R = Radix::of(m);
    F x = challenge(0), power = x;
    for (int i = 1; i <= degree && padded; i++, power *= x) absorb(power + R.mean[i], sent(i - 1, degree));
    R.at(x, secret, open);
    return true;
  }
  // One round on open_table and secret_table, which have m n entries.
  bool radix_round(int m, size_t n, bool padded, F* secret, F* open, const Transcript::Test& test = nullptr, int cap = 0) {
    alignas(64) F h[2 * Radix::MAX];
    Radix::of(m).product(h, open_table, secret_table, n);
    if (!radix_message(h, m, 2 * (m - 1), padded, secret, open, test, cap)) return false;
    fold_digit(open_table, open_table, open, m, n), fold_digit(secret_table, secret_table, secret, m, n);
    return true;
  }
  // The products of the Lagrange values at x with the given words have rank 128.
  static bool spans(const F& x, const F* with, int n) {
    F secret[4], open[4];
    Radix::of(4).at(x, secret, open);
    std::vector<F> v(4 * n);
    for (int d = 0; d < 4; d++) add_scaled(&v[d * n], secret[d], with, n);
    return rank(v) == 128;
  }
  bool eq_rounds(int l);
  // For a lane: its term in the eq rounds of layer 0, and the folded words of a table that the layers do not hold;
  // eq then holds the weights of the table's rows.
  std::function<void(F* values, const F* weight)> lane_values;
  std::function<void(const F& x, const F& y)> lane_fold;
  const F* folded_words = nullptr;
};
}  // namespace wallet
#include "prover_steps.h"
