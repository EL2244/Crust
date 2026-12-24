// The link's prover: the wallet proof's, with the lane's steps between step 1 and layer 0
#pragma once
#include "../../../shared/wallet-proof/prover.h"
#include "verifier.h"

namespace link_proof {
// A sum over 256 blocks of public weights times bits, folded two bits of the index at a time.
// If 'halves' is 2, block I has the weights of row I mod 128, times on_half[I / 128].
struct BitTerm {
  int width, halves, rows = 256;
  F on_half[2] = {1, 1};
  Table<F8> weight, value;        // value: the folded bits
  std::vector<u8> bits;           // eight to a byte, until the first fold
  BitTerm(int w, int halves) : width(w), halves(halves), weight(size_t(256) / halves * w, F8::zero()), value(size_t(64) * w), bits(size_t(256) * w) {}
  template <class T, class Add> static INLINE void nine(T* o, const T* a, int step, Add add) {  // values at x + 3 y, where digit 2 is infinity
    o[0] = a[0], o[1] = a[step], o[2] = add(o[0], o[1]), o[3] = a[2 * step], o[4] = a[3 * step], o[5] = add(o[3], o[4]);
    for (int i = 0; i < 3; i++) o[6 + i] = add(o[i], o[3 + i]);
  }
  int apart() const { return rows > 4 ? halves : 1; }
  void values(F* out, const F* eq) {
    if (rows == 4 && halves == 2)
      for (int i = 0; i < 2 * width; i++) weight[2 * width + i] = weight[i] * F8::all(on_half[1]), weight[i] = weight[i] * F8::all(on_half[0]);
    auto add = [](const F8& x, const F8& y) { return x + y; };
    for (int g = 0; g < rows / 4; g++) {
      int turn = g / apart() + g % apart() * (rows / 8);  // the two groups that share weights follow each other
      const F8* a = &weight[size_t(4) * (g / apart()) * width];
      F8 w[9];
      Sum8 product[9];
      if (rows == 256) {
        F8 sum[9] = {};
        u8 m[9];
        for (int i = 0; i < width; i++) {
          nine(w, a + i, width, add), nine(m, &bits[size_t(4) * turn * width + i], width, [](u8 x, u8 y) { return u8(x ^ y); });
          for (int k = 0; k < 9; k++) sum[k] = add_if(m[k], sum[k], w[k]);
        }
        for (int k = 0; k < 9; k++) product[k].add(sum[k], F8::all(1));
      } else
        for (int i = 0; i < width; i++) {
          F8 v[9];
          nine(w, a + i, width, add), nine(v, &value[size_t(4) * turn * width + i], width, add);
          for (int k = 0; k < 9; k++) product[k].add(w[k], v[k]);
        }
      F e = apart() == 2 ? eq[turn] * on_half[g % 2] : eq[turn];
      for (int k = 0; k < 9; k++) out[k] += e * product[k].value();
    }
  }
  void fold(const F& x, const F& y) {
    F8 X = F8::all(x), Y = F8::all(y), e[4] = {F8::all((x + 1) * (y + 1)), F8::all(x * (y + 1)), F8::all((x + 1) * y), F8::all(x * y)};
    auto four = [&](const F8* a) { F8 p = a[0] + X * (a[0] + a[width]), q = a[2 * width] + X * (a[2 * width] + a[3 * width]); return p + Y * (p + q); };
    for (size_t g = 0; g < size_t(rows / 4); g++)
      for (int i = 0; i < width; i++) {
        size_t from = 4 * g * width + i, to = g * width + i;
        if (g < size_t(rows / 4 / apart())) weight[to] = four(&weight[from]);
        if (rows < 256) { value[to] = four(&value[from]); continue; }
        F8 v = F8::zero();
        for (int k = 0; k < 4; k++) v = add_if(bits[from + k * width], v, e[k]);
        value[to] = v;
      }
    rows /= 4;
  }
};

struct Prover : wallet::Prover {
  const Link& link;
  const lane::Lane& L;
  lane::ProverTables tables;
  lane::Prover lane;
  std::vector<Shared> plan = schedule();

  explicit Prover(const Link& l) : wallet::Prover(l.circuit), link(l), L(l.lane), tables(l.lane), lane(tables), words((l.lane.bits + 63) / 64), on_lane(8 * words, 2), on_key(2 * l.lane.t1.planes, 2), on_message(64, 1), folded(64 * (2 * ROW_WORDS + 2)) {}

  // witness: the words of the hash blocks. bits: the lane's. keys: the planes of the shifted keys. The proof has proof_bytes() bytes.
  Outcome prove(const u64* witness, const lane::Lane::Bits& bits, const u8* keys, const Digest& seed, const Digest& fresh, u8* proof) {
    std::vector<u8> record(f.record_bytes());
    bool valid = load(witness, bits, seed, fresh);
    done("table");
    lane.load(bits);
    if (!valid && !careless) return Outcome::INVALID_WITNESS;
    done("load");
    commit(record.data(), keys), done("commit");
    if (!weigh() || !shared_steps(keys) || !rejoin() || !ring_switch()) return Outcome::NO_NONCE;
    done("ring switch");
    if (!claim_error().zero() && !careless) return Outcome::SELF_CHECK_FAILED;
    if (!shorten() || !open()) return Outcome::NO_NONCE;
    done("open");
    memcpy(proof, &record[8 * (4 + KD_WORDS)], link.proof_bytes());
    return Outcome::PROVED;
  }

 private:
  int words;                 // of a lane block
  BitTerm on_lane, on_key, on_message;  // the lane's weights, those of the constraints on t1, and the lane's on h
  std::vector<F> folded, first;
  F kappa, mu2;

  bool load(const u64* witness, const lane::Lane::Bits& bits, const Digest& seed, const Digest& fresh) {
    int data = 2 * f.data_cells(), zn = f.mask_places(), hash = f.hash_blocks();
    std::vector<u64> input(witness, witness + size_t(hash) * f.words);
    for (int d = 0; d < LANE_BLOCKS; d++)
      for (int w = 0; w < words; w++) {
        u64 x = 0, *p = (u64*)&bits[size_t(d + 1) * L.stride + 64 * w];
        for (int i = 0; i < 8; i++) x |= (p[i] * 0x0102040810204080 >> 56) << 8 * i;
        input.push_back(x), memcpy(&on_lane.bits[size_t(8) * (d * words + w)], &x, 8);
      }
    for (int d = 0; d < LANE_BLOCKS; d++) memcpy(&on_key.bits[d * on_key.width], &on_lane.bits[size_t(d) * on_lane.width + L.t1.pos / 8], on_key.width);
    for (int I = 0; I < hash; I++) {
      for (int w = 0; w < f.words; w++) block[(WIRES + w) * stride + I] = witness[size_t(I) * f.words + w];
      memcpy(&on_message.bits[64 * I], &witness[size_t(I) * f.words + MESSAGE - WIRES], 64);
    }
    Draws& draws = commitment.draws = {seed, fresh, input_digest(input.data(), input.size())};
    std::vector<u64> low(size_t(data) * zn);
    draws.fill(low.data(), low.size(), 0), draws.fill(commitment.key, f.key_words(), 1);
    for (int w = 0; w < data; w++) memcpy(commitment.row(w), &low[size_t(w) * zn], 8 * zn);
    for (int w = data; w < data + 6; w++) draws.fill(commitment.row(w), commitment.length(w / 2), 2 + w - data);
    for (int h = 0; h < 2; h++)
      for (int n = f.dimension(); n < commitment.length(data / 2); n++) commitment.row(data + h)[n] &= ~0ull << 32;
    if (after_draws) after_draws(*this);
    bool ok = layers.load(block, stride);
    ok &= glue.load(block);
    const u64 fixed[8] = {1, 0, 0, 0, 0, f.id, 0, 0};
    for (int i : {0, 5, 6, 7}) ok &= block[(MESSAGE + i) * stride] == fixed[i];
    for (int w = 0; w < data; w++) {
      u64* row = commitment.row(w) + zn;
      for (int d = 0; d < LANE_BLOCKS; d++) row[d] = w < words ? input[size_t(hash) * f.words + d * words + w] : 0;
      for (int k = 1; k < KINDS; k++)
        for (int c = link.first_row(k), from = w + (k - 1) * ROW_WORDS; c < link.first_row(k + 1); c++) row[c] = from < 2 * f.call_cells() ? block[from * stride + c - link.first_row(k)] : 0;
    }
    static const ByteMap cell(constants().cell);
    for (int n = 0; n < f.dimension(); n += 8) {
      store_split(pad + n, cell({wallet::load(commitment.row(data + 2) + n), wallet::load(commitment.row(data + 3) + n)}));
      store_split(mask + n, cell({wallet::load(commitment.row(data + 4) + n), wallet::load(commitment.row(data + 5) + n)}));
    }
    return ok;
  }

  void commit(u8* record, const u8* keys) {
    commitment.commit();
    std::vector<u64> cap;
    for (int i = 0; i < 4; i++) cap.push_back(block[(MESSAGE + 1 + i) * stride]);
    statement = cap;
    for (int n = 0; n < lane::KEYS; n++) for (u64 w : key_digest(link, n, keys + n * link.key_bytes())) cap.push_back(w);
    cap.insert(cap.end(), commitment.key.p, commitment.key + f.key_words());
    transcript.out = record;
    transcript.write(cap.data(), 8 * cap.size());
    cap.insert(cap.end(), commitment.root(0), commitment.root(f.roots()));
    transcript.begin(circuit.digest, cap);
    transcript.write(transcript.state.data(), 32);
    claim = F(), pads_used = 0, lambda.clear(), alpha.clear();
  }

  // After the eq rounds of layer l: the forms folded over the blocks, with pad number 'idle' at the idle position
  void fold_blocks(int l, int idle) {
    wallet::eq_table(eq, r.data(), HASH_BITS);
    layers.finish(A, B, C, eq);
    if (l == 3) glue.finish(A + 64 * GLUE_ROW, B + 64 * GLUE_ROW, C + 64 * GLUE_ROW, eq);
    A[IDLE] = pad[f.pad_place(idle)], E[0] = F(1);
  }
  // Move (P) at layer l: a was sent, and the challenges start at number c
  void factor(int l, const F& a, int c) {
    F u = U[0], gamma = kappa * challenge(c), on[3] = {gamma, u * a, u}, check = kappa * challenge(c + 1);
    absorb(gamma * E[IDLE], F()), claim += gamma * a;
    for (int k = 0; k < 3; k++) fold_digit(k ? k > 1 ? C : B : A, E, &on[k], 1, POSITIONS);
    wallet::pull_back(circuit.layers[l], weight, [&](int k, int p) { return k == 0 ? A[p] : k == 1 ? B[p] : k == 2 ? C[p] : A[p] + B[p] + C[p]; });
    for (int p = 0; p < POSITIONS && l; p++) U[p] = circuit.layers[l - 1].check[p] ? check * E[p] : weight[p];
    if (l < 3) return;
    F on_form[3 * GLUE_SLOTS], on_public[8], y[3] = {challenge(c + 3), challenge(c + 4), challenge(c + 5)};
    for (int s = 0; s < GLUE_SLOTS; s++) on_form[s] = A[64 * GLUE_ROW + s], on_form[GLUE_SLOTS + s] = B[64 * GLUE_ROW + s], on_form[2 * GLUE_SLOTS + s] = C[64 * GLUE_ROW + s];
    tensor_table(on_public, kappa * challenge(c + 2), nullptr, y, 3);
    claim += on_public[0] + on_public[5] * embed_word(f.id);
    for (int i = 0; i < 4; i++) claim += on_public[1 + i] * embed_word(statement[i]);
    inverse_eq(other);
    glue.pull_back(on_form, on_public, 8, eq, other);
  }
  void inverse_eq(F* out) const {
    F low[HASH_BITS], high[HASH_BITS];
    for (int i = 0; i < HASH_BITS; i++) { F q = inv(r[i] * (r[i] + 1)); low[i] = q * r[i], high[i] = q * (r[i] + 1); }
    tensor_table(out, F(1), low, high, HASH_BITS);
  }

  bool shared_steps(const u8* keys);
  bool rejoin();
};
}  // namespace link_proof
#include "prover_steps.h"
