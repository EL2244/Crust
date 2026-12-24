// glue.h: the prover's side of the constraints between blocks.
#pragma once
#include <unordered_map>
#include "layers.h"

namespace wallet {
// out[j] = sum_i weight[i] table[i * width + j]
inline void combine_rows(F* out, const F* table, int width, int rows, const F* weight) {
  std::vector<Wide> sum(width / 4);
  for (int i = 0; i < rows; i++) {
    Simd w = splat(weight[i]);
    for (int j = 0; j < width / 4; j++) sum[j].add(w, load(table + size_t(i) * width + 4 * j));
  }
  for (int j = 0; j < width / 4; j++) store(out + 4 * j, sum[j].reduce());
}

struct Glue {
  // The forms of one kind at the slots that have rows: three coordinates in K for each instance and slot, then values in F.
  struct Forms {
    std::vector<int> slots;
    int index[GLUE_SLOTS], width = 0;
    Buffer<u64> coordinate[3];
    Buffer<F> value;
  };
  enum { A, B, C, LINEAR };
  const Circuit& circuit;
  int instances = 8;
  size_t stride;  // of the planes of words
  Forms forms[4];
  PairTable products;  // layer 3: p = weight * A, q = B
  PairTable words;     // layer 2: p = G / eq, q = the words
  bool valid = false;

  Glue(const Circuit& c, size_t plane_stride) : circuit(c), stride(plane_stride) {
    bool used[4][GLUE_SLOTS] = {};
    for (auto& r : c.rows) {
      used[family(r)][r.slot] = true;
      if (r.kind < 2) used[A][r.slot] = used[B][r.slot] = true;
      instances = std::max<int>(instances, (r.instance + c.copies(r) + 7) / 8 * 8);
    }
    for (int k = 0; k < 4; k++) {
      for (int s = 0; s < GLUE_SLOTS; s++) {
        forms[k].index[s] = used[k][s] ? forms[k].slots.size() : -1;
        if (used[k][s]) forms[k].slots.push_back(s);
      }
      forms[k].width = (forms[k].slots.size() + 3) / 4 * 4;
      for (auto& b : forms[k].coordinate) b.resize(size_t(instances) * forms[k].width);
      forms[k].value.resize(size_t(instances) * forms[k].width);
    }
    products.resize(instances, forms[A].width), words.resize((c.format.hash_blocks() + 7) / 8 * 8, c.format.words);
    present.resize(size_t(instances) * PRODUCT_SLOTS);
    std::unordered_map<u64, u32> number{{1, 0}};
    for (auto& r : c.rows) {
      first_term.push_back(terms.size());
      for (auto& e : r.entries)
        for (int k = 0; k < 3; k++)
          if (e.coefficient[k]) {
            auto [known, added] = number.try_emplace(e.coefficient[k], coefficient.size());
            if (added) coefficient.push_back(e.coefficient[k]), embedded_coefficient.push_back(embed_word(e.coefficient[k]));
            terms.push_back({u32(e.word * stride + e.block), u32(e.block * words.width + e.word - WIRES), known->second, u8(k), e.moved});
            for (int y = 0; y < c.copies(r) && r.kind < 2; y++) present[(r.instance + y) * PRODUCT_SLOTS + r.slot] |= 1 << (k + 4 * r.kind);
          }
    }
    first_term.push_back(terms.size());
    quotient.resize(size_t(16) * instances), remainder.resize(size_t(48) * instances), embedded.resize(size_t(16) * instances), padded.resize(words.p.n);
  }

  // Evaluates the forms on the words; false if a constraint fails.
  bool load(const u64* block) {
    parallel_for((circuit.rows.size() + 255) / 256, [&](int part, int) {
      for (size_t i = 256 * part; i < std::min(circuit.rows.size(), size_t(256) * part + 256); i++) {
        const GlueRow& r = circuit.rows[i];
        Forms& t = forms[family(r)];
        for (int y = 0; y < circuit.copies(r); y++) {
          F sum[3];
          for (u32 j = first_term[i]; j < first_term[i + 1]; j++) {
            const Term& e = terms[j];
            u64 x = block[e.source + e.moved * y];
            sum[e.power] += e.coefficient ? clmul(coefficient[e.coefficient], x) : F(x);
          }
          for (int k = 0; k < 3; k++) t.coordinate[k][size_t(r.instance + y) * t.width + t.index[r.slot]] = k_reduce(sum[k]);
        }
      }
    });
    u64 bad = 0;
    for (int I = 0; I < instances; I++)
      for (int j = 0; j < 16; j++) {
        F s[5];
        for (int slot = j < 4 ? 8 * j : 28 + j; slot < (j < 4 ? 8 * j + 8 : 29 + j); slot++) {
          const Forms& c = forms[slot < PRODUCT_SLOTS ? C : LINEAR];
          for (int k = 0; k < 3 && c.index[slot] >= 0; k++) s[k].lo ^= c.coordinate[k][size_t(I) * c.width + c.index[slot]];
          int have = slot < PRODUCT_SLOTS ? present[I * PRODUCT_SLOTS + slot] : 0;
          if (!(have & 7) || !(have >> 4)) continue;
          size_t at = size_t(I) * forms[A].width + forms[A].index[slot];
          for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
              if (have >> a & have >> (4 + b) & 1) s[a + b] += clmul(forms[A].coordinate[a][at], forms[B].coordinate[b][at]);
        }
        u64 rest[3] = {k_reduce(s[0] + s[3]), k_reduce(s[1] + s[3] + s[4]), k_reduce(s[2] + s[4])};  // modulo Y^3 + Y + 1
        for (int k = 0; k < 3; k++) bad |= remainder[size_t(3 * j + k) * instances + I] = rest[k];
        if (j < 8) quotient[size_t(2 * j) * instances + I] = k_reduce(s[3]), quotient[size_t(2 * j + 1) * instances + I] = k_reduce(s[4]);
      }
    for (int b = 0; b < circuit.format.hash_blocks(); b++)
      for (int w = 0; w < circuit.format.words; w++) padded[size_t(b) * words.width + w] = block[(WIRES + w) * stride + b];
    valid = !bad;
    MARK_PUBLIC(&valid, 1);
    return valid;
  }
  // The quotient Q_0 + Q_1 Y of the weighted sum of the constraints; weight[j] is that of constraint j.
  void quotients(F* out, const F* eq, const F* weight) {
    static const ByteMap embed(constants().theta.data(), 8);
    embed.apply_words(embedded, quotient, size_t(16) * instances);
    out[0] = out[1] = F();
    for (int i = 0; i < 16; i++) out[i % 2] += weight[i / 2] * dot(eq, embedded + size_t(i) * instances, instances);
  }
  // Puts eta for Y and sets up the table of products.
  void evaluate(const F& eta, const F* weight) {
    power[0] = F(1), power[1] = eta, power[2] = square(eta);
    ByteMap map[3];
    for (int k = 0; k < 3; k++) {
      F image[64];
      for (int i = 0; i < 64; i++) image[i] = power[k] * constants().theta[i];
      map[k] = ByteMap(image, 8);
    }
    auto embed = [&](F* out, const u64* x, const u64* y, const u64* z, size_t n) {
      for (size_t i = 0; i < n; i += 8) {
        Split s{zero(), zero()};
        map[0].add(s, wallet::load(x + i), 0), map[1].add(s, wallet::load(y + i), 0), map[2].add(s, wallet::load(z + i), 0);
        store_split(out + i, ByteMap::finish(s));
      }
    };
    for (int k = 0; k < (valid ? LINEAR : 4); k++) embed(k == B ? products.q : forms[k].value, forms[k].coordinate[0], forms[k].coordinate[1], forms[k].coordinate[2], forms[k].value.n);
    alignas(64) F by_slot[GLUE_SLOTS];
    for (size_t i = 0; i < forms[A].slots.size(); i++) by_slot[i] = weight[glue_constraint(forms[A].slots[i])];
    int w = products.width;
    products.rows = instances;
    for (int I = 0; I < instances; I++) multiply(products.p + size_t(I) * w, forms[A].value + size_t(I) * w, by_slot, w);
    std::fill(products.total.p, products.total + instances, F());
    F modulus = power[2] * eta + eta + F(1);
    for (int i = 0; i < 16; i++) add_scaled(products.total, weight[i / 2] * modulus * power[i % 2], embedded + size_t(i) * instances, instances);
    for (int j = 0; j < 16 && !valid; j++) {
      const u64* r = remainder + size_t(3 * j) * instances;
      embed(embedded, r, r + instances, r + 2 * instances, instances);
      add_scaled(products.total, weight[j], embedded, instances);
    }
  }
  // After the eq rounds of layer 3: the forms folded by eq, at the glue's positions.
  void finish(F* a, F* b, F* c, const F* eq) const {
    alignas(64) F t[GLUE_SLOTS];
    for (int k = 0; k < (valid ? LINEAR : 4); k++) {
      if (k == B) memcpy(t, products.q, sizeof(F) * products.width);
      else combine_rows(t, forms[k].value, forms[k].width, instances, eq);
      for (size_t i = 0; i < forms[k].slots.size(); i++) (k == A ? a : k == B ? b : c)[forms[k].slots[i]] = t[i];
    }
  }
  // The weights on words that the glue and the statement leave: on_form[44 kind + slot], and on_public[i] for word MESSAGE + i of block 0.
  void pull_back(const F* on_form, const F* on_public, int publics, const F* eq, const F* eq_inverse) {
    static const ByteMap embed(constants().theta.data(), 8);
    F scaled[3 * GLUE_SLOTS][3];
    for (int i = 0; i < 3 * GLUE_SLOTS; i++)
      for (int k = 0; k < 3; k++) scaled[i][k] = on_form[i] * power[k];
    words.p.clear();
    for (size_t i = 0; i < circuit.rows.size(); i++) {
      const GlueRow& r = circuit.rows[i];
      for (int y = 0; y < circuit.copies(r); y++) {
        F a[3];
        int have = 0;
        for (u32 j = first_term[i]; j < first_term[i + 1]; j++) {
          const Term& e = terms[j];
          if (!(have >> e.power & 1)) have |= 1 << e.power, a[e.power] = scaled[GLUE_SLOTS * r.kind + r.slot][e.power] * eq[r.instance + y];
          words.p[e.target + e.moved * y * words.width] += e.coefficient ? a[e.power] * embedded_coefficient[e.coefficient] : a[e.power];
        }
      }
    }
    for (int i = 0; i < publics; i++) words.p[MESSAGE - WIRES + i] += on_public[i];
    words.rows = circuit.format.hash_blocks();
    for (int b = 0; b < words.rows; b++) fold_digit(words.p + size_t(b) * words.width, words.p + size_t(b) * words.width, eq_inverse + b, 1, words.width);
    embed.apply_words(words.q, padded, (words.rows + 7) / 8 * 8 * words.width);
    words.inner_totals();
  }

 private:
  struct Term {
    u32 source, target, coefficient;  // coefficient number 0 is 1
    u8 power;
    bool moved;
  };
  std::vector<Term> terms;
  std::vector<u64> coefficient{1};
  std::vector<F> embedded_coefficient{F(1)};
  std::vector<u32> first_term;
  std::vector<u8> present;  // which coordinates of A (bits 0-2) and of B (bits 4-6) have terms
  Buffer<u64> quotient, remainder, padded;
  Buffer<F> embedded;
  F power[3];
  static int family(const GlueRow& r) { return r.slot >= PRODUCT_SLOTS ? LINEAR : r.kind; }
};
}  // namespace wallet
