// The merge of Section C: decider, verifier and prover, with turning (Section E), late openings
// and the tensor test (Corollary 15).
//
// Both parties handle an input as the whole and its digits j >= 1. The fold puts c_i0 on the
// whole and c_ij - theta^j c_i0 on digit j, which is the same sum.
#pragma once
#include <functional>

#include "table.h"

static Hat contract(Side side, const Hat& m, const Hat& psi) {
  return side == COLUMN ? times_column(m, psi) : row_times(psi, m);
}

// psi of an instance or of a merge with first digest d1. A tensor merge also has layer 1.
static Vec first_entry(const Table& table, const Identifier& id, const Digest& d1, int layer = 0) {
  return test_challenge(Entry(id.digest, 1, d1), table.psi_length(layer ? COLUMN : id.side), layer);
}

static LateOpening open_late(const Table& table, Side parent, const Hat& m, const Fp& point) {
  LateOpening opening{point, {}};
  Hat e = reduced_ntt(opening.lifted_weights(table.psi_length(opposite(parent))));
  opening.values = PALLAS.reduce(inverse_ntt<i64>(contract(opposite(parent), m, e)));
  return opening;
}

// The claim and the late openings, for a witness within its cap
static bool claims_hold(const Table& table, Side parent, const Input& input, const Hat& m) {
  const Instance& x = input.instance;
  const Identifier& id = table.ids[x.id];
  for (const LateOpening& opening : input.late)
    if (open_late(table, parent, m, opening.point).values != opening.values) return false;
  if (!id.level) return true;
  Vec u = inverse_ntt<i64>(contract(id.side, m, reduced_ntt(first_entry(table, id, x.d1))));
  if (id.tensor) u = exact_inner(reduced_ntt(first_entry(table, id, x.d1, 1)), u);
  return u == x.claim;
}

// The decider. The parent's side matters only for late openings.
static bool decide(const Table& table, const Input& input, const Matrix& m, Side parent = COLUMN) {
  if (m.n != table.rows * table.columns) return false;
  u128 squared_norm = norm2(m);
  if (squared_norm > table.ids[input.instance.id].cap2) return false;
  Hat h = ntt(m);
  Vec u = table.key.fits(squared_norm) ? std::move(table.key.commit({&h})[0]) : table.key.commit(m);
  return u == input.instance.commitment && claims_hold(table, parent, input, h);
}

// The fold challenge, rewritten for wholes and digits
static Hat fold_weights(const Identifier& id, int inputs, const Digest& d1, const Digest& d2) {
  Vec c = fold_challenge(Entry(id.digest, 2, d1, &d2), inputs * id.digits);
  for (int i = 0; i < inputs; i++)
    for (i64 j = 1, power = id.base; j < id.digits; j++, power *= id.base)
      for (int k = 0; k < D; k++) c.at(i * id.digits + j, k) -= power * c.at(i * id.digits, k);
  return reduced_ntt(c);
}

template <class T>
std::vector<const T*> pointers(const std::vector<T>& list) {
  std::vector<const T*> out;
  for (const T& x : list) out.push_back(&x);
  return out;
}

// The commitments in two halves of 20 bits, transformed. The table keeps their folds exact.
struct Halves {
  std::vector<Hat> both;  // the low halves of the rows, then the high halves
  void push(const Vec& u) {
    Vec split(2 * u.n);
    const V lanes = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);
    V first = _mm512_mask_add_epi64(lanes, 0xff << u.n, lanes, splat(8 - u.n)),
      second = add(lanes, splat(8 - u.n));
    for (int k = 0; k < D; k++) {
      V x = load8(&u.at(0, k)), low = _mm512_and_si512(x, splat((1 << 20) - 1)),
        high = _mm512_srli_epi64(x, 20);
      store8(&split.at(0, k), _mm512_permutex2var_epi64(low, first, high));
      if (u.n > 4)
        store8(&split.at(8, k), _mm512_maskz_permutexvar_epi64((1 << (2 * u.n - 8)) - 1, second, high));
    }
    both.push_back(ntt(split));
  }
  Vec fold(const Hat& c) const {
    Vec sum = inverse_ntt<i64>(combine(c, pointers(both))), low(sum.n / 2), high(sum.n / 2);
    V from = add(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), splat(low.n));
    __mmask8 rows = (1 << low.n) - 1;
    for (int k = 0; k < D; k++) {
      V x = load8(&sum.at(0, k)), y = load8(&sum.at(sum.n > 8 ? 8 : 0, k));
      store8(&low.at(0, k), _mm512_maskz_mov_epi64(rows, x));
      store8(&high.at(0, k), _mm512_maskz_permutex2var_epi64(rows, x, from, y));
    }
    return join_mod_q(low, high, 20);
  }
};

// Step 3. At most 1,024 pieces of 32 bits give a claim below 27 2^41 < PRIME / 2.
static Instance output(const Table& table, int id, const Digest& d1, const Digest& d2, const Hat& c,
                       const Halves& commitments, const std::vector<Hat>& v) {
  Instance out;
  out.id = id, out.d1 = d1, out.d2 = d2;
  out.commitment = commitments.fold(c);
  out.claim = inverse_ntt<i64>(combine(c, pointers(v)));
#ifdef FLOAT_BOUND
  out.bound = std::sqrt((double)table.ids[id].cap2);
#endif
  return out;
}

// The height test, for each input with the bound from the table
static bool heights_pass(const Table& table, const Identifier& id, const std::vector<Input>& inputs,
                         const std::vector<Vec>& v) {
#ifdef FLOAT_BOUND
  double total = 0, allowed = 0;  // one test for all inputs, with the bounds that they name
  for (size_t i = 0; i < inputs.size(); i++) {
    const Instance& x = inputs[i].instance;
    double cap2 = table.ids[x.id].cap2;
    if (x.bound > std::sqrt(cap2)) return false;
    total += norm2(v[i]);
    allowed += id.eta2.at(x.id) / cap2 * x.bound * x.bound;
  }
  return !(total > allowed);
#else
  for (size_t i = 0; i < inputs.size(); i++)
    if (norm2(v[i]) > id.eta2.at(inputs[i].instance.id)) return false;
  return true;
#endif
}

static bool turned(const Identifier& parent, const Identifier& child) {
  return child.level && child.side == parent.side;
}

// The start of m_1 (of m_0 in a turning merge): the identifier and all inputs in full
static Bytes first_message(const Identifier& id, const std::vector<Bytes>& inputs) {
  Bytes m;
  m.reserve(1 << 18);
  put(m, id.digest), put(m, (uint16_t)inputs.size());
  for (const Bytes& input : inputs) put(m, (u32)input.size()), put(m, input.data(), input.size());
  return m;
}

// Checks one merge. Returns null and the output instance, or the reason for refusal.
// A record holds the identifier, the U_ij, the rows for tensor children, the rows for turned
// children, a nonce, the v_ij and a second nonce.
static const char* verify(const Table& table, const std::vector<Bytes>& encoded, const Bytes& record,
                          Instance& out) {
  Reader in(record);
  int index = in.get<uint16_t>(), count = encoded.size();
  if (!in.ok || index >= (int)table.ids.size() || !table.ids[index].level) return "identifier";
  const Identifier& id = table.ids[index];
  if (count < 1 || count > id.arity) return "arity";
  std::vector<Input> inputs(count);
  for (int i = 0; i < count; i++) {
    if (!decode(table, id.side, encoded[i], inputs[i])) return "encoding";
    if (!id.eta2.count(inputs[i].instance.id)) return "child not admitted";
    if (!id.late && !inputs[i].late.empty()) return "ideal not admitted";
  }
  auto child = [&](int i) -> const Identifier& { return table.ids[inputs[i].instance.id]; };

  // first message
  const u8* start = in.p;
  Halves commitments;
  for (int i = 0; i < count; i++) {
    commitments.push(inputs[i].instance.commitment);
    for (int j = 1; j < id.digits; j++) commitments.push(get_commitment(in, table.rank));
  }
  std::vector<Vec> row(count);  // the claim to settle, where it is not the child's own
  int width = table.psi_length(id.side), height = table.psi_length(opposite(id.side));
  for (int i = 0; i < count; i++)
    if (child(i).tensor) row[i] = get_small<i64>(in, width, EXTRA_BITS);
  if (!in.ok) return "encoding";
  Bytes message = first_message(id, encoded);
  Hat psi_turn;
  if (id.turning) {
    put(message, start, in.p - start);
    Digest d0 = hash(message);
    psi_turn = reduced_ntt(test_challenge(Entry(id.digest, 0, d0), height));
    message.assign(d0.begin(), d0.end());
    start = in.p;
    for (int i = 0; i < count; i++)
      if (turned(id, child(i))) row[i] = get_small<i64>(in, width, EXTRA_BITS);
  }
  in.take(4);
  if (!in.ok) return "encoding";
  put(message, start, in.p - start);
  Digest d1 = hash(message);

  // second message
  start = in.p;
  std::vector<Vec> pieces, whole;
  for (int i = 0; i < count * id.digits; i++)
    pieces.push_back(get_small<i64>(in, id.tensor ? 1 : height, PIECE_BITS));
  in.take(4);
  if (!in.done()) return "encoding";
  Digest d2 = hash(Bytes(start, in.p));
  for (int i = 0; i < count; i++) {
    whole.push_back(pieces[i * id.digits]);
    for (i64 j = 1, power = id.base; j < id.digits; j++, power *= id.base)
      add_scaled(whole[i], pieces[i * id.digits + j], power);
  }
  if (!heights_pass(table, id, inputs, whole)) return "height test";
  std::vector<Hat> v;
  for (int i = 0; i < count * id.digits; i++)
    v.push_back(ntt(i % id.digits ? pieces[i] : whole[i / id.digits]));

  // switch checks and late openings; a tensor merge has neither
  Vec psi_star = id.tensor ? Vec() : first_entry(table, id, d1);
  Hat star = reduced_ntt(psi_star);
  std::vector<Fp> star_reduced;
  for (int i = 0; i < count; i++) {
    const Instance& x = inputs[i].instance;
    if (!inputs[i].late.empty() && star_reduced.empty()) star_reduced = PALLAS.reduce(psi_star);
    for (const LateOpening& opening : inputs[i].late)
      if (!opening.check(whole[i], star_reduced)) return "late opening";
    if (!child(i).level) continue;
    Hat psi = reduced_ntt(first_entry(table, child(i), x.d1));
    bool turn = turned(id, child(i));
    if (turn && !equal_inner(psi, row[i], psi_turn, x.claim)) return "turning check";
    if (child(i).tensor &&
        !(exact_inner(reduced_ntt(first_entry(table, child(i), x.d1, 1)), row[i]) == x.claim))
      return "tensor check";
    const Vec& u = row[i].n ? row[i] : x.claim;
    if (!equal_inner(turn ? psi_turn : psi, whole[i], star, u, &v[i * id.digits])) return "switch check";
  }
  out = output(table, index, d1, d2, fold_weights(id, count, d1, d2), commitments, v);
  return nullptr;
}

// ---- The prover.

struct Pieces {  // per input: the whole, then digits 1 to k - 1
  std::vector<Hat> matrix;
  std::vector<Vec> commitment;
};

struct Merged {
  Bytes record;
  Instance instance;
  Matrix witness;
  int tries[2] = {0, 0};
};

// Splits the witnesses and commits to the digits. With 'check', it runs the decider on the
// inputs in the same pass over the key, and fails if one is refused.
static bool split(const Table& table, const Identifier& id, const std::vector<Input>& inputs,
                  const std::vector<const Matrix*>& witnesses, bool check, Pieces& pieces) {
  std::vector<int> wanted;
  for (size_t i = 0; i < inputs.size(); i++) {
    const Instance& x = inputs[i].instance;
    u128 squared_norm = check ? norm2(*witnesses[i]) : 0;
    if (squared_norm > table.ids[x.id].cap2 || (check && !id.eta2.count(x.id))) return false;
    if (check && table.key.fits(squared_norm)) wanted.push_back(pieces.matrix.size());
    else if (check && !(table.key.commit(*witnesses[i]) == x.commitment)) return false;
    pieces.matrix.push_back(ntt(*witnesses[i]));
    pieces.commitment.push_back(x.commitment);
    if (check && !claims_hold(table, id.side, inputs[i], pieces.matrix.back())) return false;
    Matrix rest;
    for (int j = 1; j < id.digits; j++) {
      Matrix digit = j == 1 ? high_part(*witnesses[i], id.base) : std::move(rest);
      if (j + 1 < id.digits) {
        rest = high_part(digit, id.base);
        for (size_t t = 0; t < digit.size(); t++) digit.c.p[t] -= id.base * rest.c.p[t];
      }
      wanted.push_back(pieces.matrix.size());
      pieces.matrix.push_back(ntt(digit));
      pieces.commitment.emplace_back();
    }
  }
  std::vector<const Hat*> batch;
  for (int t : wanted) batch.push_back(&pieces.matrix[t]);
  std::vector<Vec> found = table.key.commit(batch);
  for (size_t t = 0; t < wanted.size(); t++) {
    Vec& place = pieces.commitment[wanted[t]];
    if (place.n && !(place == found[t])) return false;
    place = std::move(found[t]);
  }
  return true;
}

static bool within(const Vec& x, int bits) { return max_abs(x) < 1ULL << (bits - 1); }

// What a cheating prover may do, for the tests
struct Cheat {
  bool reckless = false;                 // retry only for the length caps
  std::function<void(Vec&)> row;         // change an extra row of the first message
  std::function<void(int, Vec&)> piece;  // change v_i (the whole) or v_ij for j >= 1
};

// The two rounds. Each is retried with the next nonce until it passes.
static Merged fold(const Table& table, int index, const std::vector<Input>& inputs,
                   const std::vector<Bytes>& encoded, const Pieces& pieces, const Cheat& cheat = {}) {
  const Identifier& id = table.ids[index];
  int count = inputs.size(), k = id.digits;
  auto child = [&](int i) -> const Identifier& { return table.ids[inputs[i].instance.id]; };
  Merged out;
  Bytes& record = out.record;
  record.reserve(1 << 18);
  put(record, (uint16_t)index);
  auto put_row = [&](const Hat& product) {
    Vec row = inverse_ntt<i64>(product);
    if (cheat.row) cheat.row(row);
    put_small(record, row);
  };
  Halves commitments;
  for (int t = 0; t < count * k; t++) {
    commitments.push(pieces.commitment[t]);
    if (t % k) put_commitment(record, pieces.commitment[t]);
  }
  for (int i = 0; i < count; i++)
    if (child(i).tensor) {
      Hat psi = reduced_ntt(first_entry(table, child(i), inputs[i].instance.d1));
      put_row(row_times(psi, pieces.matrix[i * k]));
    }
  Bytes message = first_message(id, encoded);
  put(message, record.data() + 2, record.size() - 2);
  if (id.turning) {
    Digest d0 = hash(message);
    Hat psi = reduced_ntt(test_challenge(Entry(id.digest, 0, d0), table.psi_length(opposite(id.side))));
    size_t start = record.size();
    for (int i = 0; i < count; i++)
      if (turned(id, child(i))) put_row(contract(opposite(id.side), pieces.matrix[i * k], psi));
    message.assign(d0.begin(), d0.end());
    put(message, record.data() + start, record.size() - start);
  }

  Digest d1, d2;
  std::vector<Hat> v;
  Bytes second;
  for (u32 nonce = 0;; nonce++) {
    put(message, nonce);
    d1 = hash(message);
    message.resize(message.size() - 4);
    out.tries[0]++;
    Hat star = reduced_ntt(first_entry(table, id, d1)), layer;
    if (id.tensor) layer = reduced_ntt(first_entry(table, id, d1, 1));
    std::vector<Vec> plain, whole;
    v.clear();
    for (int t = 0; t < count * k; t++) {
      v.push_back(contract(id.side, pieces.matrix[t], star));
      if (id.tensor) v[t] = inner(layer, v[t]);
      plain.push_back(inverse_ntt<i64>(v[t]));
      if (cheat.piece) cheat.piece(t, plain[t]), v[t] = ntt(plain[t]);
    }
    bool pass = true;
    for (int i = 0; i < count; i++) {
      whole.push_back(plain[i * k]);
      for (i64 j = 1, power = id.base; j < k; j++, power *= id.base)
        add_scaled(plain[i * k], plain[i * k + j], -power);
    }
    for (const Vec& piece : plain) pass &= within(piece, PIECE_BITS);
    if (!pass || (!cheat.reckless && !heights_pass(table, id, inputs, whole))) continue;
    put(record, nonce);
    second.reserve(1 << 17);
    for (const Vec& piece : plain) put_small(second, piece);
    break;
  }
  for (u32 nonce = 0;; nonce++) {
    put(second, nonce);
    d2 = hash(second);
    out.tries[1]++;
    Hat c = fold_weights(id, count, d1, d2);
    out.witness = inverse_ntt<i32>(combine(c, pointers(pieces.matrix)));
    if (cheat.reckless || norm2(out.witness) <= id.cap2) {
      out.instance = output(table, index, d1, d2, c, commitments, v);
      if (within(out.instance.claim, id.claim_bits)) break;
    }
    second.resize(second.size() - 4);
  }
  put(record, second.data(), second.size());
  return out;
}

// ---- Checking many fresh instances at once: one commitment to a random combination.
// The makers of the instances must not be able to predict the randomness.

static bool decide_batch(const Table& table, const std::vector<Input>& inputs,
                         const std::vector<const Matrix*>& witnesses, const Digest& randomness) {
  if (inputs.size() > 64) abort();  // keeps the sum below 64 27 2^17 < 2^31
  Vec c = fold_challenge(Entry(randomness, 3, randomness), inputs.size());
  Matrix sum(witnesses[0]->n);
  sum.zero();
  Halves commitments;
  for (size_t i = 0; i < inputs.size(); i++) {
    const Instance& x = inputs[i].instance;
    if (table.ids[x.id].level || table.ids[x.id].cap2 >> 34 || !inputs[i].late.empty()) abort();
    if (add_ternary_multiple(sum, c, i, *witnesses[i]) > table.ids[x.id].cap2) return false;
    commitments.push(x.commitment);
  }
  return table.key.commit(sum) == commitments.fold(reduced_ntt(c));
}
