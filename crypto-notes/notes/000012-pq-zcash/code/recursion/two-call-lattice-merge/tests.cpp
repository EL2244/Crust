// Honest merges are accepted, and planted faults and forgeries are refused. Also writes a tree of
// merges to bin/tree.bin, for reference.py.
#include "sample.h"

static int failures = 0;
static void expect(bool good, const char* what, const char* detail = nullptr) {
  printf("%s %s%s%s\n", good ? "ok  " : "FAIL", what, detail ? ": " : "", detail ? detail : "");
  failures += !good;
}
static bool accepted(const Table& table, const Step& s) {
  return !s.refusal && decide(table, s.out.input, s.out.witness);
}
static void expect_accepted(const Table& table, const Step& s, const char* what) {
  expect(accepted(table, s), what, s.refusal);
}
static void expect_refused(const Table& table, const Step& s, const char* what, const char* reason) {
  const char* got = s.refusal ? s.refusal : accepted(table, s) ? "accepted" : "decider";
  expect(!strcmp(got, reason), what, got);
}

static void schoolbook(const i64* a, const i64* b, __int128* sum) {
  for (int i = 0; i < D; i++)
    for (int j = 0; j < D; j++) sum[(i + j) % D] += (__int128)a[i] * b[j] * (i + j < D ? 1 : -1);
}

static void arithmetic(const Table& table, Random& random) {
  puts("Arithmetic and encodings");
  Digest h = hash(Bytes(5000, 7));

  // the commitment of a witness with one long element, against schoolbook products
  Matrix m = matrix(table, [&] { return (i32)(random.next() % 41) - 20; });
  for (int k = 0; k < D; k++) m.at(5, k) = random.next();
  Vec u = table.key.commit(m);
  bool same = true;
  for (int r = 0; r < table.rank; r++) {
    Vec row = key_row(table.seed, r, m.n);
    __int128 sum[D] = {0};
    for (int e = 0; e < m.n; e++) {
      i64 a[D], b[D];
      for (int k = 0; k < D; k++) a[k] = row.at(e, k), b[k] = m.at(e, k);
      schoolbook(a, b, sum);
    }
    for (int k = 0; k < D; k++) same &= (sum[k] % Q + Q) % Q == u.at(r, k);
  }
  expect(same, "commitment equals schoolbook products modulo q");

  Vec psi = test_challenge(Entry(h, 1, h), 64), x(64);
  for (size_t i = 0; i < x.size(); i++) x.c.p[i] = (i64)random.next() >> 24;
  Vec product = exact_inner(reduced_ntt(psi), x);
  __int128 sum[D] = {0};
  for (int e = 0; e < 64; e++) {
    i64 a[D], b[D];
    for (int k = 0; k < D; k++) a[k] = psi.at(e, k), b[k] = x.at(e, k);
    schoolbook(a, b, sum);
  }
  same = true;
  for (int k = 0; k < D; k++) same &= sum[k] == product.at(0, k);
  expect(same, "inner product with 40-bit coefficients is exact");
  Vec phi = test_challenge(Entry(h, 0, h), 64), long_psi = psi, long_phi = phi;
  add_scaled(long_psi, psi, 1 << 30), add_scaled(long_phi, phi, 1 << 30);
  same = equal_inner(reduced_ntt(psi), long_phi, reduced_ntt(phi), long_psi);
  long_psi.at(9, 9)++;
  expect(same && !equal_inner(reduced_ntt(psi), long_phi, reduced_ntt(phi), long_psi),
         "comparison of inner products with long vectors");
  // 2^13 times 2^34 and 1 times GAP differ by PRIME
  Vec a(8), b(8), y(8), z(8);
  a.zero().at(0, 0) = 1 << 13, y.zero().at(0, 0) = 1LL << 34, b.zero().at(0, 0) = 1, z.zero().at(0, 0) = GAP;
  expect(!equal_inner(reduced_ntt(a), y, reduced_ntt(b), z), "products that differ by the prime are told apart");
  double deviation = std::sqrt((double)norm2(psi) / psi.size());
  expect(std::abs(deviation / (16.2 / std::sqrt(2 * M_PI)) - 1) < 0.02, "test challenge has the right width");
  Vec c = fold_challenge(Entry(h, 2, h, &h), 1024);
  expect(norm2(c) == 27 * 1024 && max_abs(c) == 1, "fold challenges have weight 27");

  same = true;
  for (int bits = 1; bits <= 48; bits++)
    for (int shape = 0; shape < 3; shape++) {  // full range, one outlier, extreme values
      Vec a(8), b;
      for (size_t i = 0; i < a.size(); i++) {
        i64 full = (i64)random.next() >> (64 - bits), least = -(1LL << (bits - 1));
        a.c.p[i] = shape == 0 ? full : shape == 2 ? least : i == 77 ? least : full >> (bits * 2 / 3);
      }
      Bytes code;
      put_small(code, a);
      Reader in(code), tight(code);
      b = get_small<i64>(in, 8, bits);
      same &= in.done() && a == b && code.size() <= rice_cap(a.size(), bits);
      if (shape && bits > 1) get_small<i64>(tight, 8, bits - 1), same &= !tight.ok;
    }
  expect(same, "Rice code round trips within its length cap, and refuses values over the cap");

  Vec top(table.rank);
  top.zero().at(1, 1) = Q;
  Bytes bytes;
  put_commitment(bytes, top), put(bytes, PASTA);
  Reader first(bytes), second(bytes);
  get_commitment(first, table.rank), second.take(5 * D * table.rank), get_field(second);
  expect(!first.ok && !second.ok, "the values q and p are refused as residues");

  Vec one(8);
  one.zero().at(0, 0) = -1;  // its code ends one bit into a byte
  bytes.clear(), put_small(bytes, one), bytes.back() |= 128;
  Reader padded(bytes);
  get_small<i64>(padded, 8, 32);
  Input input = gaussian_leaf(table, random, 1).input;
  bytes = encode(table, input), bytes.push_back(0);
  expect(!padded.ok && !decode(table, COLUMN, bytes, input), "stray bits and bytes are refused");

  std::vector<Fp> values;
  Matrix fields = field_matrix(table, random, values);
  Vec wide(fields.n);
  for (size_t i = 0; i < wide.size(); i++) wide.c.p[i] = fields.c.p[i];
  expect(PALLAS.reduce(wide) == values, "short representatives reduce to their field elements");
}

static void narrow(const NarrowTable& table, Random& random) {
  printf("Narrow merges, %d x %d\n", table.rows, table.columns);
  std::vector<Held> layer;
  for (int i = 0; i < 8; i++) layer.push_back(gaussian_leaf(table, random, 33.5));
  bool good = true;
  for (int level = 1; level <= 3; level++) {
    std::vector<Held> next;
    for (size_t i = 0; i < layer.size(); i += 2) {
      Step s = merge(table, table.merge(level, Side(level % 2)), {&layer[i], &layer[i + 1]});
      good &= accepted(table, s) && encode(table, s.out.input) == encode(table, {s.merged.instance, {}});
      next.push_back(s.out);
    }
    layer = next;
  }
  expect(good, "tree of depth 3");

  Held a = gaussian_leaf(table, random, 33.5), b = gaussian_leaf(table, random, 33.5);
  Held row = merge(table, table.merge(1, ROW), {&a, &b}).out,
       column = merge(table, table.merge(1, COLUMN), {&a, &b}).out;
  int parent = table.merge(2, COLUMN), turning = table.merge(2, COLUMN, true);
  expect_accepted(table, merge(table, parent, {&row, &row}), "the same input twice");
  expect_accepted(table, merge(table, parent, {&row, &a}), "a merged and a fresh input");
  expect_accepted(table, merge(table, parent, {&row}), "one input");
  expect_accepted(table, merge(table, turning, {&row, &column}), "turning merge, one child turned");
  expect_accepted(table, merge(table, turning, {&column, &column}), "turning merge, both turned");

  // valid inputs at the cap: every coefficient 68 or -68, then all the norm in one coefficient
  Held flat = leaf(table, 0, matrix(table, [&] { return random.next() & 1 ? 68 : -68; }));
  Held spike = leaf(table, 0, matrix(table, [] { return 0; }));
  spike.witness.at(3, 9) = std::sqrt(table.ids[0].cap2);
  spike = leaf(table, 0, spike.witness);
  expect_accepted(table, merge(table, parent, {&flat, &flat}), "inputs at the cap, spread out");
  expect_accepted(table, merge(table, parent, {&spike, &spike}), "inputs at the cap, in one coefficient");
  Held worst = leaf(table, 0, matrix(table, [&] { return random.next() & 1 ? 71 : -59; }));  // low digits 6
  int tries[2] = {0, 0};
  for (int i = 0; i < 40; i++) {
    worst.witness.c.p[i] = 6;
    worst = leaf(table, 0, worst.witness);
    Step s = merge(table, parent, {&worst, &worst});
    good &= accepted(table, s), tries[0] += s.merged.tries[0], tries[1] += s.merged.tries[1];
  }
  printf("     40 merges with equal low digits took %d and %d tries\n", tries[0], tries[1]);
  expect(good, "inputs with equal low digits");

  Held bad = row;
  bad.input.instance.claim.at(2, 7)++;
  expect_refused(table, merge(table, parent, {&a, &bad}), "false claim, honest prover",
                 "inputs refused by the prover");
  expect_refused(table, merge(table, parent, {&a, &bad}, UNCHECKED), "false claim", "switch check");
  bad = row;
  bad.input.instance.claim.at(0, 0) += PRIME >> 16;
  bad.input.instance.claim.at(0, 0) = (i32)bad.input.instance.claim.at(0, 0);
  expect_refused(table, merge(table, parent, {&a, &bad}, UNCHECKED), "false claim near the 32-bit cap",
                 "switch check");
  bad = column;
  bad.input.instance.claim.at(2, 7)--;
  expect_refused(table, merge(table, turning, {&a, &bad}, UNCHECKED), "false claim, turned", "turning check");
  bad = row;
  bad.input.instance.d1[0] ^= 1;
  expect_refused(table, merge(table, parent, {&a, &bad}, UNCHECKED), "changed first digest", "switch check");
  bad = a;
  bad.input.instance.commitment.at(1, 1) ^= 1;
  expect_refused(table, merge(table, parent, {&bad, &b}), "false commitment, honest prover",
                 "inputs refused by the prover");
  expect_refused(table, merge(table, parent, {&bad, &b}, UNCHECKED), "false commitment", "decider");
  bad = gaussian_leaf(table, random, 2 * 68);
  expect_refused(table, merge(table, parent, {&bad, &b}), "norm 2 beta, honest prover",
                 "inputs refused by the prover");
  expect_refused(table, merge(table, parent, {&bad, &b}, RECKLESS), "norm 2 beta", "height test");
  expect_refused(table, merge(table, parent, {&column, &a}, RECKLESS), "child on the parent's side",
                 "child not admitted");
  expect_refused(table, merge(table, table.merge(1, COLUMN), {&row, &a}, RECKLESS),
                 "child at the parent's level", "child not admitted");
  expect_refused(table, merge(table, parent, {&a, &b, &a}, UNCHECKED), "three inputs", "arity");

  // every change to the record or to an input is refused by the verifier or at the root
  Step honest_merges[2] = {merge(table, turning, {&row, &column}), merge(table, parent, {&a, &b})};
  std::map<std::string, int> reasons;
  for (int i = 0; i < 600; i++) {
    const Step& honest = honest_merges[i % 2];
    Step s;
    s.encoded = honest.encoded, s.out.witness = honest.out.witness;
    Bytes record = honest.merged.record, &target = i % 3 ? s.encoded[i % 3 - 1] : record;
    if (i < 540) target[random.next() % target.size()] ^= 1 << random.next() % 8;
    else if (i < 570) target.resize(random.next() % target.size());
    else target.push_back(0);
    s.refusal = verify(table, s.encoded, record, s.out.input.instance);
    reasons[s.refusal ? s.refusal : accepted(table, s) ? "accepted" : "decider"]++;
  }
  printf("    ");
  for (auto& [reason, count] : reasons) printf(" %s %d;", reason.c_str(), count);
  puts("");
  expect(!reasons.count("accepted"), "600 flipped bits, cuts and extra bytes");

  std::vector<Input> batch = {a.input, b.input, spike.input};
  expect(decide_batch(table, batch, {&a.witness, &b.witness, &spike.witness}, table.seed),
         "batch of valid leaves");
  expect(!decide_batch(table, batch, {&b.witness, &a.witness, &spike.witness}, table.seed),
         "batch with swapped witnesses");
  Held over = gaussian_leaf(table, random, 69);
  expect(!decide_batch(table, {a.input, over.input}, {&a.witness, &over.witness}, table.seed),
         "batch with a leaf over the cap");
}

// A nonzero delta with a^T delta = 0, and one with b^T delta = 0 as well
static Vec orthogonal(const Vec& a) {
  Vec delta(a.n);
  delta.zero();
  for (int k = 0; k < D; k++) delta.at(0, k) = a.at(1, k), delta.at(1, k) = -a.at(0, k);
  return delta;
}
static Vec orthogonal(const Vec& a, const Vec& b) {  // the cross product of the first three entries
  Vec delta(a.n);
  delta.zero();
  for (int e = 0; e < 3; e++) {
    Vec left(8), right(8);
    left.zero(), right.zero();
    for (int k = 0; k < D; k++) {
      left.at(0, k) = a.at((e + 1) % 3, k), right.at(0, k) = b.at((e + 2) % 3, k);
      left.at(1, k) = -a.at((e + 2) % 3, k), right.at(1, k) = b.at((e + 1) % 3, k);
    }
    Vec product = exact_inner(reduced_ntt(left), right);
    for (int k = 0; k < D; k++) delta.at(e, k) = product.at(0, k);
  }
  return delta;
}

// A vector of the given squared norm, as a sum of squares
static void set_norm2(Vec& v, u128 target) {
  v.zero();
  for (int k = 0; target; k++) {
    u64 x = std::sqrt((double)target);
    while ((u128)x * x > target) x--;
    v.at(0, k) = x, target -= (u128)x * x;
  }
}

// The same record with other inputs
static Step with_inputs(const Table& table, const Step& honest, const std::vector<Input>& inputs) {
  Step s;
  for (const Input& input : inputs) s.encoded.push_back(encode(table, input));
  s.out.witness = honest.out.witness;
  s.refusal = verify(table, s.encoded, honest.merged.record, s.out.input.instance);
  return s;
}

static void forgeries(const NarrowTable& table, Random& random) {
  printf("Forgeries, %d x %d\n", table.rows, table.columns);
  Held a = gaussian_leaf(table, random, 33.5), b = gaussian_leaf(table, random, 33.5);
  Held row = merge(table, table.merge(1, ROW), {&a, &b}).out,
       column = merge(table, table.merge(1, COLUMN), {&a, &b}).out;
  int first = table.merge(1, ROW), parent = table.merge(2, COLUMN), turning = table.merge(2, COLUMN, true);

  // an oversized leaf passes the height test with a false v, and leaves a false claim
  Held big = gaussian_leaf(table, random, 2 * 68);
  Cheat halve, edge, bend;
  halve.piece = [](int, Vec& v) {
    for (size_t i = 0; i < v.size(); i++) v.c.p[i] /= 2;
  };
  Step s = merge(table, first, {&big, &a}, UNCHECKED, halve);
  expect(norm2(s.out.witness) <= table.ids[first].cap2 &&
             table.key.commit(s.out.witness) == s.out.input.instance.commitment,
         "norm 2 beta with a halved v: the output witness is short and opens the commitment");
  expect_refused(table, s, "norm 2 beta with a halved v, at the root", "decider");
  expect_refused(table, merge(table, parent, {&a, &s.out}, UNCHECKED),
                 "norm 2 beta with a halved v, one level up", "switch check");
  expect_refused(table, merge(table, table.merge(2, ROW, true), {&a, &s.out}, UNCHECKED),
                 "norm 2 beta with a halved v, turned", "turning check");
  s = merge(table, first, {&big}, UNCHECKED, halve);
  s.out.input.instance.claim = inverse_ntt<i64>(row_times(
      reduced_ntt(first_entry(table, table.ids[first], s.out.input.instance.d1)), ntt(s.out.witness)));
  expect_accepted(table, s, "the same output with the true claim, which a tree must not allow");
  Step above = merge(table, parent, {&s.out});
  Bytes below = encode_node(table, s.merged.record, {big.input}, {nullptr}), witness;
  put_small(witness, above.out.witness);
  std::vector<Bytes> ends;
  const char* refusal =
      verify_tree(table, encode_node(table, above.merged.record, {s.out.input}, {&below}), witness, ends);
  expect(!above.refusal && refusal, "a tree whose input is not the output of its child", refusal);

  // the height test is exact, for each input
  u128 eta2 = table.ids[first].eta2.at(0);
  for (int input : {0, 1})
    for (int excess : {0, 1}) {
      edge.piece = [&](int t, Vec& v) { set_norm2(v, t == 2 * input ? eta2 + excess : 0); };
      s = merge(table, first, {&a, &b}, RECKLESS, edge);
      const char* what[2][2] = {{"v of input 0 of squared norm eta^2", "v of input 0 of squared norm eta^2 + 1"},
                                {"v of input 1 of squared norm eta^2", "v of input 1 of squared norm eta^2 + 1"}};
      expect_refused(table, s, what[input][excess], excess ? "height test" : "decider");
    }

  // a turned row that passes the first of its two checks
  Vec psi = first_entry(table, table.ids[column.input.instance.id], column.input.instance.d1);
  bend.row = [&](Vec& u) { add_scaled(u, orthogonal(psi), 1); };
  expect_refused(table, merge(table, turning, {&a, &column}, UNCHECKED, bend), "false turned row",
                 "switch check");

  // false values chosen after the challenge that tests them, which pass unless they are hashed
  s = merge(table, parent, {&a, &row});
  Input bad = row.input;
  add_scaled(bad.instance.claim, orthogonal(first_entry(table, table.ids[parent], s.merged.instance.d1)), 1);
  expect_refused(table, with_inputs(table, s, {a.input, bad}), "claim chosen after psi*", "switch check");

  Held opened = a;
  opened.input.late = {open_late(table, COLUMN, ntt(a.witness), random.field())};
  s = merge(table, parent, {&opened, &b});
  std::vector<Fp> delta = PALLAS.reduce(orthogonal(first_entry(table, table.ids[parent], s.merged.instance.d1)));
  bad = opened.input;
  for (size_t i = 0; i < delta.size(); i++) bad.late[0].values[i] = bad.late[0].values[i] + delta[i];
  expect_refused(table, with_inputs(table, s, {bad, b.input}), "late opening chosen after psi*", "late opening");

  s = merge(table, turning, {&a, &column});
  const Identifier& id = table.ids[turning];
  const Bytes& record = s.merged.record;
  size_t rows_start = 2 + 2 * 5 * D * table.rank;
  Bytes m0 = first_message(id, s.encoded);
  put(m0, &record[2], rows_start - 2);
  bad = column.input;
  add_scaled(bad.instance.claim, orthogonal(test_challenge(Entry(id.digest, 0, hash(m0)), table.rows)), 1);
  expect_refused(table, with_inputs(table, s, {a.input, bad}), "claim chosen after psi'", "turning check");

  Reader in(record);
  in.take(rows_start);
  Vec u = get_small<i64>(in, table.columns, EXTRA_BITS);
  add_scaled(u, orthogonal(psi, first_entry(table, id, s.merged.instance.d1)), 1);
  Bytes changed(record.data(), record.data() + rows_start);
  put_small(changed, u), put(changed, in.p, in.left());
  s.merged.record = changed;
  expect_refused(table, with_inputs(table, s, {a.input, column.input}), "turned row chosen after psi*",
                 "switch check");

  // a merge of fresh inputs has no linear check, so it shows which bytes reach which digest
  s = merge(table, first, {&a, &b});
  size_t second_start = rows_start + 4;
  bool hashed = true;
  for (int i = 0; i < 300; i++) {
    std::vector<Bytes> encoded = s.encoded;
    Bytes record = s.merged.record, &target = i % 3 ? encoded[i % 3 - 1] : record;
    size_t at = i == 0 ? second_start - 1 : i == 3 ? record.size() - 1 : random.next() % target.size();
    target[at] ^= 1;
    Instance out;
    if (verify(table, encoded, record, out)) continue;
    bool in_m2 = i % 3 == 0 && at >= second_start;
    hashed &= (out.d1 != s.merged.instance.d1) == !in_m2 && (out.d2 != s.merged.instance.d2) == in_m2;
  }
  expect(hashed, "each byte of m_1 changes d_1, and each byte of m_2 changes d_2");

  // v_0 = 0 with the digits -13 2^27 and 2^27, then twice these, which is over the 32-bit cap
  Cheat wide_piece;
  wide_piece.piece = [](int t, Vec& v) { v.zero().at(0, 0) = t == 1 ? 1 << 27 : 0; };
  s = merge(table, first, {&a, &b}, RECKLESS, wide_piece);
  expect_refused(table, s, "long digits that cancel, within the cap", "decider");
  Bytes too_long(s.merged.record.data(), s.merged.record.data() + second_start);
  for (int t = 0; t < 4; t++) {
    Vec v(table.columns);
    v.zero().at(0, 0) = t == 0 ? -(13LL << 28) : t == 1 ? 1 << 28 : 0;
    put_small(too_long, v);
  }
  put(too_long, (u32)0);
  s.merged.record = too_long;
  expect_refused(table, with_inputs(table, s, {a.input, b.input}), "long digits that cancel, over the cap",
                 "encoding");
  s = merge(table, first, {&a, &b});
  s.merged.record[0] = 0;
  expect_refused(table, with_inputs(table, s, {a.input, b.input}), "a record under the fresh identifier",
                 "identifier");
  expect_refused(table, with_inputs(table, merge(table, first, {&a}), {}), "no input", "arity");
}

// Three levels, with turning, late openings on both sides and a cut input
static void tree(const NarrowTable& table, Random& random) {
  puts("A tree, from bytes");
  Held a = gaussian_leaf(table, random, 33.5), b = gaussian_leaf(table, random, 60), opened = a;
  opened.input.late = {open_late(table, COLUMN, ntt(a.witness), random.field())};
  Step column = merge(table, table.merge(1, COLUMN), {&opened, &b}),
       row = merge(table, table.merge(1, ROW), {&b}),
       middle = merge(table, table.merge(2, COLUMN, true), {&row.out, &column.out});
  middle.out.input.late = {open_late(table, ROW, ntt(middle.out.witness), random.field())};
  Step root = merge(table, table.merge(3, ROW), {&column.out, &middle.out});
  Bytes left = encode_node(table, row.merged.record, {b.input}, {nullptr}),
        right = encode_node(table, column.merged.record, {opened.input, b.input}, {nullptr, nullptr});
  auto whole = [&](const Bytes* first, const Bytes* second) {
    Bytes node = encode_node(table, middle.merged.record, {row.out.input, column.out.input}, {first, second});
    return encode_node(table, root.merged.record, {column.out.input, middle.out.input}, {nullptr, &node});
  };
  Bytes honest = whole(&left, &right), witness, other;
  put_small(witness, root.out.witness), put_small(other, middle.out.witness);
  std::vector<Bytes> ends;
  expect(!verify_tree(table, honest, witness, ends) && ends.size() == 4, "four merges over four inputs");
  expect(!verify_tree(table, whole(&left, nullptr), witness, ends), "the same with a child cut off");
  const char* refusal = verify_tree(table, whole(&right, &left), witness, ends);
  expect(refusal, "children swapped", refusal);
  refusal = verify_tree(table, honest, other, ends);
  expect(refusal, "another witness", refusal);
  Bytes nested = encode_node(table, row.merged.record, {row.out.input}, {&left});
  refusal = verify_tree(table, nested, witness, ends);
  expect(refusal && !strcmp(refusal, "identifier"), "a node under one of its own level", refusal);
  int passed = 0;
  for (int i = 0; i < 300; i++) {
    Bytes changed[2] = {honest, witness}, &target = changed[i % 10 == 0];
    if (i < 260) target[random.next() % target.size()] ^= 1 << random.next() % 8;
    else if (i < 280) target.resize(random.next() % target.size());
    else target.push_back(0);
    passed += !verify_tree(table, changed[0], changed[1], ends);
  }
  expect(!passed, "300 flipped bits, cuts and extra bytes");

  Bytes file;
  put_string(file, honest), put_string(file, witness);
  FILE* out = fopen("bin/tree.bin", "wb");
  expect(out && fwrite(file.data(), 1, file.size(), out) == file.size() && !fclose(out), "bin/tree.bin written");
}

static void late_openings(const NarrowTable& table, int fresh, int first, Random& random) {
  puts("Late openings over the Pallas base field");
  std::vector<Fp> values;
  Held a = leaf(table, fresh, field_matrix(table, random, values)), b = a;
  Fp point = random.field();
  a.input.late = {open_late(table, COLUMN, ntt(a.witness), point)};
  std::vector<Fp> e = a.input.late[0].weights(table.rows), direct(8 * table.columns);
  for (int r = 0; r < table.rows; r++)
    for (size_t t = 0; t < direct.size(); t++) direct[t] = direct[t] + e[r] * values[r * direct.size() + t];
  expect(direct == a.input.late[0].values, "the opening is the combination of the field elements");
  Vec psi = test_challenge(Entry(table.seed, 1, table.seed), table.columns),
      v = inverse_ntt<i64>(times_column(ntt(a.witness), reduced_ntt(psi)));
  bool exact = a.input.late[0].check(v, PALLAS.reduce(psi));
  for (int j = 0; j < 8; j++) v.at(0, j)++, exact &= !a.input.late[0].check(v, PALLAS.reduce(psi)), v.at(0, j)--;
  expect(exact, "the check covers all eight coordinates");
  Step s = merge(table, first, {&a, &b});
  expect_accepted(table, s, "three digits in base 7");
  s.out.input.late = {open_late(table, ROW, ntt(s.out.witness), point),
                      open_late(table, ROW, ntt(s.out.witness), e[2])};
  expect_accepted(table, merge(table, table.merge(2, ROW), {&s.out}),
                  "two openings of a merged input, row side");
  expect_accepted(table, merge(table, table.merge(1, COLUMN), {&a, &b}), "two digits, typical representatives");
  Held worst = leaf(table, fresh, matrix(table, [&] { return random.next() & 1 ? 132 : -132; }));
  expect_accepted(table, merge(table, first, {&worst, &worst}), "three digits, worst size");
  expect_refused(table, merge(table, table.merge(1, COLUMN), {&worst, &worst}, RECKLESS),
                 "two digits, worst size", "decider");
  a.input.late[0].values[5] = a.input.late[0].values[5] + point;
  expect_refused(table, merge(table, first, {&a, &b}), "false opening, honest prover",
                 "inputs refused by the prover");
  expect_refused(table, merge(table, first, {&a, &b}, UNCHECKED), "false opening", "late opening");
}

static void wide(Random& random, int arity, int rank) {
  printf("Wide merges of %d inputs\n", arity);
  WideTable table(arity, rank);
  std::vector<Held> leaves;
  for (int i = 0; i < 8; i++) leaves.push_back(gaussian_leaf(table, random, i ? 33.5 : 67));
  std::vector<const Held*> all;
  for (int i = 0; i < arity; i++) all.push_back(&leaves[i % 8]);
  Held big = gaussian_leaf(table, random, 8 * 68), skew = big;
  for (int i = 0; i < 16; i++)
    for (int j = 0; j <= i; j++)
      for (int k = 0; k < D; k++) skew.witness.at(16 * i + j, k) = i == j ? 0 : -big.witness.at(16 * j + i, k);
  skew = leaf(table, table.fresh, skew.witness);
  for (int id : {table.wide, table.tensor}) {
    Step s = merge(table, id, all);
    expect_accepted(table, s, id == table.wide ? "height test" : "tensor test");
    expect_accepted(table, merge(table, table.after, {&s.out}), "five digits bring it under the cap");
    if (id == table.tensor) {  // a false row that agrees with the scalar claim
      Cheat bend;
      Vec delta = orthogonal(first_entry(table, table.ids[id], s.out.input.instance.d1, 1));
      bend.row = [&](Vec& u) { add_scaled(u, delta, 1); };
      expect_refused(table, merge(table, table.after, {&s.out}, UNCHECKED, bend), "false row", "switch check");
    }
    s.out.input.instance.claim.at(0, 3)++;
    expect_refused(table, s, "false claim at the root", "decider");
    expect_refused(table, merge(table, table.after, {&s.out}, UNCHECKED), "false claim",
                   id == table.wide ? "switch check" : "tensor check");
    std::vector<const Held*> spoiled = {all[0], &big};
    expect_refused(table, merge(table, id, spoiled, RECKLESS), "one input of norm 8 beta", "height test");
    expect_refused(table, merge(table, id, {&skew}, RECKLESS), "the same, antisymmetric", "height test");
    Held opened = leaves[1];
    opened.input.late = {open_late(table, ROW, ntt(opened.witness), random.field())};
    expect_refused(table, merge(table, id, {&opened}), "a late opening", "ideal not admitted");
  }
}

// Proposition 17: W = (1 + 13 X) e / (1 - X^2) passes with the pieces e / (1 - X^2) and X times it.
static void fraction(const NarrowTable& table, Random& random) {
  puts("A fraction passes the merge (Proposition 17)");
  Matrix twice = matrix(table, [] { return 0; }), twice_top = twice;  // 2 W and 2 W_1
  for (int k = 0; k < D; k += 2) twice.at(0, k) = 1, twice.at(0, k + 1) = 13, twice_top.at(0, k + 1) = 1;
  auto half_hat = [](const Matrix& m) {
    Hat h = ntt(m);
    for (int k = 0; k < D; k++)
      for (int g = 0; g < h.groups(); g++) h.row(k)[g] = mul_const(h.row(k)[g], Factor((PRIME + 1) / 2));
    return h;
  };
  auto half_commitment = [&](const Matrix& m) {
    Vec u = table.key.commit(m);
    for (size_t i = 0; i < u.size(); i++) u.c.p[i] = mul_mod(u.c.p[i], (Q + 1) / 2, Q);
    return u;
  };
  int id = table.merge(1, COLUMN), tries[2] = {0, 0}, runs = 200;
  bool good = true;
  Held sibling = gaussian_leaf(table, random, 16.9);
  for (int run = 0; run < runs; run++) {
    sibling.witness.c.p[run]++;
    sibling = leaf(table, 0, sibling.witness);
    Pieces pieces;
    split(table, table.ids[id], {sibling.input}, {&sibling.witness}, true, pieces);
    Input w = sibling.input;
    w.instance.commitment = half_commitment(twice);
    pieces.matrix.push_back(half_hat(twice)), pieces.matrix.push_back(half_hat(twice_top));
    pieces.commitment.push_back(w.instance.commitment), pieces.commitment.push_back(half_commitment(twice_top));
    std::vector<Bytes> encoded = {encode(table, sibling.input), encode(table, w)};
    Merged m = fold(table, id, {sibling.input, w}, encoded, pieces);
    Input out;
    good &= !verify(table, encoded, m.record, out.instance) && decide(table, out, m.witness);
    tries[0] += m.tries[0], tries[1] += m.tries[1];
  }
  printf("     the rounds passed at rates %.2f and %.2f\n", (double)runs / tries[0], (double)runs / tries[1]);
  expect(good, "the verifier and the decider accept");
}

static void rules() {
  puts("The rules of the table");
  NarrowTable table(8, 8, 4, 2);
  expect(table.obeys_rules(), "the narrow table obeys them");
  auto broken = [&](int parent, int child, int tenths) {
    auto saved = table.ids[parent].eta2;
    table.admit(parent, child, tenths);
    bool obeys = table.obeys_rules();
    table.ids[parent].eta2 = saved;
    return !obeys;
  };
  expect(broken(table.merge(1, ROW), table.merge(1, COLUMN), 25), "rule 1: a child of the same level");
  expect(broken(table.merge(2, ROW), table.merge(1, ROW), 25), "rule 2: a child on the same side");
  expect(broken(table.merge(1, ROW), 0, 26), "rule 3: a bound above tau b / 2");
  table.ids[1].cap2 = 1ULL << 47, table.ids[1].scale_tenths = 1 << 20;
  expect(!table.obeys_rules(), "a radius above q");
}

int main() {
  Random random{1};
  NarrowTable table(16, 16, 4, 3), uneven(8, 24, 4, 3);
  auto [fresh, first] = add_field_leaves(table);
  table.seal(), uneven.seal();
  arithmetic(uneven, random);
  rules();
  narrow(table, random);
  narrow(uneven, random);
  forgeries(table, random);
  forgeries(uneven, random);
  tree(uneven, random);
  late_openings(table, fresh, first, random);
  wide(random, 64, 6);
  wide(random, 1024, 7);
  fraction(table, random);
  printf("%d failures\n", failures);
  return failures != 0;
}
