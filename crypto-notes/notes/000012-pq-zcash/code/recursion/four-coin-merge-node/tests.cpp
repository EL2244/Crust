// Tests of the arithmetic, the bounds, completeness, closure and planted faults.
#include <set>

#include "samples.h"

int wrong = 0;
void expect(const char* what, bool ok) { printf("  %-62s %s\n", what, ok ? "ok" : "WRONG"), wrong += !ok; }
void refuse(const char* what, u32 bad) { printf("  %-62s %s\n", what, failures(bad).c_str()), wrong += !bad; }
void accept(const char* what, u32 bad) {
  printf("  %-62s %s\n", what, failures(bad).c_str()), wrong += !!bad;
}

Poly schoolbook(const Poly& a, const Poly& b) {
  Poly r{};
  for (int i = 0; i < DEG; i++)
    for (int j = 0; j < DEG; j++) {
      u64 m = mul(a.c[i], b.c[j]), &c = r.c[(i + j) % DEG];
      c = i + j < DEG ? add(c, m) : sub(c, m);
    }
  return r;
}

void arithmetic() {
  puts("Arithmetic, against schoolbook products");
  bool product_ok = true, k_ok = true, pair_ok = true, basis_ok = true;
  for (int n = 0; n < 20; n++) {
    Poly a = random_poly(), b = random_poly();
    if (n == 0)
      for (int i = 0; i < DEG; i++) a.c[i] = b.c[i] = q / 2 - (1 << 19);  // the largest halves
    product_ok &= a * b == schoolbook(a, b) && product(conj(widen(a)), widen(b)) == schoolbook(conj(a), b) &&
                  product(widen(a), Factor(conj(b)), true) == schoolbook(conj(a), b);
    K k = random_k(), l = random_k(), co[32], w[32], sum, trace;
    k_ok &= lift(k * l) == schoolbook(lift(k), lift(l)) && k * a == schoolbook(lift(k), a) &&
            conj(lift(k)) == lift(k);
    Poly t = schoolbook(a, conj(b)), rebuilt{};
    trace.c[0] = t.c[0];
    for (int i = 1; i < 4; i++) trace.c[i] = mul(sub(t.c[16 * i], t.c[DEG - 16 * i]), (q + 1) / 2);
    pair_ok &= pair(a, b) == trace;
    unpack(co, a);
    for (int e = 0; e < 32; e++) w[e] = random_k(), sum += w[e] * co[e], rebuilt += shift(lift(co[e]), e);
    basis_ok &= pack(co) == a && rebuilt == a && pair(a, dual_pack(w)) == sum;
  }
  expect("products in R_q, and conjugation", product_ok), expect("products in K and by K", k_ok);
  expect("the pairing", pair_ok), expect("coordinates and the dual basis", basis_ok);
}

void bounds() {
  puts("Layout and bounds");
  std::set<std::pair<int, int>> used;
  int group[4] = {}, rows = 0;
  auto take = [&](int col, int row) { rows++, used.insert({col, row}); };
  bool blocks = true;
  for (int I = 0; I < 2; I++) {
    for (const Cell& c : LAYOUT.cell) {
      take(c.col(I), c.row[I]), group[c.group] += !I;
      blocks &= c.row[I] < ROWS && (c.group != TOPS || block_of(COL_MIXED, c.row[I] / N2) == TOP);
    }
    for (int i = 0; i < PLANES; i++) take(col_first(I), COPY_ROW + i);
    for (int i = 0; i < 4 * BITROWS + 2; i++) {
      Place p = i < 4 * BITROWS ? bit_place(I, i / BITROWS, i % BITROWS) : slack_place(I, 5 * (i % 2));
      take(p.col, p.row), blocks &= block_of(p.col, p.row / N2) > TOP;
    }
  }
  printf("  cells: %d + %d masked, %d low, %d top; messages end at %d, %d, %d, %d\n", group[FIRST],
         group[SECOND], group[LOW], group[TOPS], LAYOUT.message_end[0], LAYOUT.message_end[1],
         LAYOUT.message_end[2], LAYOUT.message_end[3]);
  expect("rows are distinct and lie in their blocks", (int)used.size() == rows && blocks);
  using F = long double;
  F n = DEG * ROWS, beta = sqrtl(BETA2), low = sqrtl(SB), top = sqrtl(ST);
  expect("closure: beta, S_c, H and eta cover the block bounds",
         beta >= sqrtl(S0) + DIGIT * sqrtl(S1) && H_BOUND >= (1 + 32 + 1024 + 32768) * low + 1048576 * top &&
             ETA >= 2 * ((1 + 32 + 1024) * low + 32768 * top));
  expect("tight bodies fit their blocks",
         S0 >= 100 * n && sqrtl(S1) >= (sqrtl(BETA_TIGHT2) + sqrtl(S0)) / DIGIT &&
             SA >= FIRST_CAP + 128 * 8 * 289 && SB >= SECOND_CAP + 128 * 86 * 256);
  F fourth = 0;
  for (const Block& b : BLOCK) fourth += (F)b.bound2 * b.bound2;
  F carry = 16 / 31.0L * sqrtl(1536), y = sqrtl(2.5L * 8.3L * 3.54L * D1 * D2 / 4 * ENERGY);
  expect("the caps on cells are those of Section F",
         FIRST_CAP == floorl(128 * 382 * 1.05L * 85.5L) && SECOND_CAP == floorl(128 * 298 * 1.05L * 85.5L) &&
             ST == ceill(2 * (powl(y / 32768 + carry, 2) + powl(8 * sqrtl(fourth) / 1048576 + carry, 2))));
  expect("(W1), (W2), (W3), and both radii below q",
         72 * 160.0L * ETA + 2 * beta < q &&
             48.0L * OMEGA * H_BOUND + 2 * powl(4 * beta + 2 * OMEGA * sqrtl(n), 2) < q &&
             H_BOUND + (1 << SLACK) < q && 8 * OMEGA * beta < q && 2 * sqrtl(SC2) < q);
}

void challenges() {
  puts("The challenge set");
  int samples = 200000, pass = 0, differ = 0, unstable = 0;
  for (int n = 0; n < samples; n++) {
    Row c{}, moved{};
    for (int w = 0; w < WEIGHT;)
      if (int i = rng() % DEG; !c.c[i]) c.c[i] = 1 - 2 * (rng() & 1), w++;
    long double most = 0;
    for (int m = 1; m < DEG && n < 20000; m += 2) {
      long double x = 0, y = 0;
      for (int i = 0; i < DEG; i++)
        if (c.c[i]) x += c.c[i] * cos(M_PI * i * m / DEG), y += c.c[i] * sin(M_PI * i * m / DEG);
      most = std::max(most, x * x + y * y);
    }
    int k = 2 * (rng() % DEG) + 1;
    for (int i = 0; i < DEG; i++) moved.c[i * k % DEG] = i * k % 256 < DEG ? -c.c[i] : c.c[i];
    bool ok = EMBEDDINGS.passes(c);
    pass += ok, differ += n < 20000 && ok != (most <= OMEGA * OMEGA);
    unstable += EMBEDDINGS.largest(c) != EMBEDDINGS.largest(moved);
  }
  double log_size = (lgamma(129) - lgamma(37) - lgamma(93)) / log(2) + WEIGHT + log2((double)pass / samples);
  printf("  share that passes %.3f, so log2 |C| = %.2f\n", (double)pass / samples, log_size);
  expect("agrees with floating point on 20,000 samples", !differ);
  expect("stable under the Galois group and negation", !unstable);
}

NodePtr honest() {
  puts("Honest merges: depth, bytes of the body and of the history, share of the cap on |z|^2");
  std::vector<NodePtr> kept;
  kept.push_back(make(no_child(), no_child()));
  size_t least = -1, most = 0, total = 0, count = 0;
  int restarts = 0, nonces = 0;
  bool ok = !kept[0]->verdict;
  for (int depth = 1; depth <= 64; depth++) {
    // By turns: a leaf beside the chain, the same proof twice, a cut of an older proof, the base.
    Child chain = kept.back()->expanded(), other = depth % 4 == 2   ? chain
                                                   : depth % 4 == 3 ? kept[depth / 2]->cut()
                                                                    : no_child();
    NodePtr leaf;
    if (depth % 4 == 1) leaf = make(no_child(), no_child()), other = leaf->expanded();
    NodePtr n = depth % 2 ? make(chain, other) : make(other, chain);
    restarts += prover().restarts, nonces += prover().nonces;
    Bytes bytes = encode(n->proof), body;
    encode_body(body, n->proof.body);
    auto back = std::make_unique<Proof>();
    ok &= !n->verdict && decode(*back, bytes) && !verify(*back) && encode(*back) == bytes;
    if (depth >= 4)
      least = std::min(least, body.size()), most = std::max(most, body.size()), total += body.size(), count++;
    if (depth <= 2 || depth % 16 == 0)
      printf("  %2d  %zu  %zu  %.2f\n", n->admitted.instance->tok.height, body.size(),
             bytes.size() - body.size(), (double)norm2(n->proof.body.z, ROWS) / BETA_TIGHT2);
    kept.push_back(std::move(n));
  }
  printf("  bodies from depth 4 on: %zu to %zu bytes, mean %zu; %d restarts, %d more nonces\n", least, most,
         total / count, restarts, nonces);
  expect("all are tight, and survive encoding", ok);
  Writer w;
  kept[1]->admitted.instance->tok.write(w);
  printf("  a token has %zu bytes, and the digests of a node %d\n", w.out.size(), 4 * 8 * RANK2 * 5);
  return std::move(kept[5]);
}

// The checks that fail when rho_4, rho_3 or rho_1 moves with all that follow. Unless a test names
// other checks, its change must move every challenge of the top node.
constexpr u32 opening = OPEN_A | OPEN_POINT | OPEN_THETA, last = opening | TEST | SUM_LAST;
constexpr u32 all = last | SUM1 | SUM_CT | SUM2;
void faults_in_transit(const Node& n) {
  puts("Changes to a finished proof");
  auto test = [&](const char* what, std::function<void(Proof&)> change, u32 expected = all) {
    auto p = std::make_unique<Proof>(n.proof);
    for (auto& r : p->records)
      for (auto& s : r.slot)
        if (s.token) s.token = std::make_shared<Token>(*s.token);
    change(*p);
    u32 bad = verify(*p);
    refuse(what, bad), wrong += bad != expected;
  };
  int accepted = 0;
  auto body = std::make_unique<Body>();
  auto open = std::make_unique<Opened>();
  for (int m = 0; m < ELL; m++) {
    *body = n.proof.body;
    if (m < CELLS)
      body->cell[m].c[rng() % DEG] ^= 1;
    else
      body->z[m - CELLS].c[rng() % DEG] ^= 1;
    accepted += !check_body(*body, *n.admitted.instance, *open);
  }
  expect("one bit in each of the 1,180 elements of the body", !accepted);
  test("first digest of the top node", [](Proof& p) { p.d[0].c[0][0] ^= 1; }, DIGESTS | all);
  test("second digest", [](Proof& p) { p.d[1].c[8][7] ^= 1; }, DIGESTS | last | SUM2);
  test("third digest", [](Proof& p) { p.d[2].c[0][0] ^= 1; }, DIGESTS | last);
  test("fourth digest", [](Proof& p) { p.d[3].c[8][7] ^= 1; }, DIGESTS | opening);
  test("count of ones of the top node", [](Proof& p) { p.records.back().x.ones ^= 1; });
  test("image of the top node", [](Proof& p) { p.records.back().x.image.c[127] ^= 1; });
  test("retry byte of the top node", [](Proof& p) { p.records.back().retry ^= 1; });
  test("public input of a leaf", [](Proof& p) { p.records[0].x.image.c[7] ^= 1; });
  test("digest in the history", [](Proof& p) { p.records[2].slot[0].d[3].c[8][7] ^= 1; });
  test("children swapped", [](Proof& p) { std::swap(p.records.back().slot[0], p.records.back().slot[1]); });
  test("child replaced by the base", [](Proof& p) { p.records.back().slot[1].kind = Record::BASE_SLOT; });
  test(
      "a record that names itself", [](Proof& p) { p.records.back().slot[0].index = p.records.size() - 1; },
      FORMAT);
  auto cut = [](Proof& p) -> Token& {
    for (auto& r : p.records)
      if (r.slot[1].token) return *r.slot[1].token;
    abort();
  };
  test("state of a cut", [&](Proof& p) { cut(p).state[31] ^= 1; });
  test("digest of a cut", [&](Proof& p) { cut(p).d[3].c[8][7] ^= 1; });
  test("Lambda_j of a cut", [&](Proof& p) { cut(p).pub.lambda[9].c[127] ^= 1; });
  test("omega_j of a cut", [&](Proof& p) { cut(p).pub.omega[9].c[0] ^= 1; });
  test("kappa_0 of a cut", [&](Proof& p) { cut(p).pub.kappa0.c[3] ^= 1; });
  test("kappa'_a of a cut", [&](Proof& p) { cut(p).pub.kappa_ct[3] ^= 1; });
  test("height of a cut", [&](Proof& p) { cut(p).height ^= 1; });
  test("base bit of a cut", [&](Proof& p) { cut(p).pub.base ^= 1; });
  test("size of a cut", [&](Proof& p) { cut(p).size ^= 1; });
  test(
      "omega_j of a cut, not fixed by conjugation", [&](Proof& p) { cut(p).pub.omega[3].c[100] ^= 1; },
      FORMAT);
  test("q added to a residue of an image", [](Proof& p) { p.records[0].x.image.c[7] += q; }, FORMAT);
  if (SYMBOLS) test("symbol of a cut", [&](Proof& p) { cut(p).symbol.c[127] ^= 1; });
  if (SYMBOLS) test("symbol in the history", [](Proof& p) { p.records[2].slot[0].symbol.c[0] ^= 1; });
  Bytes bytes = encode(n.proof);
  auto p = std::make_unique<Proof>();
  accepted = 0;
  for (int i = 0; i < 300; i++) {
    Bytes b = bytes;
    b[i < 20 ? i : i < 40 ? b.size() - 1 - (i - 20) : rng() % b.size()] ^= 1 << rng() % 8;
    accepted += decode(*p, b) && !verify(*p);
  }
  expect("one bit in each of 300 encodings", !accepted);
  bytes.push_back(0);
  expect("a trailing byte", !decode(*p, bytes));
}

void caps(const Node& n) {
  puts("Caps");
  Admitted tall = n.admitted;
  for (int over = 0; over < 2; over++) {
    tall.instance = std::make_shared<Instance>(*n.admitted.instance);
    tall.instance->tok.height = HEIGHT_CAP - 1 + over;
    u32 verdict = make({&tall, Record::CUT}, no_child())->verdict;
    over ? refuse("height one above the cap", verdict) : accept("height at the cap, over a cut", verdict);
  }
  tall.instance->tok.height = 5, tall.instance->tok.size = SIZE_CAP;
  refuse("size above the cap", make({&tall, Record::CUT}, no_child())->verdict);
}

void false_systems(const Node& n) {
  puts("Columns that violate the system, proved by the honest rounds");
  Payload y = random_payload();
  Input x = y.input();
  Tamper lax;
  lax.skip_checks = true;
  auto test = [&](const char* what, std::function<void(Columns&)> change, Input input) {
    refuse(what, make(n.expanded(), no_child(), y, input, change, lax)->verdict);
  };
  Input image = x, ones = x;
  image.image.c[9] ^= 1, ones.ones++;
  test("false image, a clause (L)", nullptr, image);
  test("false count of ones, a clause (F)", nullptr, ones);
  y.s[30].c[0] = 2;
  test("payload entry 2", nullptr, y.input());
  y.s[30].c[0] = 1, x = y.input();
  test("unused bit set to 2", [](Columns& w) { w.at(bit_slice(24, 25)).c[0] = 2; }, x);
  test("bit of a preimage", [](Columns& w) { w.at(bit_place(0, 1, 79)).c[3] ^= 1; }, x);
  test("slack bit", [](Columns& w) { w.at(slack_place(0, 3)).c[slack_offset(3)] ^= 1; }, x);
  test("digit of the copy", [](Columns& w) { w.s[col_first(1)][COPY_ROW].c[4]++; }, x);
  test("low digit of a response", [](Columns& w) { w.s[col_low(0)][100].c[4]++; }, x);
  test(
      "digit block above its bound, with the response unchanged",
      [](Columns& w) {
        for (int i = 0; i < 230; i++)
          for (int u = 0; u < DEG; u++) w.s[col_low(0)][i].c[u] += DIGIT, w.s[col_high(0)][i].c[u]--;
      },
      x);
  accept("control: other digits for the response, within the bounds",
         make(n.expanded(), no_child(), y, x, [](Columns& w) {
           w.s[col_low(0)][7].c[1] += DIGIT, w.s[col_high(0)][7].c[1]--;
         })->verdict);

  puts("A false image, with the sumcheck patched round by round");
  Poly shift_by{};
  shift_by.c[9] = 1, image = x, image.image += shift_by;
  for (int rounds = 1; rounds <= 2; rounds++) {
    lax.message = [&](int round, Body& o, const Instance& self) {
      K delta = pair(shift_by, prover().system.image_weight), w[PSI1];
      if (round == 1) add_to_value(o, self, AT_PSI1, 0, delta);
      if (round == 2 && rounds == 2)
        lagrange<PSI1>(w, self.r1), add_to_value(o, self, AT_PSI2, 0, w[0] * delta);
    };
    refuse(rounds == 1 ? "psi_1 patched" : "psi_1 and psi_2 patched",
           make(n.expanded(), no_child(), y, image, nullptr, lax)->verdict);
  }
}

// Lemma 10: a child that fails a check cannot be merged. Messages are changed before they are
// hashed, so that the digests match.
void closure(const Node& n) {
  puts("Invalid children: the checks that the child fails, and then its parent");
  Payload y = random_payload();
  auto report = [&](const char* what, NodePtr child) {
    for (int I = 0; I < 2; I++) {
      Tamper lax;
      lax.skip_checks = true;
      Child c = I ? child->expanded() : child->cut();
      u32 parent = make(I ? no_child() : c, I ? c : no_child(), y, y.input(), nullptr, lax)->verdict;
      printf("  %-40s %-10s %-11s %s\n", what, I ? "expanded" : "cut", failures(child->verdict).c_str(),
             failures(parent).c_str());
      wrong += !child->verdict || !parent;
    }
  };
  auto changed = [&](int round, std::function<void(Body&, const Instance&)> f) {
    Tamper t;
    t.message = [=](int r, Body& o, const Instance& x) {
      if (r == round) f(o, x);
    };
    return make(n.expanded(), no_child(), y, y.input(), nullptr, t);
  };
  auto value = [&](int round, int v, int e) {
    return changed(round, [=](Body& o, const Instance& x) { add_to_value(o, x, v, e, K(1)); });
  };
  auto cell = [&](int round, int v) {
    return changed(round, [=](Body& o, const Instance&) { o.cell[LAYOUT.value[v].cell].c[16] ^= 1; });
  };
  report("commitment U of a later column", value(0, AT_U + 40, 3));
  report("norm form h", cell(0, AT_H + 2));
  report("output y", cell(1, AT_Y + 4));
  report("psi_1 on the grid", value(1, AT_PSI1, 2));
  report("psi_1 at an extra point", value(1, AT_PSI1, N1 + 1));
  report("psi_2 on the grid", value(2, AT_PSI2, 2));
  report("psi_2 beyond the grid", value(2, AT_PSI2 + 1, 9));
  report("value V", value(3, AT_V + 6, 0));
  report("contraction V'", value(3, AT_VP + 6, 0));
  Input x = y.input();
  x.ones++;
  report("false clause (F)", make(n.expanded(), no_child(), y, x));
  Tamper t;
  t.digest = [](int i, const Poly*, Digest& d) { return d.c[0][0] ^= i == 3, true; };
  report("last digest", make(n.expanded(), no_child(), y, y.input(), nullptr, t));
  auto columns = [&](std::function<void(Columns&)> change) {
    Tamper lax;
    lax.skip_checks = true;
    NodePtr c = make(n.expanded(), no_child(), y, y.input(), change, lax);
    reopen(*c);
    return c;
  };
  report("block norm above its bound", columns([](Columns& w) {
           for (int i = 0; i < 60; i++)
             for (int u = 0; u < DEG; u++)
               w.s[col_low(0)][i].c[u] += (u & 1 ? 1 : -1) * DIGIT,
                   w.s[col_high(0)][i].c[u] -= u & 1 ? 1 : -1;
         }));
  report("bit block with an entry 2", columns([](Columns& w) { w.at(bit_slice(24, 25)).c[0] = 2; }));
}

void hostile_children() {
  puts("Tight children at their caps, merged as cuts: share of the cap on |z|^2, and bytes");
  for (Shape shape : {ONE_ROW, ONE_EMBEDDING}) {
    NodePtr a = hostile(shape, 0.97), b = hostile(shape, 0.97);
    Bytes body;
    encode_body(body, a->proof.body);
    printf("  %-14s %.3f  %zu  %s\n", shape == ONE_ROW ? "one row" : "one embedding",
           (double)norm2(a->proof.body.z, ROWS) / BETA_TIGHT2, body.size(),
           failures(a->verdict | b->verdict).c_str());
    int restarts = 0, nonces = 0, runs = 100;
    u32 bad = a->verdict | b->verdict;
    double share = 0;
    for (int i = 0; i < runs; i++) {
      NodePtr n = make(a->cut(), b->cut());
      bad |= n->verdict, restarts += prover().restarts, nonces += prover().nonces;
      share = std::max(share, (double)norm2(n->proof.body.z, ROWS) / BETA_TIGHT2);
    }
    printf("    %d parents: %d restarts, %d more nonces, largest share %.2f\n", runs, restarts, nonces,
           share);
    accept("  all parents", bad);
  }
}

// y against the definition of Pi in Section E.
void shortness_output(const Node& child) {
  NodePtr n = make(child.expanded(), child.cut());
  const Instance& x = *n->admitted.instance;
  static i64 y[32 * Y_ELEMS][4];
  for (int j = 0; j < COLS; j++) {
    static i64 inner[4][D2 + 7][4];
    memset(inner, 0, sizeof inner);
    for (int i = 0; i < ROWS; i++) {
      i64 row[DEG], co[32][4];
      std::copy(prover().w.s[j][i].c, prover().w.s[j][i].c + DEG, row);
      unpack_coordinates<i64>(co, row, iplus, iminus);
      for (int t = 0; t < D2; t++)
        for (int e = 0; e < 32; e++)
          for (int c = 0; c < 4; c++) inner[e / 8][t + e % 8][c] += x.b.coefficient(i, t) * co[e][c];
    }
    for (int e1 = 0; e1 < 4; e1++)
      for (int t = 0; t < D1; t++)
        for (int u = 0; u < D2 + 7; u++)
          for (int c = 0; c < 4; c++) y[t + u][c] += x.a.coefficient(4 * j + e1, t) * inner[e1][u][c];
  }
  bool same = true;
  for (int m = 0; m < Y_ELEMS; m++) {
    i64 packed[DEG], co[32][4];
    n->proof.body.integers(packed, AT_Y + m);
    unpack_coordinates<i64>(co, packed, iplus, iminus);
    same &= !memcmp(co, y[32 * m], sizeof co);
  }
  puts("The shortness test");
  expect("y is the sum in the definition", same);
}

// Each case breaks one condition and keeps the others. A line covers every index of its kind, and
// gives the checks that the body fails and those that its parent fails, in either slot.
void single_conditions(const Node& n) {
  puts("One condition at a time: cases, the checks that the body fails, and its parent");
  Payload y = random_payload();
  Tamper lax;
  lax.skip_checks = true;
  using Change = std::function<void(Columns&, int slot)>;
  int cases = 0;
  auto report = [&](const char* what, u32 body, u32 parent) {
    printf("  %-56s %2d  %-8s %s\n", what, cases, failures(body).c_str(),
           parent ? failures(parent).c_str() : "");
    cases = 0;
  };
  auto check = [&](const Node& child, u32 body, u32 parent = 0, Change change = nullptr) {
    bool ok = child.verdict == body;
    for (int I = 0; I < 2 && parent; I++) {
      auto columns = [&](Columns& w) { change ? change(w, I) : void(); };
      ok &= make(I ? no_child() : child.cut(), I ? child.cut() : no_child(), y, y.input(), columns, lax)
                ->verdict == parent;
    }
    if (!ok)
      printf("  WRONG in case %d of the next line, where the body fails %s\n", cases,
             failures(child.verdict).c_str());
    cases++, wrong += !ok;
  };
  auto in_round = [&](int round, std::function<void(Body&, const Instance&)> f) {
    Tamper t = lax;
    t.message = [=](int r, Body& o, const Instance& x) { r == round ? f(o, x) : void(); };
    return t;
  };
  auto merged = [&](const Tamper& t) { return make(n.expanded(), no_child(), y, y.input(), nullptr, t); };
  auto recheck = [](Node& c) {
    c.verdict = check_body(c.proof.body, *c.admitted.instance, c.admitted.open), reopen(c);
  };
  // Adds to the integers of an h_f or of a part of y, at pairs of place and amount.
  auto add_integers = [](Body& o, int v, std::initializer_list<std::pair<int, i64>> more) {
    i64 x[DEG];
    o.integers(x, v);
    for (auto [u, amount] : more) x[u] += amount;
    write_planes(o.cell + LAYOUT.value[v].cell, LAYOUT.value[v].planes, x);
  };
  Poly e0{}, e1{};
  e0.c[0] = e1.c[1] = 1;

  // (D). A digest hashes the bits of another preimage, which the parent then holds.
  for (int k = 0; k < 4 * RANK1; k++) {
    Poly other[RANK1];
    Tamper t;
    t.digest = [&](int i, const Poly* p, Digest& d) {
      if (i != k / RANK1) return true;
      std::copy(p, p + RANK1, other);
      other[k % RANK1].c[3] ^= 1;
      return digest(d, other);
    };
    NodePtr c = merged(t);
    std::copy(other, other + RANK1, c->admitted.open.p[k / RANK1]);
    check(*c, DIGESTS, SUM1);
  }
  report("digest of another preimage", DIGESTS, SUM1);
  // Y^2 - 1 and Y + Y^7 pair to 0 with Y and with 1, so each meets one of the two weights of a row.
  for (int k = 0; k < 8 * RANK2; k++) {
    Tamper t;
    t.digest = [=](int i, const Poly*, Digest& d) {
      u64* row = d.c[k / 2 % RANK2];
      if (i == k / (2 * RANK2) && k % 2) row[1] = add(row[1], 1), row[7] = add(row[7], 1);
      if (i == k / (2 * RANK2) && k % 2 == 0) row[2] = add(row[2], 1), row[0] = sub(row[0], 1);
      return true;
    };
    check(*merged(t), DIGESTS, SUM1);
  }
  report("row of a digest", DIGESTS, SUM1);

  // (S) and (O)
  for (int r = 0; r < RANK; r++)
    check(*merged(in_round(
              0, [=](Body& o, const Instance& x) { add_to_value(o, x, AT_U + RANK * (4 + r) + r, e1); })),
          OPEN_A, SUM1);
  report("row of a commitment", OPEN_A, SUM1);
  for (int j = 0; j < COLS; j++)
    check(*merged(in_round(3,
                           [=](Body& o, const Instance& x) {
                             auto pub = std::make_unique<Coefficients>();
                             prover().system.coefficients(*pub);
                             Poly w = pub->omega[j] * o.value(AT_V + j, x);
                             K k = -pair(e0, pub->lambda[j] + w + w) * inverse(pair(e0, pub->omega[j]));
                             add_to_value(o, x, AT_V + j, 0, k);
                           })),
          OPEN_POINT, SUM1);
  report("V_j moved to another root of the last check of (S)", OPEN_POINT, SUM1);
  for (int j = 0; j < COLS; j++)
    check(*merged(in_round(3,
                           [=](Body& o, const Instance& x) {
                             auto full = std::make_unique<Instance>(x);
                             full->contract_test();
                             const Poly& a = full->a_hat[j];
                             add_to_value(o, x, AT_VP + j, pair(e1, a) * e0 - pair(e0, a) * e1);
                           })),
          OPEN_THETA, SUM1);
  report("V'_j moved in the kernel of (P)", OPEN_THETA, SUM1);
  check(*unclaimed(nullptr, in_round(1,
                                     [](Body& o, const Instance& x) {
                                       add_to_value(o, x, AT_PSI1, 0, K(1));
                                       add_to_value(o, x, AT_PSI1, 1, -K(1));
                                     })),
        SUM2, SUM1);
  report("psi_1 changed, with the same sum", SUM2, SUM1);

  // The clauses on the copy. The child's constant term misses its target by 1. The parent's copy
  // holds the child's value and breaks a clause (F), or the target and breaks a clause (L).
  for (int cheat = 0; cheat < 2; cheat++) {
    auto copy = [=](int e, i64 by) {
      return [=](Columns& w, int I) {
        K co[32];
        co[e] = K(residue(cheat * by));
        Row* planes = &w.s[col_first(I)][COPY_ROW];
        Poly more = pack(co);
        i64 x[DEG];
        for (int u = 0; u < DEG; u++) {
          x[u] = centered(more.c[u]);
          for (int i = 0; i < PLANES; i++) x[u] += planes[i].c[u] * (1LL << 5 * i);
        }
        write_planes(planes, PLANES, x);
      };
    };
    u32 parent = cheat ? SUM1 : SUM_CT;
    for (int a = 0; a < 4; a++) {
      NodePtr c = unclaimed(nullptr);
      c->admitted.instance->tok.pub.kappa_ct[a]++, recheck(*c);
      check(*c, SUM_CT, parent, copy(a, 1));
    }
    report(cheat ? "psi_1 at an extra point, with the target in the copy" : "psi_1 at an extra point", SUM_CT,
           parent);
    for (int f = 0; f < BLOCKS; f++) {
      i64 more = BLOCK[f].bits ? 1 : BLOCK[f].bound2 + 1;
      NodePtr c = unclaimed(
          nullptr, in_round(0, [=](Body& o, const Instance&) { add_integers(o, AT_H + f, {{0, more}}); }));
      Instance& x = *c->admitted.instance;
      x.tok.pub.kappa0 -= pair(e0, x.omega_block[f]) * more, recheck(*c);
      // A slack of -1 is written as 2^24 - 1.
      check(*c, NORMS, parent, copy(4 + f, BLOCK[f].bits ? -1 : -(1 << SLACK)));
    }
    report(cheat ? "ct h_f past its bound, with the target in the copy" : "ct h_f past its bound", NORMS,
           parent);
  }

  // Opposite errors, which would cancel under equal weights or challenges.
  check(*merged(in_round(0,
                         [=](Body& o, const Instance& x) {
                           add_to_value(o, x, AT_U + RANK * 4, e1), add_to_value(o, x, AT_U + RANK * 5, -e1);
                         })),
        OPEN_A, SUM1);
  report("opposite errors in two commitments", OPEN_A, SUM1);
  NodePtr c = unclaimed(nullptr);
  c->admitted.instance->tok.pub.kappa_ct[0] = 1, c->admitted.instance->tok.pub.kappa_ct[1] = q - 1,
  recheck(*c);
  check(*c, SUM_CT, SUM_CT);
  report("opposite errors at two extra points", SUM_CT, SUM_CT);
  for (u32 sum : {SUM1, SUM_CT}) {
    NodePtr pair[2] = {unclaimed(nullptr), unclaimed(nullptr)};
    for (int I = 0; I < 2; I++) {
      Coefficients& pub = pair[I]->admitted.instance->tok.pub;
      u64& constant = sum == SUM1 ? pub.kappa0.c[0] : pub.kappa_ct[0];
      constant = add(constant, residue(1 - 2 * I)), recheck(*pair[I]);
      check(*pair[I], sum);
    }
    u32 parent = make(pair[0]->cut(), pair[1]->cut())->verdict;
    wrong += parent != sum;
    report("opposite errors in two children", sum, parent);
  }

  // A block breaks its bound, and h_f is lowered to meet it.
  for (int f = 0; f < BLOCKS; f++) {
    const Block& b = BLOCK[f];
    int digit = sqrt(b.bound2 / (DEG * N2 * b.slices)) + 1;
    auto fill = [=](Columns& w) {
      Row* s = &w.s[b.col][N2 * b.slice];
      if (b.bits) s->c[0] = 2;
      for (int i = 0; i < DEG * N2 * b.slices && !b.bits; i++)
        s[i / DEG].c[i % DEG] = rng() & 1 ? digit : -digit;
    };
    i64 over = b.bits ? 8 : (i64)digit * digit * DEG * N2 * b.slices - b.bound2;
    check(*unclaimed(fill,
                     in_round(0, [=](Body& o, const Instance&) { add_integers(o, AT_H + f, {{0, -over}}); })),
          SUM1, SUM1);
  }
  report("block past its bound, with a false h_f", SUM1, SUM1);

  // The other bounds of (N), and tightness. Other digits for the same value raise the norm of a
  // group. The check reads neither h - h* nor the coordinates of y past degree 352.
  auto spread = [&](Group g, int rows) {
    return unclaimed(nullptr, in_round(0, [=](Body& o, const Instance&) {
                       for (int v = AT_U, left = rows; v < AT_H && left; v++) {
                         Row* p = o.cell + LAYOUT.value[v].cell;
                         if (LAYOUT.cell[p - o.cell].group != g || LAYOUT.cell[p - o.cell + 7].group != g)
                           continue;
                         for (int u = 0; u < DEG; u++) p[0].c[u] += 3 * BASE, p[1].c[u] -= 3;
                         left--;
                       }
                     }));
  };
  auto wave = [](Columns& w) { at_bounds(w, ONE_EMBEDDING); };
  check(*unclaimed(wave, {}, BETA2 + 1), NORMS | LOOSE, NORMS);
  report("response above beta", NORMS | LOOSE, NORMS);
  check(*spread(FIRST, 4), NORMS, NORMS);
  report("cells above S_c", NORMS, NORMS);
  check(*unclaimed(nullptr, in_round(0,
                                     [&](Body& o, const Instance&) {
                                       add_integers(o, AT_H, {{1, 280000000}, {DEG - 1, 280000000}});
                                     })),
        NORMS | LOOSE, NORMS);
  report("h_f above H", NORMS | LOOSE, NORMS);
  check(*unclaimed(nullptr, in_round(1,
                                     [&](Body& o, const Instance&) {
                                       add_integers(o, AT_Y + Y_ELEMS - 1, {{1, ETA + 1}});
                                     })),
        NORMS | LOOSE, NORMS);
  report("coordinate of y above eta", NORMS | LOOSE, NORMS);
  check(*unclaimed(wave, {}, BETA_TIGHT2 + 1, BETA2), LOOSE);
  report("response above beta_h", LOOSE, 0);
  check(*spread(FIRST, 1), LOOSE), check(*spread(SECOND, 1), LOOSE);
  report("group of masked cells above its cap", LOOSE, 0);
  check(*unclaimed(
            nullptr,
            in_round(0, [](Body& o, const Instance&) { o.cell[LAYOUT.value[AT_NONCE1].cell].c[9] = -17; })),
        LOOSE);
  report("low digit of size 17", LOOSE, 0);
  check(*unclaimed(nullptr, in_round(1,
                                     [&](Body& o, const Instance&) {
                                       add_integers(o, AT_Y + Y_ELEMS - 1, {{1, 210 << 15}});
                                     })),
        LOOSE);
  report("top planes above their cap", LOOSE, 0);
  c = unclaimed(nullptr, in_round(0, [&](Body& o, const Instance&) { add_integers(o, AT_H, {{0, -1}}); }));
  c->admitted.instance->tok.pub.kappa0 += pair(e0, c->admitted.instance->omega_block[0]), recheck(*c);
  check(*c, LOOSE);
  report("negative ct h_f", LOOSE, 0);
}

// A path of expanded merges up to the cap on the height. Its records keep their indices.
void longest_path() {
  puts("A path of expanded merges");
  Verifier v;
  NodePtr n = make(no_child(), no_child());
  for (int height = 1; height <= HEIGHT_CAP + 1; height++) {
    NodePtr next(new Node);
    Payload y = random_payload();
    if (!merge(next->proof, n->expanded(), no_child(), y, y.input())) abort();
    Admitted& a = next->admitted;
    a.proof = &next->proof, a.instance = v.node(next->proof, height, next->proof.d);
    if (check_body(next->proof.body, *a.instance, a.open)) abort();
    n = std::move(next);
    if (height < HEIGHT_CAP) continue;
    auto back = std::make_unique<Proof>();
    u32 verdict = decode(*back, encode(n->proof)) ? verify(*back) : FORMAT;
    height == HEIGHT_CAP ? accept("height 1,024", verdict) : refuse("height 1,025", verdict);
  }
}

int main() {
  printf("Symbols: %s\n", SYMBOLS ? "yes" : "no");
  arithmetic(), bounds(), challenges();
  NodePtr n = honest();
  faults_in_transit(*n), caps(*n), false_systems(*n), closure(*n), hostile_children();
  if (SYMBOLS) {
    Admitted lie = n->admitted;
    auto body = std::make_unique<Proof>(n->proof);
    Payload y = random_payload();
    // The header carries the symbol of another body, and the columns hold the true one.
    body->body.z[0].c[0]++, lie.proof = body.get();
    puts("Symbols");
    for (int I = 0; I < 2; I++) {
      Child c{&lie, Record::EXPANDED};
      refuse(I ? "false symbol in the second slot" : "false symbol in the first slot",
             make(I ? no_child() : c, I ? c : no_child(), y, y.input(), [&](Columns& w) {
               place_child(w, I, n->proof.body, n->admitted.open);
             })->verdict);
    }
  }
  shortness_output(*n), single_conditions(*n), longest_path();
  printf("%d wrong\n", wrong);
  return wrong != 0;
}
