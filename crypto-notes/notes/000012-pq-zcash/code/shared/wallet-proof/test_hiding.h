// test_hiding.h: members of Bench in test.cpp. The prover is run again on the challenges of a first run, with changed masks.
enum Piece { S, A, PADDED, E2, E1, E3, CHI, OPENED, G, SHORT, LAST, OFFSET, PIECES };
using View = std::array<std::vector<F>, PIECES>;
View base;

// Runs the prover on fixed challenges, up to the cross terms or to the end, and cuts its view into pieces.
View view(const u64* w, bool whole, std::function<void(Prover&)> change = nullptr) {
  View v;
  int layer_rounds = (f.instance_bits + 1) / 2 + 7, first_layer = 2 + f.first_steps(), ring = first_layer + 4 * layer_rounds, cross = ring + 9 + (f.block_bits > 0);
  prover.transcript.tamper = [&](int round, u8* m, int bytes) {
    std::vector<F> words((bytes + 15) / 16);
    memcpy((void*)words.data(), m, bytes);
    if (round == cross) return v[E2] = {words[0]}, v[E1] = {words[1]}, void(v[E3] = {words[2]});
    bool a = round >= first_layer && round < ring && (round - first_layer) % layer_rounds == layer_rounds - 1;
    append(v[round == 0 ? G : a ? A : round == ring + 4 ? S : round < cross ? PADDED : round < cross + 5 ? SHORT : LAST], words);
  };
  prover.after_draws = change, prover.skip_response = !whole;
  if (!prover.load(w, {1, 2, 3, 4}, {0}) && !prover.careless) abort();
  if (prover.stage_done) prover.stage_done("load");
  prover.commit(record.data(), whole);
  bool ok = prover.weigh() && prover.descend(3) && prover.descend(2) && prover.descend(1) && prover.descend(0) && prover.ring_switch() && prover.shorten();
  v[CHI].assign(prover.chi.p, prover.chi + f.dimension()), v[CHI][f.mask_places() - 1] = F();
  if (!ok || (whole && !prover.open())) abort();
  for (int q = 0; q < f.queries && whole; q++) {  // the salts repeat, so differences of stored cells are differences of symbols
    const u8* p = &record[f.record_bytes() - long(f.queries - q) * f.query_bytes() + 8 * f.salt_words()];
    for (int u = 0; u < f.data_cells() + 2; u++) {
      F cell;
      memcpy((void*)&cell, p + 16 * u, 16);
      if (u == f.data_cells()) v[OFFSET].push_back(F(cell.lo >> 32, cell.hi >> 32)), cell = F(u32(cell.lo), u32(cell.hi));
      v[OPENED].push_back(cell);
    }
  }
  return v;
}
void fix_challenges() {
  reset();
  base = view(witness(0), true), honest = record, answers = prover.transcript.log;
  prover.transcript.replay = &answers, prover.seeds_fixed = true;
}
static std::vector<int> moved(const View& a, const View& b, int piece) {
  std::vector<int> m;
  for (size_t i = 0; i < a[piece].size(); i++)
    if (a[piece][i] != b[piece][i]) m.push_back(i);
  return m;
}
static void flip_symbol(Prover& p, int cell, int symbol, int place, int bit) { p.commitment.row(2 * cell + bit / 8)[place] ^= 1ull << (8 * symbol + bit % 8); }
static void add_element(Prover& p, int cell, int place, const F& x) {
  F c = constants().cell_inverse(x);
  p.commitment.row(2 * cell)[place] ^= c.lo, p.commitment.row(2 * cell + 1)[place] ^= c.hi;
}

// Each class of masks must move its own piece as stated and leave the pieces before it alone.
void test_masks() {
  static const char* name[PIECES] = {"s", "a", "padded", "e2", "e1", "e3", "chi", "opened", "g", "h,g2", "last", "offset"};
  fix_challenges();
  int ring = f.data_cells(), pi = ring + 1, mu = ring + 2, zn = f.mask_places(), per_layer = (f.pads() - 2 - 52 - 2 * ((1 << f.block_bits) - 1) - 4 * (f.symbol_radix()[1] - 4)) / 4;
  auto run = [&](const char* what, int runs, Piece own, std::set<int> fixed, std::function<int(Prover&, int)> change) {
    int bad = 0, count[PIECES] = {};
    for (int i = 0; i < runs; i++) {
      int only = -1;  // the one word of the piece that may move; -1: any, at least one; -2: none need move
      View v = view(witness(0), true, [&](Prover& p) { only = change(p, i); });
      for (int k = 0; k < PIECES; k++) {
        auto m = moved(base, v, k);
        count[k] += !m.empty();
        bad += k == own ? (only >= 0 ? m != std::vector<int>{only} : only == -1 && m.empty()) : (k < own || fixed.count(k)) && !m.empty();
      }
    }
    printf("%-44s %3d runs, %d against the rule; moved:", what, runs, bad), expect(!bad);
    for (int k = 0; k < PIECES; k++)
      if (count[k]) printf(" %s %d", name[k], count[k]);
    puts("");
  };
  auto idle = [&](int i) { return i >= 2 && i < 2 + 4 * per_layer && (i - 2) % per_layer == per_layer - 1; };
  run("a bit of a ring row, from place 32 on", 32, S, {A}, [&](Prover& p, int i) { return flip_symbol(p, ring, random() % 4, zn + random() % 64, i % 16), i % 16; });
  run("an idle pad", 8, A, {}, [&](Prover& p, int i) { return flip_symbol(p, pi, random() % 8, f.pad_place(1 + per_layer * (i % 4 + 1)), random() % 16), i % 4; });
  std::vector<int> others;
  for (int i = 0; i < f.pads(); i++)
    if (!idle(i)) others.push_back(i);
  run("another pad, each once", others.size(), PADDED, {}, [&](Prover& p, int i) { return flip_symbol(p, pi, random() % 8, f.pad_place(others[i]), random() % 16), i; });
  run("a row (0, y), y < 16, at place 31", 16, E2, {E1, E3}, [&](Prover& p, int i) { return flip_symbol(p, i / 8, i % 8, zn - 1, random() % 16), 0; });
  run("pi at place 32", 8, E1, {E3}, [&](Prover& p, int i) { return flip_symbol(p, pi, i, zn, random() % 16), 0; });
  run("mu at place 32", 8, E3, {}, [&](Prover& p, int i) { return flip_symbol(p, mu, i, zn, random() % 16), 0; });
  run("mu at another place", 32, E1, {OPENED}, [&](Prover& p, int) { return flip_symbol(p, mu, random() % 8, zn + 1 + random() % (f.dimension() - zn - 1), random() % 16), -2; });
  run("a data row below place 31", 64, CHI, {}, [&](Prover& p, int) { int n = random() % (zn - 1); return flip_symbol(p, random() % ring, random() % 8, n, random() % 16), n; });
  run("the offset", 32, G, {SHORT}, [&](Prover& p, int) { int n = random() % f.response_length(); return flip_symbol(p, ring, 4 + random() % 4, n, random() % 16), n / 2; });
  // The two composed shifts in the proof that the view is uniform.
  view(witness(0), false);
  F beta = answers[f.rounds() - 10].challenge(0), over = inv(square(beta));
  std::vector<F> alpha(prover.alpha.p, prover.alpha + f.dimension()), lambda(prover.lambda.p, prover.lambda + f.dimension()), target(f.dimension());
  int reached = 0;
  run("chi moved to a target, with e1 and e3 fixed", 4, CHI, {}, [&](Prover& p, int) {
    std::vector<F> shift(f.dimension());
    for (int n = 0; n < f.dimension(); n++) target[n] = F(random(), random()), shift[n] = n == zn - 1 || n == zn ? F() : target[n] * over;
    shift[zn] = dot(alpha.data(), shift.data(), f.dimension()) * inv(alpha[zn]);
    F on_pi = (target[zn] + square(beta) * shift[zn]) * inv(beta);
    shift[zn - 1] = (alpha[zn] * on_pi + dot(lambda.data(), shift.data(), f.dimension())) * inv(lambda[zn - 1]);
    for (int n = 0; n < f.dimension(); n++) add_element(p, mu, n, shift[n]);
    add_element(p, pi, zn, on_pi);
    prover.stage_done = [&](const char* stage) {
      if (stage != std::string("columns")) return;
      bool all = true;
      for (int n = 0; n < f.dimension(); n++) all &= n == zn - 1 || prover.chi[n] + base[CHI][n] == target[n];
      reached += all;
    };
    return -1;
  });
  prover.stage_done = nullptr;
  printf("  target reached in %d of 4\n", reached), expect(reached == 4);
  run("a data row moved below place t, chi fixed", 16, OPENED, {SHORT}, [&](Prover& p, int) {
    int row = random() % (8 * ring), n = random() % f.queries, bit = random() % 16;
    flip_symbol(p, row / 8, row % 8, n, bit);
    add_element(p, mu, n, prover.weight_of_row(row) * CANTOR[bit] * over);
    return -1;
  });
}

// Another witness and other masks, with mu chosen so that chi repeats: the words that follow from chi must repeat too.
void test_same_chi() {
  fix_challenges();
  F over = inv(square(answers[f.rounds() - 10].challenge(0)));
  std::vector<F> chi(prover.chi.p, prover.chi + f.dimension());
  int same = 0, n = 4;
  for (int i = 1; i <= n; i++) {
    view(witness(i), false);
    std::vector<F> other(prover.chi.p, prover.chi + f.dimension());
    View v = view(witness(i), true, [&](Prover& p) { for (int k = 0; k < f.dimension(); k++) add_element(p, f.data_cells() + 2, k, (chi[k] + other[k]) * over); });
    same += v[CHI] == base[CHI] && v[SHORT] == base[SHORT] && v[S] != base[S];
  }
  printf("another witness and other masks with the same chi: the two rounds, h and g2 repeat in %d of %d\n", same, n), expect(same == n);
}

// The shifts that must reach all of F: rank over GF(2) of the moves of one word.
void test_ranks() {
  fix_challenges();
  int ring = f.data_cells(), zn = f.mask_places();
  for (int j : {0, 7, 15}) {
    std::vector<F> moves;
    for (int i = 0; i < 256; i++) moves.push_back(view(witness(0), false, [&](Prover& p) { flip_symbol(p, ring, i % 4, zn + i / 4, j); })[S][j] + base[S][j]);
    int all = rank(moves), few = rank({moves.begin(), moves.begin() + 64});
    printf("s_%d under the ring rows at 64 places: rank %d; at 16 places: %d\n", j, all, few), expect(all == 128);
  }
  std::vector<F> moves;
  for (int i = 0; i < 256; i++) moves.push_back(view(witness(0), false, [&](Prover& p) { flip_symbol(p, i / 128, i / 16 % 8, zn - 1, i % 16); })[E2][0] + base[E2][0]);
  int all = rank(moves), few = rank({moves.begin(), moves.begin() + 64});
  printf("e2 under 16 rows at place 31: rank %d; under 4 rows: %d\n", all, few), expect(all == 128);
}

// The reference verifier on the challenges of the first run.
struct ReplayChannel : ValueChannel {
  const std::vector<Answer>& answers;
  const u8* first;
  size_t round = 0;
  ReplayChannel(const Circuit& c, const u8* record, const std::vector<Answer>& a, const u8* first) : ValueChannel(c, record), answers(a), first(first) {}
  Step<F> step(int bytes, int lag) {
    Step<F> y = ValueChannel::step(bytes, lag);
    return y.answer = lanes(answers[round++].lane, 25), y;
  }
  Vec<F> seed(int j) {
    Digest mine = after_roots;
    memcpy(after_roots.data(), first + 8 * f.head_words(), 32);
    Vec<F> s = ValueChannel::seed(j);
    return after_roots = mine, s;
  }
};
// A prover that knows beta needs no witness: it runs on the zero table and patches one cross term.
void test_patched() {
  fix_challenges();
  std::vector<u64> none(size);
  F beta = answers[f.rounds() - 10].challenge(0);
  prover.careless = true;
  prover.stage_done = [&](const char* stage) {
    for (int i = 0; i < 4 + f.extra_words && stage == std::string("load"); i++) memcpy(&prover.block[(i < 4 ? MESSAGE + 1 + i : KEY + i - 4) * prover.stride], &honest[8 * i], 8);
  };
  for (int patched = 0; patched < 2; patched++) {
    prover.patch = patched ? &beta : nullptr;
    view(none.data(), true);
    ReplayChannel channel(circuit, record.data(), answers, honest.data());
    Verifier<ReplayChannel>(circuit, channel).run();
    printf("the zero table on fixed challenges, %s: %s\n", patched ? "patched" : "not patched", channel.failed.empty() ? "accepted" : "refused");
    expect(channel.failed.empty() == bool(patched));
  }
  prover.stage_done = nullptr;
}
