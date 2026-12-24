// test_checks.h: members of Bench in test.cpp. Each record here fails one check alone, and passes once that check is left out.
// A program is also a list of constraints on lanes that a batch prover fills. Changing how the lanes are filled plays that prover.

// The verifier's run with hints that the prover shifts. It keeps the hints and the value of the last check.
struct ShiftedHints : ValueChannel {
  Vec<F> shift, hints;
  F last;
  ShiftedHints(const Circuit& c, const u8* record, Vec<F> shift = {}) : ValueChannel(c, record), shift(shift) { Verifier<ShiftedHints>(c, *this).run(); }
  Vec<F> decompose(const F& t, const Vec<F>& basis, const Map& symbol) {
    Vec<F> c = ValueChannel::decompose(t, basis, symbol);
    hints.push_back(F(c[0].lo, c[1].lo) + at(shift, hints.size()));
    return {F(hints.back().lo), F(hints.back().hi)};
  }
  void check(const F& t, const char* name) { last = name == std::string("columns") ? t : last, ValueChannel::check(t, name); }
};
static std::string names(const Vec<std::string>& failed) {
  std::set<std::string> all;
  for (auto& s : failed) all.insert(s.substr(0, s.find(" (")));
  std::string text;
  for (auto& s : all) text += (text.empty() ? "" : ", ") + s;
  return text;
}
// Flips those of 128 bits whose changes together cancel the value of the last check. False if the bits do not span the field.
bool cancel(const std::function<void(int)>& flip, const Vec<F>& shift) {
  auto last = [&] { return ShiftedHints(circuit, record.data(), shift).last; };
  F error = last();
  LinearMap solve;
  if (!LinearMap::of([&](int i) { flip(i); F x = last(); return flip(i), x + error; }).invert(solve)) return false;
  for (int i = 0; i < 128; i++)
    if (solve(error).test(i)) flip(i);
  return true;
}
Checker without(const char* name) {
  Trace trace;
  TermChannel channel(circuit, trace);
  channel.skip = name;
  Verifier<TermChannel>(circuit, channel).run();
  std::string path = program_path + ".without";
  Compiler(trace, 5).program.write(path);
  Checker c(path);
  return remove(path.c_str()), c;
}
// The rows of the program that fail on the present record.
int failing_rows(Checker c) {
  auto fixed = std::move(c.program.fixed);
  c.program.fixed.clear(), std::erase_if(c.program.ops, [](auto& o) { return o.type == LaneOp::COMPARE; });
  c.accepts(record.data(), f.record_bytes());
  auto lane = [&](u32 l) { return l == NO_LANE ? 0 : c.lanes[l]; };
  int n = 0;
  for (auto& r : fixed) n += ((lane(r.lane[0]) ^ lane(r.lane[1]) ^ lane(r.lane[4])) != r.value.lo) + ((lane(r.lane[2]) ^ lane(r.lane[3]) ^ lane(r.lane[5])) != r.value.hi);
  for (u32 z : c.program.zero) n += !c.values[z].zero();
  return n;
}
void forge_to_columns() {  // a false table whose record fails only the last check
  std::vector<u64> w(witness(0), witness(0) + size);
  w[f.words + OUT - WIRES] ^= 1, prover.careless = true, force(true), prove(w.data()), reset();
  expect(names(reference_check(circuit, record.data())) == "columns");
}
void report(const char* name, const Vec<std::string>& failed, const char* expected, const std::string& program = "") {
  printf("%-58s refused at %s%s\n", name, names(failed).c_str(), program.c_str()), expect(names(failed) == expected);
}
std::string verdicts(bool with, bool left_out) {
  expect(!with && left_out);
  return std::string("; program: ") + (with ? "accepted" : "refused") + ", without that check " + (left_out ? "accepted" : "refused");
}

void test_checks() {
  long n = f.record_bytes(), openings = n - long(f.queries) * f.query_bytes();
  int ground = std::exchange(circuit.format.point_grind, 0);
  prove(witness(0)), circuit.format.point_grind = ground;
  report("points drawn with no grinding", reference_check(circuit, record.data()), "grinding", checker ? verdicts(accepted(), without("grinding").accepts(record.data(), n)) : "");

  forge_to_columns();
  Vec<F> shift(8);
  expect(cancel([&](int i) { shift[i / 16].lo ^= 1ull << i % 16; }, shift));
  ShiftedHints run(circuit, record.data(), shift);
  auto with_hints = [&](Checker c) {
    int i = 0;
    for (Wire& w : c.program.wires)
      if (w.type == Wire::HINT && w.op == Wire::DECOMPOSE) {
        w.type = Wire::VIEW, c.program.ops.push_back({LaneOp::XOR, w.lane[0], NO_LANE, NO_LANE, run.hints[i].lo});
        c.program.ops.push_back({LaneOp::XOR, w.lane[2], NO_LANE, NO_LANE, run.hints[i++].hi});
      }
    return c.accepts(record.data(), n);
  };
  report("false table, eight hints moved to meet the last check", run.failed, "decomposition", checker ? verdicts(with_hints(*checker), with_hints(without("decomposition"))) : "");

  std::vector<u64> committed;  // the lanes of the program on the columns as committed
  if (checker) accepted(), committed = checker->lanes;
  for (int t = 0; t < 100; t++)  // a word of the first call in column 0, and one in column 1
    if (cancel([&](int i) { record[openings + i / 64 * f.query_bytes() + 8 * (f.salt_words() + (i < 64 ? t % 10 : (t + t / 10) % 10)) + i % 64 / 8] ^= 1 << i % 8; }, {})) break;
  report("false table, two columns changed to meet the last check", reference_check(circuit, record.data()), "roots",
         checker ? verdicts(accepted(), failing_rows(*checker) == 4) : "");
  if (checker) {  // the committed digests are put back above the changed columns, at each link of the paths in turn
    int path = f.column_calls() + f.levels(), first = checker->program.calls - f.queries * path;
    printf("  with the committed digests put back at one link of the paths, failing rows:");
    for (int link = 0; link < path; link++) {
      Checker c = *checker;
      for (LaneOp& o : c.program.ops)
        for (int q = 0; q < 2 && o.type == LaneOp::XOR && o.a != NO_LANE; q++)
          if (o.a % 2 && o.a / 50 == u32(first + q * path + link)) o.c = committed[o.a], o.a = NO_LANE;
      int rows = failing_rows(c);
      printf(" %d", rows), expect(rows > 0 && !c.accepts(record.data(), n));
    }
    puts("");
    prove(witness(0));  // the last rounds run on public data, so any nonce with its ground bits zero serves
    Checker c = *checker;
    auto read = std::find_if(c.program.ops.rbegin(), c.program.ops.rend(), [](auto& o) { return o.type == LaneOp::READ && o.c == Format::NONCE_BYTES; });
    c.program.ops.insert(read.base(), {LaneOp::XOR, read->d, read->d, NO_LANE, 1ull << 40});
    int least = 1 << 30;
    for (u32 nonce = 0; nonce < 1 << 12 && least > 1; nonce++) memcpy(&record[openings - Format::NONCE_BYTES], &nonce, Format::NONCE_BYTES), least = std::min(least, failing_rows(c));
    printf("another number in the tag of the last step, with a new nonce: failing rows %d\n", least), expect(least == 1);
  }

  if (checker) {  // eight records at once, some of them with a flipped bit
    EightChecker eight(checker->program);
    prove(witness(0));
    int differ = 0, groups = 500;
    for (int g = 0; g < groups; g++) {
      std::vector<u8> copy[8];
      const u8* group[8];
      int expected = 0;
      for (int i = 0; i < 8; i++) {
        copy[i] = record, group[i] = copy[i].data();
        if (random() % 2) copy[i][random() % (random() % 2 ? n : openings)] ^= 1 << random() % 8;
        expected |= checker->accepts(group[i], n) << i;
      }
      differ += eight.accepts(group) != expected;
    }
    printf("groups of eight records on which the two interpreters differ: %d of %d\n", differ, groups), expect(!differ);
  }

  fix_challenges();  // challenges that the verifier must refuse
  int eq_round = 2 + f.first_steps(), zeta_round = f.rounds() - 7;
  for (auto [round, value, name] : {std::tuple(eq_round, F(), "a coordinate of r is 0 or 1"), {eq_round, F(1), "a coordinate of r is 0 or 1"}, {zeta_round, THETA, "zeta lies in K"}}) {
    std::vector<Answer> changed = answers;
    changed[round].lane[4] = value.lo, changed[round].lane[5] = value.hi;
    ReplayChannel channel(circuit, record.data(), changed, honest.data());
    Verifier<ReplayChannel>(circuit, channel).run();
    bool named = names(channel.failed).find(name) != std::string::npos;
    printf("on fixed challenges, with one set so that %s: %s\n", name, named ? "refused for it" : "not noticed"), expect(named);
  }
}
