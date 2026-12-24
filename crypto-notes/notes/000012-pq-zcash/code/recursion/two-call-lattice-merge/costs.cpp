// Sizes (stdout) and times (stderr) of the merge and its variants.
#include <chrono>

#include "sample.h"

// The best and the median of many runs, in milliseconds
static double timed(const char* what, const std::function<void()>& work) {
  std::vector<double> t;
  for (double total = 0; total < 1500 || t.size() < 20; total += t.back()) {
    auto start = std::chrono::steady_clock::now();
    work();
    t.push_back(std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count());
  }
  std::sort(t.begin(), t.end());
  fprintf(stderr, "  %-58s best %7.3f ms, median %7.3f ms\n", what, t[0], t[t.size() / 2]);
  return t[0];
}

template <class T>
size_t coded(const Elems<T>& x) {
  Bytes out;
  put_small(out, x);
  return out.size();
}

// Eight blocks for each 1,024 bytes of the padded message, and five for the last digest
static size_t blocks(size_t bytes) { return 8 * (bytes / 1024 + 1) + 5; }

static void need(bool good) {
  if (!good) puts("FAILED"), exit(1);
}

struct Job {  // a merge, ready to be timed
  const Table& table;
  int id;
  std::vector<Input> inputs;
  std::vector<const Matrix*> witnesses;
  Step step;
  Job(const Table& table, int id, const std::vector<const Held*>& held)
      : table(table), id(id), step(merge(table, id, held)) {
    need(!step.refusal && decide(table, step.out.input, step.out.witness));
    for (const Held* h : held) inputs.push_back(h->input), witnesses.push_back(&h->witness);
  }
  void prove(bool check) const {
    Pieces pieces;
    need(split(table, table.ids[id], inputs, witnesses, check, pieces));
    fold(table, id, inputs, step.encoded, pieces);
  }
  void check() const {  // from the bytes of the inputs and the record to the bytes of the output
    Input out;
    need(!verify(table, step.encoded, step.merged.record, out.instance));
    encode(table, out);
  }
};

// Two inputs on the given side, each the output of 'depth' levels of merges
static std::vector<Held> children(const NarrowTable& table, Random& random, Side side, int depth) {
  std::vector<Held> pair = {gaussian_leaf(table, random, 33.5), gaussian_leaf(table, random, 33.5)};
  for (int level = 1; level <= depth; level++) {
    int id = table.merge(level, (depth - level) % 2 ? opposite(side) : side);
    pair = {merge(table, id, {&pair[0], &pair[1]}).out, merge(table, id, {&pair[1], &pair[0]}).out};
  }
  return pair;
}

static void narrow(int rows, int columns, int rank, bool times) {
  NarrowTable table(rows, columns, rank, 5);
  table.seal();
  Random random{3};
  printf("Narrow merge, %d x %d, N = 2^%.2f, rank %d\n", rows, columns, std::log2(table.coefficients()), rank);
  std::vector<Held> pair = children(table, random, ROW, 4);
  Job job(table, table.merge(5, COLUMN), {&pair[0], &pair[1]});
  size_t record = job.step.merged.record.size(), commitment = 5 * D * rank,
         witness = coded(job.step.out.witness);
  size_t instance = encode(table, job.step.out.input).size(), second = record - 6 - 2 * commitment;
  size_t first = first_message(table.ids[job.id], job.step.encoded).size() + 2 * commitment + 4;
  printf("  typical coefficient %.1f; commitment %zu, record %zu, witness %zu, claim %zu bytes\n",
         typical(job.step.out.witness), commitment, record, witness, coded(job.step.out.input.instance.claim));
  printf("  witness with its instance %zu bytes; record and commitment are %.1f%% of the witness\n",
         witness + instance, 100.0 * (record + commitment) / witness);
  printf("  m_1 %zu and m_2 %zu bytes; the v_ij have %d coefficients in %zu bits\n", first, second,
         4 * rows * D, 8 * (second - 4));
  printf("  h compresses %zu blocks of 128 bytes; the rounds took %d and %d tries\n",
         blocks(first) + blocks(second), job.step.merged.tries[0], job.step.merged.tries[1]);
  if (rows != columns) {
    pair = children(table, random, COLUMN, 4);
    printf("  record on the row side %zu bytes\n",
           Job(table, table.merge(5, ROW), {&pair[0], &pair[1]}).step.merged.record.size());
  }
  if (!times) return;

  fprintf(stderr, "N = 2^%.0f\n", std::log2(table.coefficients()));
  timed("merge alone, with the encoding of the record", [&] { job.prove(false); });
  timed("checking two inputs and merging them", [&] { job.prove(true); });
  Bytes stored[2];
  for (int i = 0; i < 2; i++) put_small(stored[i], pair[i].witness);
  timed("the same, from bytes to bytes", [&] {
    std::vector<Input> inputs(2);
    Matrix m[2];
    for (int i = 0; i < 2; i++) {
      Reader in(stored[i]);
      m[i] = get_small<i32>(in, rows * columns, 32);
      need(in.done() && decode(table, COLUMN, job.step.encoded[i], inputs[i]));
    }
    Pieces pieces;
    need(split(table, table.ids[job.id], inputs, {&m[0], &m[1]}, true, pieces));
    Merged merged = fold(table, job.id, inputs, job.step.encoded, pieces);
    Bytes out = encode(table, {std::move(merged.instance), {}});
    out.reserve(witness + instance + 4096);
    put_small(out, merged.witness);
  });
  timed("verifying a merge, from bytes to bytes", [&] { job.check(); });
  std::vector<Held> leaves;
  for (int i = 0; i < 32; i++) leaves.push_back(gaussian_leaf(table, random, 33.5));
  timed("checking a decoded leaf", [&] { need(decide(table, leaves[0].input, leaves[0].witness)); });
  Bytes leaf_bytes;
  put_small(leaf_bytes, leaves[0].witness);
  timed("decoding and checking a leaf", [&] {
    Reader in(leaf_bytes);
    need(decide(table, leaves[0].input, get_small<i32>(in, rows * columns, 32)));
  });
  std::vector<Input> inputs;
  std::vector<const Matrix*> witnesses;
  for (const Held& h : leaves) inputs.push_back(h.input), witnesses.push_back(&h.witness);
  double batch = timed("checking 32 decoded leaves in a batch",
                       [&] { need(decide_batch(table, inputs, witnesses, table.seed)); });
  fprintf(stderr, "  %-58s best %7.3f ms\n", "per leaf", batch / 32);
}

static void variants() {
  puts("Variants at N = 2^16");
  fputs("Variants at N = 2^16\n", stderr);
  NarrowTable table(16, 16, 4, 5);
  int fresh = add_field_leaves(table).first, first = fresh + 1;
  table.seal();
  Random random{4};
  std::vector<Held> rows = children(table, random, ROW, 4), columns = children(table, random, COLUMN, 4);
  Job plain(table, table.merge(5, COLUMN), {&rows[0], &rows[1]});
  Job turning(table, table.merge(5, COLUMN, true), {&rows[0], &columns[0]});
  printf("  turning one child adds %zu bytes\n",
         turning.step.merged.record.size() - plain.step.merged.record.size());
  timed("plain merge, prover", [&] { plain.prove(false); });
  timed("plain merge, verifier", [&] { plain.check(); });
  timed("turning merge, prover", [&] { turning.prove(false); });
  timed("turning merge, verifier", [&] { turning.check(); });

  Held bits = leaf(table, 0, matrix(table, [&] { return random.next() & 1; }));
  Job small(table, table.merge(1, COLUMN), {&bits, &bits});
  printf("  two leaves of bits, %zu bytes each as plain bits: record %zu bytes\n",
         (size_t)table.coefficients() / 8, small.step.merged.record.size());

  std::vector<Fp> values;
  Held a = leaf(table, fresh, field_matrix(table, random, values)), b = a;
  printf("  %zu field elements: typical coefficient %.1f, cap %.1f, witness %zu bytes\n", values.size(),
         typical(a.witness), std::sqrt(PASTA_WORST2 / 32.0), coded(a.witness));
  Hat hat = ntt(a.witness);
  Fp point = random.field();
  b.input.late = {open_late(table, COLUMN, hat, point)};
  printf("  a late opening adds %zu bytes\n", encode(table, b.input).size() - encode(table, a.input).size());
  Job without(table, table.merge(1, COLUMN), {&a, &a}), with(table, table.merge(1, COLUMN), {&a, &b});
  printf("  first merge of two such leaves: record %zu bytes with two digits, %zu with three\n",
         without.step.merged.record.size(), Job(table, first, {&a, &a}).step.merged.record.size());
  timed("making a late opening from the transformed witness", [&] { open_late(table, COLUMN, hat, point); });
  timed("verifier, field leaves without an opening", [&] { without.check(); });
  timed("verifier, field leaves with one opening", [&] { with.check(); });

  for (auto [arity, rank] : {std::pair{64, 6}, {1024, 7}}) {
    WideTable wide(arity, rank);
    std::vector<Held> leaves;
    for (int i = 0; i < 64; i++) leaves.push_back(gaussian_leaf(wide, random, 33.5));
    std::vector<const Held*> all;
    for (int i = 0; i < arity; i++) all.push_back(&leaves[i % 64]);
    Job vector(wide, wide.wide, all), tensor(wide, wide.tensor, all);
    printf("  wide merge of %d inputs: %.0f bytes per input, %.0f with the tensor test; commitment %d\n", arity,
           (double)vector.step.merged.record.size() / arity, (double)tensor.step.merged.record.size() / arity,
           5 * D * rank);
  }
}

int main() {
  narrow(16, 16, 4, true);
  narrow(32, 32, 5, true);
  narrow(64, 64, 5, true);
  narrow(32, 64, 5, false);
  narrow(48, 48, 5, false);
  narrow(56, 56, 5, false);
  variants();
}
