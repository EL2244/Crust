// Runs the prototype's evidence builder on one epoch of CHUNKS chunks with SIZE values each, proving every step.
// It prints the steps by kind, verifies the TREE and looks values up in it. Times go to standard error.
// Usage: builder_run CHUNKS SIZE
#include "driver.h"
#include <unistd.h>

struct Kind {
  const char *name;
  int steps = 0;
  double witness = 0, proof = 0;  // seconds outside and inside the step's prover
};

int main(int argc, char **argv) {
  if (argc != 3 || atoi(argv[1]) < 1 || atoi(argv[2]) < 1 || atoi(argv[2]) > CHUNK)
    return fputs("usage: builder_run CHUNKS SIZE, with SIZE up to 3712\n", stderr), 2;
  int chunks = atoi(argv[1]), size = atoi(argv[2]);
  init();
  std::vector<Chunk> list(chunks);
  for (int i = 0; i < chunks; i++) {
    for (int k = 0; k < size; k++) list[i].rt.push_back(hashF("value", (u64)i << 20 | k));
    list[i].lh = hashF("list", i);
  }
  static Kind kinds[] = {{"Ingest"}, {"Route"}, {"Route without a split"}, {"RouteStore"},
                         {"RouteStore without a split"}, {"TJoin"}};
  static double last;
  auto *net = new SNet;
  net->pv = [](Sw &p, SPx a, SPx b) {
    bool route = p.id == S_ROUTE || p.id == S_STORE, split = route && wv<WRoute>(p).sp == F1;
    Kind &k = kinds[p.id == S_INGEST ? 0 : p.id == S_TJOIN ? 5 : (p.id == S_ROUTE ? 1 : 3) + !split];
    double start = now();
    SPx out = spv("builder", p, a, b);
    k.steps++, k.witness += start - last, k.proof += now() - start;
    last = now();
    return out;
  };
  net->bk = hashF("closing block", 0);
  bool bad = true;
  try {
    double start = last = now();
    net->build(0, F0, hashF("offset", 0), list);
    double total = now() - start;
    int steps = 0;
    printf("%d chunks of %d values, %d in all:", chunks, size, chunks * size);
    fprintf(stderr, "%d chunks of %d values\n", chunks, size);
    for (auto &k : kinds) {
      steps += k.steps;
      printf(" %s %d,", k.name, k.steps);
      if (k.steps)
        fprintf(stderr, "  %-27s %3d steps, mean ms: witness %5.1f, proof %5.1f, both %5.1f\n", k.name, k.steps,
                k.witness * 1e3 / k.steps, k.proof * 1e3 / k.steps, (k.witness + k.proof) * 1e3 / k.steps);
    }
    printf(" steps %d, buckets %zu\n", steps, net->bq.size());
    fprintf(stderr, "  %d steps in %.2f s, %.1f ms per step\n", steps, total, total * 1e3 / steps);

    const char *verdict = Decide(*net->top.o);
    printf("  the TREE %s\n", verdict ? verdict : "verifies");
    // A recorded value is a root of the bucket at its classes, and another value is not.
    int wrong = 0, tries = 1000;
    for (int i = 0; i < 2 * tries; i++) {
      bool member = i < tries;
      F y = member ? list[i % chunks].rt[i % size] : hashF("absent", i), v = F0;
      static WPath path;
      int b = net->find(y, path, PD1);
      if (b >= 0)
        for (int j = 4095; j >= 0; j--) v = v * y + net->bq[b][j];
      wrong += b < 0 || (v == F0) != member;
    }
    printf("  %d recorded and %d other values looked up, %d wrong\n", tries, tries, wrong);
    bad = verdict || wrong;
  } catch (Err &e) {
    printf("FAILED %s\n", e.e);
  }
  fflush(0);
  _exit(bad);
}
