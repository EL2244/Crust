// native cost of a file; node times. gap_files LG2N REPS
#include "driver.h"
#include <unistd.h>
int main(int ac, char** av) {
  size_t n = 1ULL << atoi(av[1]);
  if (n < 8192) return puts("LG2N is at least 13"), 1;
  REPS = atoi(av[2]);
  init();
  rcensus();
  VF b(n);
  for (size_t i = 0; i < n; i++) b[i] = hashF("v", i);
  File f;
  double t = now();
  f.sort(b);
  double t1 = now();
  f.lh = id2f(b2("PQnode-File", f.k.data(), 32 * f.k.size()));
  double t2 = now();
  f.tree();
  double t3 = now();
  printf("n %zu depth %d: sort %.3f list hash %.3f tree %.3f us a value\n", n, f.dep(), (t1 - t) * 1e6 / n,
         (t2 - t1) * 1e6 / n, (t3 - t2) * 1e6 / n);
  {
    VF x(4 * f.lv[0].size()), y; /* the same number of hashes, level by level in batches */
    t = now();
    for (size_t i = 0; i < f.lv[0].size(); i++) f.leaf(i, &x[4 * i]);
    for (;; x.swap(y)) {
      y.resize(x.size() / 4);
      HnN(G_NODE, x.data(), y.size(), y.data());
      if (y.size() == 1) break;
      y.resize((y.size() + 3) & ~3, zemp(0));
    }
    printf("batched %.3f us a value\n", (now() - t) * 1e6 / n);
  }
  {
    static F p[4096], q[4096];
    for (int i = 0; i < 4096; i++) p[i] = b[i], q[i] = b[i + 4096];
    t = now();
    for (int r = 0; r < 2000; r++) vmul(p, p, q, 256);
    printf("vmul %.2f ns\n", (now() - t) * 1e9 / 2000 / 256);
  }
  try {
    Led L;
    L.extra.assign(b.begin(), b.begin() + 3600);
    blk(L, {});
    f.lf = f.lh;
    f.lh = Hn(G_LEAF, {f.lf, L.root(0)});
    auto g = std::make_shared<File>(f);
    for (int j = 0; j < 104; j++) L.fl.push_back(g), L.Tj.push_back(filed(L.T(j - 1), j, f.rt, f.lh));
    F mk = F1;
    for (int w = 0; w < 2; w++) {
      TWO_ = w;
      Fr _;
      ext("w", L, b[5], mk, 0, 6);
      MODEC = 1;
      synced("s", L, b[5], mk, 0, 6);
      MODEC = 0;
    }
    TWO_ = 0;
    REPS = 1;
    for (int c = 0; c < 2; c++) {
      Fr _;
      MODEC = c;
      int k = NODES;
      t = now();
      synced(0, L, b[5], mk, 0, 103);
      printf("103 indices, mode %c: %d nodes %.2f s\n", "WC"[c], NODES - k, now() - t);
    }
  } catch (Err& e) { printf("FAILED %s\n", e.e), fflush(0), _exit(1); }
  table();
  printf("retried %d\n", NRT);
  fflush(stdout);
  _exit(0);
}
