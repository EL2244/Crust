// stream_test: streamed record = in-memory record, all n < 3,200 and edges
#include "tree.h"
int main() {
  long bad = 0, c = 0;
  u64 P[4] = {1, 2, 3, 4};
  vector<long> N;
  for (long n = 0; n < 3200; n++) N.push_back(n);
  for (long e : {6144, 9216, 12288, 49152, 196608})
    for (int d = -4; d < 5; d++) N.push_back(e + d);
  for (long n : N) {
    EpochFile *z = new EpochFile{{1, 2, 3, 4}};
    z->keep = 0;
    z->build(n, [&](long i, int m, u64 *b) {
      for (int j = 0; j < 4 * m; j++) b[j] = (4 * i + j + 1) * 0x9e3779b97f4a7c15;
    });
    auto *F = new Front{P, dep(n / 3 + 1) - 1};
    for (long i = 1; i <= n; i++) F->put(z->key + 4 * i);
    F->end();
    bad += !!memcmp(&F->cap[0], z->R, 128);
    c++;
    delete F;
    z->drop();
    delete z;
  }
  printf("differ %ld of %ld\n", bad, c);
  return !!bad;
}
