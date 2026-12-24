// test_front.cpp: the front end alone, with pseudorandom challenges. test_front program records index [offset [unit bits]]
// The end claim is true on an honest table, and false on a table with one bit changed.
#include "files.h"
#include "front.h"
using namespace wrap;
struct Coins : Channel {
  vector<K> sent;
  size_t at = 0;
  u64 s[25] = {};
  K next() { return keccak(s), K(s[0]) << 64 | s[1]; }
  vector<K> expand(int, int n) override {
    vector<K> o(n);
    for (K &x : o) x = next();
    return o;
  }
  vector<K> round(K *m, int n, int mark, int want) override {
    for (int i = 0; i < n; i++) prover ? sent.push_back(m[i]) : void(m[i] = sent[at++]);
    return expand(mark, want);
  }
};
int main(int c, char **a) {
  if (c < 4) return fputs("usage: test_front program records index [offset [unit bits]]\n", stderr), 2;
  keep_memory();
  Program g = read_program(a[1]);
  auto b = read_file(a[2]);
  const u8 *rec = record_at(b, g, c > 4 ? atol(a[4]) : 0, atol(a[3]));
  int units = c > 5 ? atoi(a[5]) : -1;
  Layout L(g, read_exports(a[1]), units < 0 && g.D < 6 ? Options{} : Options{1, 1, -1, g.D > 5, units});
  printf("calls %d of %u, extra lanes %d, constraints %zu, views %zu, left factors", L.N, g.ncall, L.Z, L.constraints(), L.views.size());
  for (int d = 6; d; d--) printf(" %zu/%zu", L.stage[d].left.size(), L.stage[d].right.size());
  for (int o = 0; o < 2; o++) {
    vector<int> n(L.lanes);
    for (auto &x : L.groups[o]) n[x[0]]++;
    printf("\nmaps on %s lanes:", o ? "output" : "row");
    for (int j = 0; j < L.lanes; j++)
      if (n[j]) printf(" %d:%d", j, n[j]);
  }
  Witness w(L);
  printf("\nfalse constraints %d\n", w.m.run(rec));
  w.fill(L);
  Machine pub = L.base;
  vector<u64> sent;
  for (auto &e : L.exports) sent.push_back(w.m.lane[e.lane]);
  printf("public checks %d\n", L.evaluate(pub, (const u64 *)rec, sent.data()));
  for (int paired = 0; paired < 2 - !!L.unit; paired++)
    for (int t = 0; t < 6; t++) {
      size_t i = 0;
      u64 m = 0;
      while (t && !m) i = rand() % (L.dropped.size()), m = u64(1) << rand() % 64 & ~L.dropped[i];
      w.row[i] ^= m;
      Coins p, v;
      p.prover = true, v.prover = false;
      auto run = [&](const Machine &m, const Witness *x, Coins &k) { return L.unit ? front_in_units(L, m, x, k) : front(L, m, x, k, paired); };
      run(w.m, &w, p);
      v.sent = p.sent;
      auto e = run(pub, nullptr, v);
      printf("paired %d, lane %zu changed %d: elements %zu, end claim %s\n", paired, i % L.lanes, t > 0, p.sent.size(),
             e.v == end_value(L, w, e) ? "true" : "false");
      w.row[i] ^= m;
    }
}
