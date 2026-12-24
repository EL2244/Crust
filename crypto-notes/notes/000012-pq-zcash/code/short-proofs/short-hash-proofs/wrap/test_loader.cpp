// test_loader.cpp: on a small program, every exported or forced bit stays tied to the table. A prover who exports a
// false bit, or commits to a false value of a forced bit, is left with a false end claim.
#include "builder.h"
#include "front.h"
using namespace wrap;
struct Coins : Channel {
  vector<K> sent;
  size_t at = 0;
  u64 s[25] = {};
  vector<K> expand(int, int n) override {
    vector<K> o(n);
    for (K &x : o) keccak(s), x = K(s[0]) << 64 | s[1];
    return o;
  }
  vector<K> round(K *m, int n, int mark, int want) override {
    for (int i = 0; i < n; i++) prover ? sent.push_back(m[i]) : void(m[i] = sent[at++]);
    return expand(mark, want);
  }
};
int main() {
  Builder B(40);
  for (u32 c = 0; c < 40; c++) {
    for (u32 i = 0; i < 25; i++)
      if (c == 1 && i < 4)
        B.tie(B.in(c, i), NOL, B.out(0, i), 5);
      else
        B.read(B.in(c, i), c == 2 && i == 7 ? 3 : 8, c == 2 && i == 7 ? u64(9) << 40 : 0);
    B.op(2, c, 0, 0, 0);
    if (c > 2) B.commit(B.view(B.out(c, 4), B.out(c, 5)) * B.view(B.out(c, 0), B.in(c, 7)));
  }
  B.g.rec = B.at, B.g.npub = 0, B.g.D = 1;
  vector<u8> record(B.at);
  for (u8 &b : record) b = rand();
  vector<Export> e = {{B.out(0, 4), 0xff0}, {B.out(0, 0), 0xff}, {B.out(3, 5), ~u64(0)}, {B.in(3, 2), 0xffff}, {B.in(5, 7), ~u64(0)}};
  for (Options o : {Options{16, 32}, Options{1, 1}, Options{1, 1, -1, true}, Options{1, 1, -1, false, 2}}) {
    Layout L(B.g, e, o);
    Witness w(L);
    int bad = w.m.run(record.data()), honest = 0, passed = 0, tried = 0;
    w.fill(L);
    auto holds = [&](int i, u64 bit) {
      vector<u64> sent;
      for (auto &x : e) sent.push_back(w.m.lane[x.lane] ^ (&x == &e[0] + i ? bit : 0));
      Machine pub = L.base;
      if (!L.evaluate(pub, nullptr, sent.data())) return false;
      Witness v = w; // dropped bits take the values that the verifier knows
      for (size_t j = 0; j < v.row.size(); j++)
        if (u32 s = L.slot[j / L.lanes]; s != NOL && j % L.lanes < 25)
          v.row[j] = v.row[j] & ~L.dropped[j] | pub.lane[50 * s + 2 * (j % L.lanes)] & L.dropped[j];
      Coins p, q;
      p.prover = true, q.prover = false;
      auto run = [&](const Witness *x, Coins &c) { return L.unit ? front_in_units(L, pub, x, c) : front(L, pub, x, c, false); };
      run(&v, p), q.sent = p.sent;
      auto end = run(nullptr, q);
      return end.v == end_value(L, v, end);
    };
    honest = !bad && holds(-1, 0);
    for (size_t i = 0; i < e.size(); i++)
      for (u64 m = e[i].mask; m; m &= m - 1, m &= m - 1, m &= m - 1) tried++, passed += holds(i, m & -m);
    // a forced bit that stays in the table: the call is recomputed from the false input, so only the tie can object
    int forced = 0, through = 0;
    for (size_t c = 0; c < L.padded(); c++)
      if (size_t j = c * L.lanes + 7; L.slot[c] == 2)
        for (int b = 24; b < 64; b++)
          if (!(L.dropped[j] >> b & 1)) {
            u64 &x = w.m.lane[B.in(2, 7)];
            x ^= u64(1) << b, w.m.call(2), w.fill(L), forced++, through += holds(-1, 0);
            x ^= u64(1) << b, w.m.call(2), w.fill(L);
          }
    printf("group %d, stage 1 %d, unit %d: honest %d, false exports passed %d of %d, false forced bits passed %d of %d\n", o.group,
           o.first_stage, L.unit, honest, passed, tried, through, forced);
  }
}
