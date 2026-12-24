// Tests (no argument) and timings ("time") for scalar folds on the demonstration payment.
// The key's seed, the wallet's seed and the "fresh" bytes are fixed test values.
#include <algorithm>
#include <chrono>
#include "blake3.h"
#include "scheme.h"
static double now() { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static double median(std::vector<double> v) { std::sort(v.begin(), v.end()); return v[v.size() / 2]; }
static void recompute(Statement& st, Witness& w) {
  Word8 cur{};
  for (int j = 0; j < CALLS; j++) {
    if (j && chained(j - 1)) memcpy(w.m[j] + 8 * w.dir[j], cur.data(), 32);
    cur = hash_call(w.m[j], j); if (pub_index(j) >= 0) st.pub[pub_index(j)] = cur;
  }
}
static void samplers() {  // both paths of the Gaussian sampler against the exact weights
  u8 k[32] = {5}; Stream g(k, 0);
  for (double margin : {0x1p-40, 2.0}) for (int par = 0; par < 2; par++) {
    coin_margin = margin; Gauss d(50, 2); int n = margin > 1 ? 20000 : 2000000, cells = 0; std::vector<int> c(201, 0); double total = 0, chi = 0;
    for (int i = 0; i < n; i++) c[100 + d(g, par)]++;
    for (int x = -100 + par; x <= 100; x += 2) total += exp(-x * x / 100.);
    for (int x = -100 + par; x <= 100; x += 2) { double m = n * exp(-x * x / 100.) / total; if (m > 10) chi += (c[100 + x] - m) * (c[100 + x] - m) / m, cells++; }
    printf("sampler, %s path, parity %d: chi-square %.0f on %d cells\n", margin > 1 ? "integer" : "usual", par, chi, cells);
  }
  coin_margin = 0x1p-40;
}
static void norms_of_U() {  // largest column and row sums of |U|
  Buf<int16_t> w(DATA), pb(P_ALL), x(TESTS); std::vector<int> row(TESTS, 0); int col = 0, dir = 0;
  for (int i = 0; i < DATA; i++) { w[i] = 1; Linear<int16_t>(w.p, pb.p, x.p, nullptr); w[i] = 0;
    int s = 0; for (int t = 0; t < TESTS; t++) s += abs(x[t]) / 2, row[t] += abs(x[t]) / 2; if (i != DIR) col = std::max(col, s); else dir = s; }
  printf("U: %d entries of size 1 in the direction's column, other column sums at most %d, row sums at most %d\n", dir, col, *std::max_element(row.begin(), row.end()));
}

int main(int argc, char**) {
  Shape s{}; s.read(fopen("shape.txt", "r")); u8 crs[32] = {1}, seed[32] = {2}, fresh[64] = {3}; Stream g(seed, 9);
  auto Pt = std::make_unique<Folds>(s, crs); Folds& p = *Pt; Statement st; Witness w;
  use_machine = false;
  if (argc > 1) {
    std::vector<double> per, b, c; double total = 0, attempts = 0, grinds = 0; int n = 201;
    for (int i = 0; i < n; i++) {
      sample_payment(g, st, w); fresh[0] = i; double t0 = now(); auto pf = p.prove(st, w, seed, fresh); double t1 = now();
      Format::Digest d; Folds::Challenge ch; p.derive(st, pf.digest, d, ch); double t2 = now();
      if (p.check(st, d, ch, pf.body)) abort();
      c.push_back(now() - t2); b.push_back(t2 - t1); total += t1 - t0; attempts += pf.attempts; grinds += pf.grinds;
    }
    printf("wallet mean %.0f ms (%.2f attempts, %.2f challenges drawn); challenge %.3f ms; check %.1f ms\n", total / n, attempts / n, grinds / n, median(b), median(c));
    return 0;
  }
  samplers(); norms_of_U();
  sample_payment(g, st, w); auto pf = p.prove(st, w, seed, fresh);
  printf("honest %d; digest %zu bytes; upload %zu bytes: commitments %zu, scalar folds %zu, ring fold %zu, hints %zu\n", p.verify(st, pf.digest, pf.body), pf.digest.size(),
         pf.body.size(), pf.part[0], pf.part[1] - pf.part[0], pf.part[2] - pf.part[1], pf.part[3] - pf.part[2]);
  printf("same inputs give the same proof %d", p.prove(st, w, seed, fresh).body == pf.body);
  fresh[1] = 1; printf("; other fresh bytes give another digest %d\n", p.prove(st, w, seed, fresh).digest != pf.digest);
  { use_machine = true; auto q = p.prove(st, w, seed, fresh);
    printf("keyed to this machine: honest %d, same digest twice %d", p.verify(st, q.digest, q.body), machine_digest() == machine && p.prove(st, w, seed, fresh).body == q.body);
    machine[0] ^= 1; printf(", another machine gives another digest %d\n", p.prove(st, w, seed, fresh).digest != q.digest); use_machine = false; }
  int acc = 0, n = 100;
  for (int i = 0; i < n; i++) { Bytes b = pf.body; b[i < 8 ? 5 * i : i * (b.size() - 1) / (n - 1)] ^= 1 << i % 8; acc += !p.verify(st, pf.digest, b); }
  printf("bodies with one bit changed: %d of %d accepted\n", acc, n);
  Bytes d = pf.digest; d[7] ^= 4; Statement s2 = st; s2.pub[1][0] ^= 1;
  printf("other digest %d, other statement %d\n", p.verify(st, d, pf.body), p.verify(s2, pf.digest, pf.body));
  Bytes b = pf.body; b.push_back(0); printf("one byte more %d", p.verify(st, pf.digest, b)); b.resize(b.size() - 2); printf(", one byte less %d\n", p.verify(st, pf.digest, b));
  typedef std::vector<Column> Cols; enum { M0 = 1, C0 = 2, N0 = 32, A0 = 128 };
  auto cheat = [&](const char* name, const Statement& s, const Witness& x, int check, Folds::Cheat f = {}) {  // the verdict, then that without one check
    for (int o : {0, check}) { off = o; auto q = p.prove(s, x, seed, fresh, f); int v = p.verify(s, q.digest, q.body); if (o) printf(", %d;", v); else printf(" %s %d", name, v); }
    off = 0;
  };
  auto flip = [](int j, int cell) { return [=](Cols& c) { c[j].cell[cell] ^= 1; }; };
  auto set = [](int j, int slot, i64 v) { return [=](Cols& c) { c[j].slot[slot] = v; }; };
  printf("false witnesses (3: an equation fails), then with that equation removed:");
  cheat("product", st, w, M0, {flip(73, DATA - 1)});
  cheat("carry", st, w, OFF_ROWS, {flip(9, REST + 33)});
  cheat("carry written as 2", st, w, M0, {[](Cols& c) { for (auto& x : c) if (x.cell[REST + 164]) { x.cell[REST + 164] = 0; x.cell[REST + 163] += 2; return; } abort(); }});
  cheat("port", st, w, M0, {flip(72, PORT)});
  cheat("output", s2, w, M0);
  Witness key = w, rho = w, cut = w, cut2 = w; Statement skey = st, srho = st, scut = st, scut2 = st;
  key.m[1][2] ^= 1; recompute(skey, key); rho.m[38][9] ^= 1; recompute(srho, rho);
  cut.m[35][8 * w.dir[35]] ^= 1; scut.pub[1] = hash_call(cut.m[35], 35);
  cut2.m[34][8 * w.dir[34]] ^= 1; memcpy(cut2.m[35] + 8 * w.dir[35], hash_call(cut2.m[34], 34).data(), 32); scut2.pub[1] = hash_call(cut2.m[35], 35);
  cheat("other key", skey, key, M0); cheat("other rho", srho, rho, M0);
  { Witness x = w; Statement s = st; x.m[1][12] = 1; recompute(s, x); cheat("nonzero half", s, x, M0); }
  { Witness x = w; Statement s = st; x.dir[3] = 1; recompute(s, x); cheat("direction", s, x, M0); }
  cheat("broken chain", scut, cut, N0); cheat("broken at an odd call", scut2, cut2, N0 << 1);
  printf("\nthe same, with slots that make M_0 vanish:");
  for (int r = 0; r < 2; r++) cheat(r ? "output, u^2" : "output, u^1", s2, w, A0 << r, {{}, [=](Cols& c) { c[35].slot[S_U + r * K + 35] = LCM / digit(35, r) * main_tests(c[35], c[35]); }});
  cheat("broken chain, even port", scut, cut, C0, {flip(34, PORT), set(34, S_G + 34, 0)});
  cheat("odd port", scut, cut, C0 << 1, {flip(35, PORT), set(35, S_G + K + 35, 0)});
  cheat("other key", skey, key, C0 << 2, {{}, [](Cols& c) { c[0].slot[S_G + 2 * K + 1] = c[1].slot[S_G + 2 * K] = 256; }});
  cheat("other rho", srho, rho, C0 << 3, {{}, [](Cols& c) { c[36].slot[S_G + 3 * K + 38] = c[38].slot[S_G + 3 * K + 36] = 256; }});
  printf("\na wrong cross term with the mask:");
  cheat("first field", st, w, OFF_FIELD, {{}, {}, {}, 0}); cheat("second field", st, w, OFF_FIELD << 1, {{}, {}, {}, 4});
  printf("\nlong responses (4: a norm bound fails), then with that bound removed:");
  auto scalar = [](int at, int bits) { return [=](Folds::Response& y) { y.z[FOLDS - 1][at * N] += 1LL << bits; }; };
  auto ring = [](int at, int bits) { return [=](Folds::Response& y) { y.ring[at * P] += 1LL << bits; }; };
  cheat("scalar fold", st, w, OFF_NORM, {{}, {}, scalar(0, 35)}); cheat("its last entries", st, w, OFF_NORM, {{}, {}, scalar(HH, 35)}); cheat("its encryption entry", st, w, OFF_NORM << 1, {{}, {}, scalar(HH + 3, 42)});
  cheat("ring fold", st, w, OFF_NORM << 2, {{}, {}, ring(0, 30)}); cheat("its last entries", st, w, OFF_NORM << 2, {{}, {}, ring(HH, 30)}); cheat("its encryption entry", st, w, OFF_NORM << 3, {{}, {}, ring(HH + 3, 37)});
  auto S = p.plant(g); pf = p.prove(st, w, seed, fresh);
  printf("\nplanted row: honest %d, columns decrypted %d of %d\n", p.verify(st, pf.digest, pf.body), p.decrypts(*S, pf.x1, w), K);
}
