// Tests (no argument) and timings ("time") for the lane scheme on the demonstration payment.
// The key's seed, the wallet's seed and the "fresh" bytes are fixed test values.
#include <algorithm>
#include <chrono>
#include "blake3.h"
#include "scheme.h"
static double now() { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static double median(std::vector<double> v) { std::sort(v.begin(), v.end()); return v[v.size() / 2]; }

static void recompute(Statement& st, Witness& w) {  // follows the chains again after a change to the witness
  Word8 cur{};
  for (int j = 0; j < CALLS; j++) {
    if (j && chained(j - 1)) memcpy(w.m[j] + 8 * w.dir[j], cur.data(), 32);
    cur = hash_call(w.m[j], j); if (pub_index(j) >= 0) st.pub[pub_index(j)] = cur;
  }
}

template <int L> static void run(const Shape& s, int bits, bool timing) {
  u8 crs[32] = {1}, seed[32] = {2}, fresh[64] = {3}; Stream g(seed, 9);
  auto P = std::make_unique<Lanes<L>>(s, crs, bits, 10, 10); auto& p = *P; Statement st; Witness w;
  use_machine = false;
  printf("== l %d, digest of %d bits, %d bytes on chain\n", L, bits, p.fmt->sent());
  if (timing) {
    std::vector<double> a, b, c, d, e; double grinds = 0, attempts = 0, tries = 0; int N = 101;
    for (int i = 0; i < N; i++) {
      sample_payment(g, st, w); fresh[0] = i; double t0 = now();
      auto pf = p.prove(st, w, fill_table(w), seed, fresh); double t1 = now();
      Format::Digest dg; typename Lanes<L>::Challenge ch; p.derive(st, pf.digest, dg, ch); double t2 = now();
      if (p.check(st, dg, ch, pf.body)) abort();
      double t3 = now(); Sponge h(12); u64 n = p.fmt->grind(h.absorb(fresh, 64).finish(1), p.fmt->oracle_prefix(st), 0); double t4 = now();
      a.push_back(t1 - t0); b.push_back(t2 - t1); c.push_back(t3 - t2); d.push_back((t4 - t3) * 1e6 / (n + 1));
      grinds += pf.grinds; attempts += pf.attempts; tries += pf.tries; e.push_back(t1 - t0 - pf.tries * d.back() * 1e-6);
    }
    double mean = 0, expected = 1.13 * (1 << 22) * median(d) * 1e-6; for (double x : a) mean += x / N;
    printf("wallet mean %.0f ms: median without grinding %.0f ms, %.1f ns per nonce, so %.0f ms for the expected grind; %.2f million nonces, %.2f attempts, %.2f challenges drawn\n"
           "challenge %.3f ms; check %.1f ms\n", mean, median(e), median(d), expected, tries / N / 1e6, attempts / N, grinds / N, median(b), median(c));
    return;
  }
  sample_payment(g, st, w); int same = 0;
  for (int j = 0; j < CALLS; j++) {
    blake3_hasher h; u32 o[8]; blake3_hasher_init(&h); blake3_hasher_update(&h, w.m[j], 64);
    blake3_hasher_finalize_seek(&h, 64 * role(j), (u8*)o, 32); same += !memcmp(o, hash_call(w.m[j], j).data(), 32);
  }
  printf("calls equal to the BLAKE3 library: %d of %d\n", same, CALLS);
  auto pf = p.prove(st, w, fill_table(w), seed, fresh);
  printf("honest %d; upload %zu bytes: wire commitments %zu, ring commitments %zu, responses %zu, wire hints %zu, ring hints %zu\n", p.verify(st, pf.digest, pf.body),
         pf.body.size(), pf.part[0], pf.part[1] - pf.part[0], pf.part[2] - pf.part[1], pf.part[3] - pf.part[2], pf.part[4] - pf.part[3]);
  printf("same inputs give the same proof %d", p.prove(st, w, fill_table(w), seed, fresh).body == pf.body);
  fresh[1] = 1; printf("; other fresh bytes give another digest %d\n", p.prove(st, w, fill_table(w), seed, fresh).digest != pf.digest);
  { use_machine = true; auto q = p.prove(st, w, fill_table(w), seed, fresh);
    printf("keyed to this machine: honest %d, same digest twice %d", p.verify(st, q.digest, q.body), machine_digest() == machine && p.prove(st, w, fill_table(w), seed, fresh).body == q.body);
    machine[0] ^= 1; printf(", another machine gives another digest %d\n", p.prove(st, w, fill_table(w), seed, fresh).digest != q.digest); use_machine = false; }
  int acc = 0, N = 60;
  for (int i = 0; i < N; i++) { Bytes b = pf.body; b[i < 8 ? 5 * i : i * (b.size() - 1) / (N - 1)] ^= 1 << i % 8; acc += !p.verify(st, pf.digest, b); }
  printf("bodies with one bit changed: %d of %d accepted\n", acc, N);
  Bytes d = pf.digest; d[7] ^= 4; Statement s2 = st; s2.pub[1][0] ^= 1;
  printf("other digest %d, other statement %d\n", p.verify(st, d, pf.body), p.verify(s2, pf.digest, pf.body));
  Bytes b = pf.body; b.push_back(0); printf("one byte more %d", p.verify(st, pf.digest, b)); b.resize(b.size() - 2); printf(", one byte less %d\n", p.verify(st, pf.digest, b));
  typedef Lanes<L> T;
  auto both = [&](const char* name, const Statement& s, const typename T::Proof& q, int check) {  // the verdict, then that without one check
    printf(" %s %d", name, p.verify(s, q.digest, q.body)); p.off = check; printf(", %d;", p.verify(s, q.digest, q.body)); p.off = 0;
  };
  auto cheat = [&](const char* name, Statement s, Witness x, int lane, int wire, int check) {
    auto t = fill_table(x); if (lane >= 0) t[lane][wire / 32] ^= 1u << wire % 32;
    both(name, s, p.prove(s, x, t, seed, fresh), check);
  };
  printf("false witnesses (5: an identity fails), then with that kind of identity removed:");
  cheat("sum", st, w, 73, SUMS + 777, T::GATES);
  for (u32 by : {1u, 1u << 31}) {  // the last sum is wrong, and the public output follows it
    auto t = fill_table(w); u32 &o = t[73].back(), x = o ^ (o + by); o ^= x; Statement s = st; s.pub[5][1] ^= x; s.pub[5][4] ^= x >> 7 | x << 25;
    both(by == 1 ? "last sum plus 1" : "its top bit", s, p.prove(s, w, t, seed, fresh), T::GATES);
  }
  cheat("direction", st, w, 20, BUS, T::GATES); cheat("output", s2, w, -1, 0, T::GATES);
  { Witness x = w; Statement s = st; x.m[1][2] ^= 1; recompute(s, x); cheat("other key", s, x, -1, 0, T::GLUE); cheat("other key under the right value", s, x, 1, CUR + 64, T::GATES); }
  { Witness x = w; Statement s = st; x.m[38][9] ^= 1; recompute(s, x); cheat("other rho", s, x, -1, 0, T::GLUE); cheat("other rho under the right bus", s, x, 38, BUS + 32, T::GATES); }
  { Witness x = w; Statement s = st; x.m[1][12] = 1; recompute(s, x); cheat("nonzero half", s, x, -1, 0, T::GATES); }
  { Witness x = w; Statement s = st; x.m[35][8 * x.dir[35]] ^= 1; s.pub[1] = hash_call(x.m[35], 35); cheat("broken chain", s, x, -1, 0, T::GLUE); cheat("broken chain under the right value", s, x, 35, CUR, T::GATES);
    p.fault = T::FALSE_J; cheat("broken chain behind a false J", s, x, -1, 0, T::READ_J); }
  printf("\nlong responses (4: a norm bound fails), then with that bound removed:");
  const char* names[] = {"z", "nu", "t", "z'", "nu'_A", "nu'_B", "z''", "nu''_A", "nu''_B"};
  const int bound[] = {T::BETA0, T::BETA0, T::BETA1, T::RING0, T::RING0, T::RING1, T::RING0, T::RING0, T::RING1};
  for (int i = 0; i < 9; i++) { p.fault = T::LONG_Z + i; both(names[i], st, p.prove(st, w, fill_table(w), seed, fresh), bound[i]); }
  p.fault = T::NONE;
  Sponge h(12); u8 salt[32] = {}; Ints x1 = pf.x1; printf("\nprehash accepts: honest input %d", p.fmt->absorb(x1, salt, h));
  for (int i = 0; i < 2000; i++) x1[i] = 1 << 24;
  printf(", long x_1 %d", p.fmt->absorb(x1, salt, h)); x1.assign(x1.size(), 0); printf(", long x_2 %d\n", p.fmt->absorb(x1, salt, h));
  typename T::Challenge ch; int refused = 0, above = 0, roots = 0; const int M = 2000;
  for (int j = -1; j < CALLS; j++) { Sponge a(24); if (j >= 0) memcpy(a.s, p.alpha[j].canonical().w, 24); roots += p.expand(a, ch); }
  double c[L], sn[L]; for (int i = 0; i < L; i++) c[i] = cos(2 * M_PI * i / L), sn[i] = sin(2 * M_PI * i / L);
  for (int i = 0; i < M; i++) {
    Sponge a(24); a.absorb(&i, 4).finish(1); if (!p.expand(a, ch)) { refused++; continue; }
    double top = 0;
    for (auto& v : ch.c1) for (int r = 1; r <= L / 2; r++) { double re = 0, im = 0; for (int t = 0; t < L; t++) re += v[t] * c[r * t % L], im += v[t] * sn[r * t % L]; top = std::max(top, re * re + im * im); }
    above += sqrt(top) / 2 > 3.6 * (L - 1) / sqrt(2 * M_PI);
  }
  printf("challenges: at roots of x Z(x), accepted %d of %d; random, refused %d of %d, accepted above tau_0 %d", roots, CALLS + 1, refused, M, above);
  auto S = p.plant(g); pf = p.prove(st, w, fill_table(w), seed, fresh);
  printf("\nplanted key: honest %d, the trapdoor reads the table %d\n", p.verify(st, pf.digest, pf.body), p.extract(*S, pf.x1) == fill_table(w));
}

int main(int argc, char**) {
  FILE* f = fopen("shapes.txt", "r"); Shape s;
  if (!f || !s.read(f)) return 1;
  run<163>(s, 252, argc > 1);
}
