// test_one_row places slots seconds [flips] : protocol R on a random table and a random claim of two terms.
// It prints the proof's size, and with flips > 0 it tries changed proofs, false claims and a table that changes after the commitment. Times go to stderr.
#include <chrono>
#include <cstdio>
#include <random>
#include "row_entries.h"
#include "transform.h"
using namespace block;
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static std::mt19937_64 rng(1);
static F coin() { u64 a = rng(); return F(a, rng()); }
/// Claim.low and Claim.v, bit by bit in blocks of 2^12 bits.
static void settle(const Table& t, Claim& c) {
  std::vector<Vec> hi; for (auto& x : c.terms) hi.push_back(eqt(&x.point[12], 1, t.ubits - 12));
  std::vector<Vec> bucket(512, Vec(256)); size_t n = size_t(1) << (t.ubits - 12);
  for (size_t u = 0; u < t.units; u++) for (size_t i = 0; i < n; i++) {
    F w; for (size_t x = 0; x < hi.size(); x++) w += c.terms[x].unit[u] * hi[x][i];
    const u8* p = t.bits + 512 * (u * n + i); for (int b = 0; b < 512; b++) bucket[b][p[b]] += w;
  }
  c.low.assign(4096, F());
  for (int b = 0; b < 512; b++) for (int v = 1; v < 256; v++) for (int s = 0; s < 8; s++) if (v >> s & 1) c.low[8 * b + s] += bucket[b][v];
  c.v = dot(c.low.data(), eqt(c.terms[0].point.data(), 1, 12).data(), 4096);
}
static Claim claim(const Vec& coins, const Entry& e, size_t units) {
  Claim c; std::mt19937_64 g(coins[0].lo()); int bits = 6 + e.a + e.b; auto next = [&] { u64 a = g(); return F(a, g()); };
  for (int t = 0; t < 2; t++) { Claim::Term x; for (size_t u = 0; u < units; u++) x.unit.push_back(next()); for (int b = 0; b < bits; b++) x.point.push_back(t && b < 6 + e.b ? c.terms[0].point[b] : next()); c.terms.push_back(x); }
  return c;
}
static bool verify(const Entry& e, size_t units, const Bytes& p, F shift = 0) {
  try { Reader T(Digest{7}, p.data(), p.size()); auto V = oneRowVerifier(e, units); V->commit(T); Claim c = claim(T.round(6, 1), e, units); c.v = T.words(1)[0] + shift; V->open(T, c); T.finish(); return true; }
  catch (Refused&) { return false; }
}
int main(int n, char** a) {
  if (n < 4 || atoi(a[2]) < 1) return fputs("usage: test_one_row places slots seconds [flips]\n", stderr), 2;
  const RowEntry* r = rowEntry(atoi(a[1]), atoi(a[2]), atof(a[3])); if (!r) return puts("no entry"), 1;
  const Entry& e = r->entry; int flips = n > 4 ? atoi(a[4]) : 0; size_t units = (atoi(a[2]) + 15) / 16 * ((r->places + 1023) / 1024);
  Buffer bits(units << 17); for (size_t i = 0; i < units << 14; i++) ((u64*)bits.p)[i] = rng();
  Table t{bits.p, 20, units}; double tc, to;
  auto prove = [&](F lie, long change) {
    Writer T(Digest{7}); auto P = oneRowProver(e); double t0 = now(); P->commit(T, t); tc = now() - t0;
    if (change >= 0) bits.p[change / 8] ^= 1 << change % 8;
    Claim c = claim(T.round(6, 1), e, units); settle(t, c); c.low[5] += lie; c.v += lie * eqt(c.terms[0].point.data(), 1, 12)[5]; T.send({c.v});
    t0 = now(); P->open(T, c); to = now() - t0;
    if (change >= 0) bits.p[change / 8] ^= 1 << change % 8;
    return T.finish();
  };
  Bytes p = prove(0, -1); bool ok = verify(e, units, p); double best = 1e9;
  for (int i = 0; i < 20; i++) { double t0 = now(); verify(e, units, p); best = std::min(best, now() - t0); }
  printf("places %u slots %s seconds %g: accepted %d, bytes %zu, computed mean %u\n", r->places, a[2], r->seconds, ok, p.size() - 19, r->mean);
  fprintf(stderr, "commit %.3f s, open %.3f s, verify %.3f ms\n", tc, to, best * 1e3);
  if (!flips) return !ok;
  int acc = 0; for (int i = 0; i < flips; i++) { Bytes q = p; size_t x = rng() % (8 * q.size()); q[x / 8] ^= 1 << x % 8; acc += verify(e, units, q); }
  Bytes q = p; q.pop_back(); int cut = verify(e, units, q); q = p; q.push_back(0); cut += verify(e, units, q);
  int lies = verify(e, units, p, coin()) + verify(e, units, prove(coin(), -1)), changed = 0;
  for (int i = 0; i < 3; i++) changed += verify(e, units, prove(0, rng() % (units << 20)));
  printf("accepted: flipped bits %d of %d, wrong lengths %d of 2, false claims %d of 2, changed tables %d of 3\n", acc, flips, cut, lies, changed);
  return !ok || acc || cut || lies || changed;
}
