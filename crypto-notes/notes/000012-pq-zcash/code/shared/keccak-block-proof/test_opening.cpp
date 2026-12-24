// test_opening entry [units [flips [threads]]] : an opening with folded rows alone, on a random table and a random claim
#include <chrono>
#include <cstdio>
#include <random>
#include "code.h"
#include "entries.h"
using namespace block;
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
/// Claim::low and Claim::v from their definitions, eight coefficients at a time.
static void reference(const Table& t, Claim& c) {
  int m = t.ubits - 12; c.low.assign(4096, F()); std::vector<Vec> in; for (auto& x : c.terms) in.push_back(eqt(&x.point[12], 1, m));
  for (size_t I = 0; I < t.units << m; I += 8) {
    F s[256];
    for (int b = 0; b < 8; b++) { F w; for (size_t j = 0; j < in.size(); j++) w += c.terms[j].unit[I >> m] * in[j][(I + b) & ((1 << m) - 1)]; for (int i = 0; i < 1 << b; i++) s[(1 << b) + i] = s[i] + w; }
    for (int o = 0; o < 512; o++) {
      u64 x = 0; for (int b = 0; b < 8; b++) x |= u64(t.bits[512 * (I + b) + o]) << (8 * b);
      for (int z = 0; z < 8; z++) c.low[8 * o + z] += s[_pext_u64(x, 0x0101010101010101ULL << z)];
    }
  }
  c.v = dot(eqt(c.terms[0].point.data(), 1, 12).data(), c.low.data(), 4096);
}
int main(int n, char** a) {
  Entry e = entryNamed(a[1]); size_t units = n > 2 && atol(a[2]) ? atol(a[2]) : e.units; int flips = n > 3 ? atoi(a[3]) : 0; if (n > 4) threads = atoi(a[4]);
  std::mt19937_64 g(units); int ub = 6 + e.a + e.b; Buffer bits(units << (ub - 3)); for (size_t i = 0; i < units << (ub - 6); i++) ((u64*)bits.p)[i] = g();
  Table t{bits.p, ub, units}; Claim c; c.terms.resize(2);
  for (auto& x : c.terms) { for (size_t i = 0; i < units; i++) x.unit.push_back(F(g(), g())); for (int i = 0; i < ub; i++) x.point.push_back(i < 6 + e.b && &x != &c.terms[0] ? c.terms[0].point[i] : F(g(), g())); }
  reference(t, c); Digest sid{1}; double tc = 0, to = 0;
  auto prove = [&](const Claim& c) { Writer w(sid, e.codedNonces()); auto p = listsProver(e); double t0 = now(); p->commit(w, t); double t1 = now(); p->open(w, c); tc = t1 - t0; to = now() - t1; return w.finish(); };
  auto verify = [&](const Bytes& p, const Claim& c) {
    try { Reader r(sid, p.data(), p.size(), e.codedNonces()); auto v = listsVerifier(e, units); v->commit(r); v->open(r, c); r.finish(); return true; } catch (Refused&) { return false; } };
  Bytes p = prove(c); bool ok = verify(p, c); double best = 1e9; for (int i = 0; i < (getenv("REPS") ? atoi(getenv("REPS")) : 20); i++) { double t0 = now(); verify(p, c); best = std::min(best, now() - t0); }
  printf("%s, %zu units: %s, opening %zu bytes\n", a[1], units, ok ? "accepted" : "REFUSED", p.size());
  {   // by level: root, samples, folds, nonces, the rows sent whole, columns and siblings
    size_t w = e.kind == LISTS ? 32 : 16, k = units << (ub - 12); printf("  by level:");
    for (size_t l = 0; l < e.levels.size(); l++) {
      auto& x = e.levels[l]; if (l) k = ((k - 1) >> x[0]) + 1;
      double by = 32 + 2 * w * x[0] + w * x[6] * (e.kind == MULTIPLIERS ? x[0] + 1 : 1) + (x[0] * (x[4] + 8) + x[5] + 8 + (x[6] || x[8] ? x[7] + 8 : 0)) / 8. + (l + 1 == e.levels.size()) * w * k + (x[8] ? w * (k + x[8] - 1) : 0);
      printf(" %.0f", by + openedBytes[l]);
    }
    printf(", step 7 and the length field %d\n", 514 + (e.grind(1) + 8) / 8);
  }
  fprintf(stderr, "commit %.3f s, open %.3f s, verify %.3f ms\n", tc, to, best * 1e3);
  if (!flips) return !ok;
  int taken = 0; for (int i = 0; i < flips; i++) { Bytes q = p; q[g() % q.size()] ^= 1 << g() % 8; taken += verify(q, c); }
  { Bytes q = p; q.push_back(0); taken += verify(q, c); q.resize(p.size() - 1); taken += verify(q, c); }
  Claim d = c; d.v += 1; int lies = verify(p, d);
  d = c; d.terms[1].unit[units - 1] += 1; lies += verify(p, d);
  d = c; d.low[g() % 4096] += F(g(), g()); d.v = dot(eqt(c.terms[0].point.data(), 1, 12).data(), d.low.data(), 4096); lies += verify(prove(d), d);   // a false value, defended
  printf("flips %d accepted %d, false claims 3 accepted %d\n", flips + 2, taken, lies);
  return !ok || taken || lies;
}
