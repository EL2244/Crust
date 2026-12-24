// reader.h: the reader of block proofs with one level (Section 3 of the flat block proof, S4 of the ledger's theorems).
// From an accepted proof and the log of calls to G' it finds the columns, keeps those that pass, solves D U = P and returns the calls' inputs.
#pragma once
#include <optional>
#include <unordered_map>
#include "stages.h"
namespace seal {
using Call = std::array<u64, 16>;
struct Log {
  struct Hash { size_t operator()(const Digest& d) const { u64 x; memcpy(&x, d.data(), 8); return x; } };
  std::unordered_map<Digest, Call, Hash> calls;
  /// The call with this digest, if its tag is right.
  const Call* find(const u64* digest, u64 tag) const { Digest d; memcpy(d.data(), digest, 32); auto i = calls.find(d); return i != calls.end() && i->second[0] == tag ? &i->second : nullptr; }
};
/// Calls f(q, bytes) on the columns found below the node x at this height.
template <class Fn> void found(const Log& log, const Digest& sid, const Level& L, const u64* digest, int height, u32 x, Fn& f) {
  if (height) {
    const Call* c = log.find(digest, tagWord(21, height, 0, 0, x));
    if (!c || memcmp(&(*c)[1], sid.data(), 32)) return;
    found(log, sid, L, &(*c)[5], height - 1, 2 * x, f);
    if ((u64(2 * x + 1) << (height - 1)) < L.N()) found(log, sid, L, &(*c)[9], height - 1, 2 * x + 1, f);
    return;
  }
  int n = (16 * L.w + 87) / 88; Bytes u(88 * n);
  for (int i = n; i--;) { const Call* c = log.find(digest, tagWord(20, n - 1 - i, i == 0, 0, x)); if (!c) return; memcpy(&u[88 * i], &(*c)[5], 88); digest = &(*c)[1]; }
  if (!memcmp(digest, sid.data(), 32) && std::all_of(u.begin() + 16 * L.w, u.end(), [](u8 b) { return !b; })) f(x, u.data());
}
/// From coefficients on X^i to coordinates on X_j, by division by s^(n - 1).
inline void toNovel(F* a, int n) {
  if (n < 2) return;
  size_t h = size_t(1) << --n;
  for (size_t i = 2 * h; i-- > h;) for (int b = 0; b < n; b++) if ((b & n) == b) a[i - h + (size_t(1) << b)] += a[i];
  toNovel(a, n); toNovel(a + h, n);
}
/// The polynomial part of the fraction P / D that fits the k + 26 columns U at the points x: rows[r] holds k coordinates on X_j.
inline std::optional<std::vector<Vec>> solve(u32 k, const Vec& x, const std::vector<Vec>& U) {
  const int e = 13; size_t n = k + 2 * e, w = U[0].size(); Vec v(n, 1);
  for (size_t i = 0; i < n; i++) for (size_t j = 0; j < n; j++) if (i != j) v[i] *= x[i] + x[j];
  v = inverses(v);
  std::vector<Vec> rows;   // D is in the kernel of the syndromes of all 4 w rows over GF(2^32), kept in echelon form
  for (size_t r = 0; r < 4 * w; r++) {
    Vec s(2 * e);
    for (size_t i = 0; i < n; i++) { u32 c[4]; tfInv(U[i][r / 4]).store(c); F p = v[i] * tf(F(u64(c[r % 4]))); for (F& y : s) y += p, p *= x[i]; }
    for (int j = 0; j < e; j++) {
      Vec a(&s[j], &s[j] + e + 1);
      for (auto& b : rows) { int p = 0; while (b[p].zero()) p++; F c = a[p]; for (int i = 0; i <= e; i++) a[i] += c * b[i]; }
      int p = 0; while (p <= e && a[p].zero()) p++;
      if (p > e) continue;
      F c = inverse(a[p]); for (F& y : a) y *= c;
      for (auto& b : rows) { F d = b[p]; for (int i = 0; i <= e; i++) b[i] += d * a[i]; }
      rows.push_back(a);
    }
  }
  std::vector<int> pivot(e + 1, -1); for (size_t i = 0; i < rows.size(); i++) { int p = 0; while (rows[i][p].zero()) p++; pivot[p] = i; }
  int deg = 0; while (deg <= e && pivot[deg] >= 0) deg++;
  if (deg > e) return {};
  Vec D(deg + 1); D[deg] = 1; for (int p = 0; p < deg; p++) D[p] = rows[pivot[p]][deg];
  size_t m = k + e; Vec Z{1}, u(m, 1), d(m);   // P is interpolated on the first k + 13 points
  for (size_t i = 0; i < m; i++) { Z.push_back(0); for (size_t j = Z.size(); --j;) Z[j] = Z[j - 1] + x[i] * Z[j]; Z[0] *= x[i]; for (size_t j = 0; j < m; j++) if (i != j) u[i] *= x[i] + x[j]; }
  u = inverses(u);
  for (size_t i = 0; i < m; i++) { for (int j = deg; j >= 0; j--) d[i] = d[i] * x[i] + D[j]; d[i] *= u[i]; }
  std::vector<Vec> P(w, Vec(m));
  for (size_t i = 0; i < m; i++) {
    Vec q(m); F c; for (size_t j = m; j--;) q[j] = c = Z[j + 1] + x[i] * c;
    for (size_t r = 0; r < w; r++) { F y = d[i] * U[i][r]; for (size_t j = 0; j < m; j++) P[r][j] += y * q[j]; }
  }
  for (auto& p : P) {
    for (size_t j = m; j-- > size_t(deg);) for (int i = 0; i < deg; i++) p[j - deg + i] += p[j] * D[i];
    p.erase(p.begin(), p.begin() + deg);
    for (size_t j = k; j < p.size(); j++) if (!p[j].zero()) return {};
    p.resize(size_t(1) << lg(k)); toNovel(p.data(), lg(k));
  }
  return P;
}
/// The input whose state after chi of round 3 is w.
inline State inputOf(State w) {
  for (int r = 3; r >= 0; r--) {
    State b = keccakChi(keccakChi(keccakChi(w))); u64 c[5] = {};   // chi has order 4
    for (int j = 0; j < 25; j++) { int i = (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5); w[i] = rot(b[j], (64 - RO[i]) % 64); c[i % 5] ^= w[i]; }
    for (int x = 0; x < 5; x++) { u64 d = 0; for (int t : THETA_INVERSE_TAPS) d ^= rot(c[(x + 5 - t / 64) % 5], t % 64); for (int y = 0; y < 25; y += 5) w[x + y] ^= d; }
    if (r) w[0] ^= RC[r - 1];
  }
  return w;
}
struct Reading { size_t found = 0, passing = 0; std::vector<State> In; };   // In is empty if the reader fails
/// r has read nothing yet; Refused is thrown if the proof is not accepted.
inline Reading read(Reader& r, const Shape& E, const std::function<Front(int)>& front, const Log& log) {
  const Level& L = E.levels.at(0); need(E.levels.size() == 1);
  LastView view; verifyLevels(r, E.levels, 0, [&] { return firstClaim(r, E, front); }, &view); r.finish();
  u32 k = L.k(), want = k + 26; int b = 0; while ((((u64)L.N() - 1 >> b) + 1) * (want - 1) >= L.A) b++;
  Reading out; std::vector<u32> qs; std::vector<Vec> U;
  auto test = [&](u32 q, const u8* u) {
    Vec x = wordsOf(L.w, u); out.found++;
    if (view.test->left(q, x.data()) != dot(view.g.data(), Xt(om(q), 1, lg(k)).data(), k - 1)) return;
    out.passing++;
    if (qs.size() < want && !qs.empty() && qs[0] >> b != q >> b) qs.clear(), U.clear();   // the first piece that holds enough
    if (qs.size() < want) qs.push_back(q), U.push_back(x);
  };
  found(log, r.sid, L, (const u64*)r.rootAt(0).data(), lg(L.N()), 0, test);
  if (out.passing < L.A || qs.size() < want) return out;
  Vec x; for (u32 q : qs) x.push_back(om(q));
  auto T = solve(k, x, U);
  if (!T) return out;
  Layout Y(E); std::vector<State> w(E.J);
  for (u32 s = 0; s < Y.runs; s++) Y.cells(s, [&](u32 n, size_t I, u32 row) { u8 c[16]; tfInv((*T)[row][I]).store(c); for (int u = 0; u < 16; u++) ((u8*)&w[16 * s + u])[n] = c[u]; });
  for (auto& s : w) out.In.push_back(inputOf(s));
  return out;
}
}
