// stand_in.h: for tests of the later steps, a random claim on the calls in place of steps 1 to 3.
#pragma once
#include "seal.h"
namespace seal {
inline Front standIn(const Vec& c, int l) {
  Front a; a.r.assign(c.begin(), c.begin() + l); F p = c[l], q = c[l + 1];
  for (int i = 0; i < 1600; i++, p *= c[l], q *= c[l + 1]) a.UB.push_back(p), a.UF.push_back(q);
  return a;
}
inline F valueOf(const Front& a, const std::vector<State>& In, int l) {
  std::vector<std::array<F, 256>> t(400);
  for (int i = 0; i < 400; i++) for (int b = 0; b < 8; b++) for (int x = 0; x < 1 << b; x++) t[i][(1 << b) + x] = t[i][x] + (i < 200 ? a.UB : a.UF)[8 * (i % 200) + b];
  auto at = [&](const State& s) { State o = perm(s); F v; for (int i = 0; i < 200; i++) v += t[i][((u8*)&s)[i]] + t[200 + i][((u8*)&o)[i]]; return v; };
  Vec e = eqt(a.r.data(), 1, l), part(64); F v, idle = 1;
  parallel(64, [&](size_t j) { for (size_t c = j; c < In.size(); c += 64) part[j] += e[c] * at(In[c]); });
  for (size_t c = 0; c < In.size(); c++) idle += e[c];
  for (F x : part) v += x;
  return v + idle * at(IDLE);
}
inline Front proveStandIn(Writer& w, const std::vector<State>& In, int l, int lie = 0) { Front a = standIn(w.round(10, l + 2), l); a.v = valueOf(a, In, l) + lie; w.send(&a.v, 1); return a; }
inline Front readStandIn(Reader& r, int l) { Front a = standIn(r.round(10, l + 2), l); a.v = r.words(1)[0]; return a; }
}
