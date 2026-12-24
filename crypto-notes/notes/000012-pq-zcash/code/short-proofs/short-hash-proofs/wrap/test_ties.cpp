// test_ties.cpp: on a real program, the linear constraints that the loader writes tie the table to the program.
//   test_ties program group stage1 unit-bits [row]     row: a linear constraint to leave out
// An error is a bit of the table plus the value that the verifier or the program gives it. The test finds the errors
// that the constraints force to be zero or equal. It then draws random errors of that form, and counts the known bits,
// views and fixed rows of the program that read differently through the layout.
#include <set>
#include "files.h"
using namespace wrap;
int main(int c, char **a) {
  if (c < 5 || atoi(a[2]) < 1) return fputs("usage: test_ties program group stage1 unit-bits [row]\n", stderr), 2;
  int group = atoi(a[2]);
  Layout L(read_program(a[1]), read_exports(a[1]), {group, group > 1 ? 32 : 1, -1, atoi(a[3]) != 0, atoi(a[4])});
  auto &g = L.g;
  size_t width = L.lanes + 25; // a row, then Out
  vector<u32> root(64 * width * L.padded() + 1);
  for (u32 i = 0; i < root.size(); i++) root[i] = i; // class 0 holds the errors that are zero
  auto find = [&](u32 x) {
    while (root[x] != x) x = root[x] = root[root[x]];
    return x;
  };
  auto place = [&](const Term &t) { return t.call * width + t.j + (t.out ? L.lanes : 0); };
  for (size_t i = 0; i < L.dropped.size(); i++)
    for (u64 m = L.dropped[i]; m; m &= m - 1) root[1 + 64 * (i / L.lanes * width + i % L.lanes) + __builtin_ctzll(m)] = 0;
  vector<Form> forms = L.rows;
  for (u32 i = 0, n = 0; L.unit && i < 25 * L.padded(); i++) // the unit option has one tie for each lane of Out that is read
    if (L.slot[i / 25] != NOL && L.read[i % (25 * L.unit)])
      forms.push_back(L.ties.at(n++).form), forms.back().terms.push_back({i / 25, i % 25, NOL, i % 25 % 2, 0, true});
  if (size_t i = c > 5 ? atol(a[5]) : -1; i < forms.size()) {
    forms.erase(forms.begin() + i);
    if (i < L.rows.size()) L.rows.erase(L.rows.begin() + i);
  }
  for (size_t i = 0; i < g.az.size(); i++)
    if (u32 v = L.forcing[i]; v != NOL && !L.pub[g.az[i]]) forms.push_back(L.view_form[std::find(L.views.begin(), L.views.end(), v) - L.views.begin()]);
  for (bool more = true; more;) {
    more = false;
    for (auto &f : forms) {
      std::set<u32> e[128];
      auto flip = [](std::set<u32> &s, u32 x) { s.erase(x) || s.insert(x).second; };
      for (auto &t : f.terms)
        for (u64 m = t.map == NOL ? L.read[25 * (t.call % L.unit) + t.j] : L.need[2 * t.map + t.half]; m; m &= m - 1) {
          int b = __builtin_ctzll(m);
          K image = t.map == NOL ? K(1) << (64 * t.half + b) : g.mp[128 * t.map + 64 * t.half + b];
          if (u32 x = find(1 + 64 * place(t) + b))
            for (; image; image &= image - 1) flip(e[u64(image) ? __builtin_ctzll(u64(image)) : 64 + __builtin_ctzll(u64(image >> 64))], x);
        }
      for (auto &p : e)
        for (auto &q : e)
          if (&p != &q && p.size() && q.count(*p.begin()))
            for (u32 x : p) flip(q, x);
      for (auto &p : e)
        if (p.size() == 1 || p.size() == 2)
          if (u32 x = find(*p.begin()), y = p.size() == 2 ? find(*p.rbegin()) : 0; x != y) root[std::max(x, y)] = std::min(x, y), more = true;
    }
  }
  vector<u32> call(g.ncall, NOL), extra(lane_count(g), NOL);
  for (u32 i = 0; i < L.padded(); i++)
    if (L.slot[i] != NOL) call[L.slot[i]] = i;
  for (auto &e : L.extra) extra[e.second] = e.first / L.lanes * width + e.first % L.lanes;
  vector<u64> error(width * L.padded());
  vector<u8> loose(lane_count(g)), view(L.views.size());
  vector<std::array<u64, 4>> row(2 * L.rows.size()), fixed(2 * g.fx.size());
  u64 s[25] = {};
  for (int trial = 0; trial < 4; trial++) {
    for (u32 i = 1; i < root.size(); i++) {
      if (i % 1024 == 1) keccak(s);
      u32 x = find(i), bit = x == i ? s[i / 64 % 16] >> i % 64 & 1 : x && error[(x - 1) / 64] >> (x - 1) % 64 & 1;
      error[(i - 1) / 64] = error[(i - 1) / 64] & ~(u64(1) << (i - 1) % 64) | u64(bit) << (i - 1) % 64;
    }
    auto lane = [&](u32 p) -> u64 { // the error in a lane of the program, as a table decodes
      if (p == NOL) return 0;
      if (p / 50 >= g.ncall) return extra[p] == NOL ? 0 : error[extra[p]];
      return call[p / 50] == NOL ? 0 : error[call[p / 50] * width + p % 50 / 2 + (p & 1 ? L.lanes : 0)];
    };
    auto value = [&](const Form &f) {
      K v = 0;
      for (auto &t : f.terms) v ^= apply_map(g, t.map, K(error[place(t)]) << 64 * t.half);
      return v;
    };
    for (u32 p = 0; p < loose.size(); p++) loose[p] |= (lane(p) & L.known[p]) != 0;
    for (size_t i = 0; i < view.size(); i++) {
      auto &w = g.w[L.views[i]];
      view[i] |= value(L.view_form[i]) != apply_map(g, w.map, K(lane(w.ln[2]) ^ lane(w.ln[3])) << 64 | (lane(w.ln[0]) ^ lane(w.ln[1])));
    }
    for (size_t i = 0; i < row.size(); i++) row[i][trial] = value(L.rows[i / 2]) >> 64 * (i & 1);
    for (size_t i = 0; i < fixed.size(); i++) {
      auto &f = g.fx[i / 2];
      fixed[i][trial] = lane(f.ln[i % 2 * 2]) ^ lane(f.ln[i % 2 * 2 + 1]) ^ lane(f.ln[4 + i % 2]);
    }
  }
  std::set<std::array<u64, 4>> have(row.begin(), row.end());
  have.insert({});
  printf("lanes with untied known bits %ld, views that differ %ld, fixed rows not enforced %ld\n", std::count(loose.begin(), loose.end(), 1),
         std::count(view.begin(), view.end(), 1), std::count_if(fixed.begin(), fixed.end(), [&](auto &x) { return !have.count(x); }));
}
