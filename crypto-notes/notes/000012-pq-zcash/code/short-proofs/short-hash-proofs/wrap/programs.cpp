// programs.cpp: tools for program files.
//   programs exports a               writes a.exports: each state from which four or more calls are squeezed
//   programs show a                  sizes after loading
#include "files.h"
using namespace wrap;

int main(int c, char **a) try {
  if (c < 3 || (*a[1] != 'e' && *a[1] != 's')) return fputs("usage: programs exports|show program\n", stderr), 2;
  Program p = read_program(a[2]);
  if (*a[1] == 'e') { // calls whose only unknown lanes are the first four, which are tied to those of another call
    Layout L(p, {}, {});
    vector<u32> root(lane_count(p));
    for (u32 i = 0; i < root.size(); i++) root[i] = i;
    auto find = [&](u32 x) {
      while (root[x] != x) x = root[x];
      return x;
    };
    for (auto &f : p.fx)
      for (int h = 0; h < 2; h++) {
        vector<u32> l;
        for (u32 x : {f.ln[2 * h], f.ln[2 * h + 1], f.ln[4 + h]})
          if (x != NOL) l.push_back(x);
        if (l.size() == 2) root[find(l[0])] = find(l[1]);
      }
    std::map<u32, vector<u32>> users;
    for (u32 s = 0; s < p.ncall; s++) {
      bool ok = true;
      for (int i = 4; i < 25; i++) ok &= !~L.known[50 * s + 2 * i];
      if (ok) users[find(50 * s)].push_back(s);
    }
    vector<Export> e;
    for (auto &u : users)
      for (u32 i = 0; i < 4 && u.second.size() >= 4; i++) e.push_back({50 * u.second[0] + 2 * i, ~u64(0)});
    write_exports(a[2], e);
  }
  if (*a[1] == 'e' || *a[1] == 's') {
    Layout L(p, read_exports(a[2]), {1, 1, -1, p.D > 5});
    size_t bits = 0, products = 0;
    for (u64 d : L.dropped) bits += __builtin_popcountll(~d);
    for (auto &s : L.stage) products += s.right.size();
    printf("calls %d of %u, extra lanes %zu, committed bits %zu, constraints %zu, products %zu, exported bits %d\n", L.N, p.ncall,
           L.extra.size(), bits, L.constraints(), products, L.export_bits());
  }
} catch (Refuse &r) {
  return printf("refuse: %s\n", r.what()), 1;
}
