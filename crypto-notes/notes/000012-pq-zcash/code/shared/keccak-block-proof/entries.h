// entries.h: the level lists, read from entries.txt beside this file (or from the file that ENTRIES names).
#pragma once
#include <fstream>
#include <sstream>
#include "opening.h"
namespace block {
/// A line is: name kind lambda a b units list, then the levels, each a list with commas.
inline Entry entryNamed(const std::string& name) {
  const char* f = getenv("ENTRIES"); std::string path = f ? f : std::string(__FILE__).substr(0, std::string(__FILE__).size() - 1) + "txt", line; std::ifstream in(path);
  while (std::getline(in, line)) {
    std::istringstream s(line); std::string n, kind, l; Entry e;
    if (!(s >> n >> kind >> e.lambda >> e.a >> e.b >> e.units >> e.list) || n != name) continue;
    const char* kinds[] = {"unique", "cube-root", "lists", "multipliers", "one-row"}; int k = 0; while (k < 5 && kind != kinds[k]) k++;
    e.kind = Kind(k);
    while (s >> l && l[0] != '#') { e.levels.emplace_back(); std::istringstream t(l); for (std::string x; std::getline(t, x, ',');) e.levels.back().push_back(std::stoul(x)); }
    return e;
  }
  throw std::runtime_error("no entry " + name + " in " + path);
}
}
