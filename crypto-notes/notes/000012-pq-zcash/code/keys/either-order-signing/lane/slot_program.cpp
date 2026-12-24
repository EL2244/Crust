// slot_program one|many link.prog|chains out [even.prog [skip]] : writes the odd half of a batch slot, and its lane section as out.lane
// "chains" stands in for the link's verifier. With even.prog (or -), the section is for the union slot. skip leaves out a class of constraints, for tests.
#include <fstream>
#include "slot_rows.h"
using namespace slot;

int main(int c, char** v) try {
  if (c < 4) return puts("slot_program one|many link.prog|chains out [even.prog [skip]]"), 2;
  Signatures s(*v[1] == 'm');
  Program link, even;
  if (std::string(v[2]) == "chains") link = chains_only(s.f, s.id);
  else link.read(v[2]);
  bool two = c > 4 && std::string(v[4]) != "-";
  if (two) even.read(v[4]);
  Builder b(s.f, link, s.id, c > 5 ? v[5] : "");
  b.p.write(v[3]);
  Vec<u32> lane = s.section(b, two ? &even : nullptr);
  std::ofstream(std::string(v[3]) + ".lane", std::ios::binary).write((const char*)lane.data(), 4 * lane.size());
  const Program& p = b.p;
  printf("added to the link's program: calls %u + %u, hints %u + %u, wires %zu + %zu, products %zu + %zu, constraints %zu + %zu, maps %zu + %zu, record %u + %u bytes\n",
         link.calls, p.calls - link.calls, link.hints, p.hints - link.hints, link.wires.size(), p.wires.size() - link.wires.size(), link.products.size(),
         p.products.size() - link.products.size(), link.zero.size() + link.fixed.size(), p.zero.size() + p.fixed.size() - link.zero.size() - link.fixed.size(),
         link.maps.size() / 128, (p.maps.size() - link.maps.size()) / 128, link.record_bytes, p.record_bytes - link.record_bytes);
} catch (std::exception& e) {
  return puts(e.what()), 1;
}
