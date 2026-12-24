// slot_records one|many slot.prog links rows out : the records of slots
// slot_records one|many sample n links rows      : n items without proofs, and rows under throwaway keys, for the stand-in "chains"
// links holds item | proof for each group. rows holds two rows for each group, after token | message in the many-message form.
#include <fstream>
#include "slot_rows.h"
using namespace slot;

int main(int c, char** v) try {
  if (c < 6) return puts("slot_records one|many slot.prog links rows out | sample n links rows"), 2;
  Signatures s(*v[1] == 'm');
  Vec<u8> rows(s.wire_rows());
  if (std::string(v[2]) == "sample") {
    std::ofstream links(v[4], std::ios::binary), out(v[5], std::ios::binary);
    for (long i = 0; i < atol(v[3]); i++) {
      u64 item[4] = {u64(i), 1, 2, 3};
      s.sample_rows(i, (u8*)item, rows.data());
      links.write((char*)item, ITEM), out.write((char*)rows.data(), rows.size());
    }
    return 0;
  }
  Program p;
  p.read(v[2]);
  long proof = long(p.record_bytes) - ITEM - (s.many ? ITEM + 64 : 0) - ROWS * (s.key_bytes() + s.f.row_bytes()), made = 0, refused = 0;
  if (proof < 0) return puts("the program is of another scheme"), 1;
  Vec<u8> link(ITEM + proof), record(p.record_bytes);
  std::ifstream links(v[3], std::ios::binary), in(v[4], std::ios::binary);
  std::ofstream out(v[5], std::ios::binary);
  while (links.read((char*)link.data(), link.size()) && in.read((char*)rows.data(), rows.size())) {
    if (s.record(link.data(), proof, rows.data(), record.data())) out.write((char*)record.data(), record.size()), made++;
    else refused++;
  }
  printf("records %ld, refused %ld\n", made, refused);
  return !made || refused > 0 || links.gcount() || in.peek() != EOF;   // both files hold whole groups, and equally many
} catch (std::exception& e) {
  return puts(e.what()), 1;
}
