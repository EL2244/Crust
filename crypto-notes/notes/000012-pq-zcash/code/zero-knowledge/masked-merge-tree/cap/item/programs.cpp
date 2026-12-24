// programs.cpp TABLES DIR LIB: writes the programs of full items and of one-slot tops, for comparison with and without the lift
#include "files.h"
#include "full_item.h"
#include "top.h"
using namespace seal;
int main(int, char** v) {
  GroupKit kit(readFile(v[1])); std::string d = v[2]; writeFile(d + "/full", kit.program(false).bytes()); writeFile(d + "/pair", kit.program(true).bytes());
  TopKit tops(v[3], {256}, kit.pid.data(), nullptr); for (int j = 4; j < 8; j++) writeFile(d + "/node" + std::to_string(j), tops.program(0, j).bytes());
  printf("first %u\nroots %u\nnames %u\ncalls %u\n", kit.at.first, kit.at.roots, kit.at.names, kit.at.ncall);
}
