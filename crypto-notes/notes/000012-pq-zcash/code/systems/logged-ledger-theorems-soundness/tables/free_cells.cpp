// free_cells.cpp: where the circuit keeps the witness's k and vk, one line each: name h a i s first-bit length
#include "circuit.cpp"
int main() {
  circ_init(mufile());
  for (size_t n = 0; n < FREE.size(); n++) {
    if (strcmp(FRN[n], "k") && strcmp(FRN[n], "vk")) continue;
    Cell c = FREE[n].first;
    Piece p = FREE[n].second[0];
    printf("%s %d %d %d %d %d %d\n", FRN[n], c.h, c.a, c.i, c.s, p.src, p.len);
  }
}
