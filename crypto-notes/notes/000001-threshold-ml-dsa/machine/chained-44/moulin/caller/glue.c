/* What the calling program needs beside the entries: the lengths of a store. Built with the printed code. */
#include "prog.c"
void sizes(const uint8_t *hd, uint64_t *pub, uint64_t *sec) {
  uint64_t r[4] = {0}; p_j_size(r, hd);
  *pub = 568480 + r[0] + r[2]; *sec = 387872 + (hd[1] == 1 ? 61116 : hd[1] == 3 ? 29696 : 1216256 + 24 * (80 + 480 * hd[7])) + r[1] + r[2];
}
