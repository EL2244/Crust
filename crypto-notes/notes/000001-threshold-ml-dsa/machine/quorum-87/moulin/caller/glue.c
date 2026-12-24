/* What the calling program needs beside the entries: the lengths of a store. Built with the printed code. */
#include <prog.c>
#ifndef SIZE
#define SIZE p_j_size
#endif
#ifndef PROG_PRINT
#define PROG_PRINT 0
#endif
const uint64_t prog_print = PROG_PRINT, prog_depth = PROG_STACK_BYTES + (1 << 19);
void sizes(const uint8_t *hd, uint64_t *pub, uint64_t *sec) {
  uint64_t r[4] = {0}; SIZE(r, hd);
  *pub = 821696 + r[0] + r[2]; *sec = 505672 + (hd[1] == 1 ? 68728 : hd[1] == 3 ? 47104 : 308864 + 51264 * hd[5]) + r[1] + r[2];
}
