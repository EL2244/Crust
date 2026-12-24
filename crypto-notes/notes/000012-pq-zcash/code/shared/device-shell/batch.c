// batch flash.bin entry in out : runs many requests on one image, on the board of ../cortex-emulator/board.h.
// A record of the input is a length, the request and 72 bytes for the board. A record of the output is the last four counts, the screen and the reply.
#include "board.h"
static u32 cnt[4];
static u32 port(struct m4 *c, u32 a, int write, u32 x) {
  if (write && a == PORTS + 4) memmove(cnt, cnt + 1, 12), cnt[3] = x; else if (write && x == 99) c->stop = 1;
  return 0;
}
int main(int argc, char **v) {
  FILE *in = fopen(v[3], "rb"), *out = fopen(v[4], "wb"); u32 n;
  read_file(v[1], flash, sizeof flash);
  struct m4 *c = board(port), reset = *c;
  while (fread(&n, 4, 1, in) == 1) {
    memset(io + INPUT, 0, 0x10000); fread(io + INPUT, 1, n, in); fread(io + 0x3ff00, 1, 72, in); memset(ram, 0, sizeof ram); memset(cnt, 0, 16);
    *c = reset;
    if (m4_run(c, strtoul(v[2], 0, 0), 1, -1) != M4_STOPPED) cnt[0] = 255, cnt[1] = cnt[2] = cnt[3] = 0;   // a trap
    fwrite(cnt, 4, 4, out); fwrite(io, 1, cnt[2], out); fwrite(io + (cnt[2] + 3 & ~3), 1, cnt[3], out);
  }
}
