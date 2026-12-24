// emulator flash.bin entry in out : runs an image on the board of board.h.
// Environment: CK chunk length (256), WS prints the slowdown under two flash wait models, TR prints a digest of the address and branch trace at each mark.
#include "board.h"
#include "waits.h"
static u64 spent[sizeof flash / 2]; static u32 follows; static int waits, traces;
static void after_block(struct m4 *c, u32 start, u32 end, u32 cycles) {
  spent[(start - FLASH) / 2] += cycles;
  if (waits) fetch_lines(start - FLASH, end - start, cycles, start != follows), follows = end;
}
static u32 port(struct m4 *c, u32 a, int write, u32 x) {
  if (!write) return 0;
  if (a == PORTS + 8) strobe();
  else if (a & 4) printf("count %u\n", x);
  else {
    if (traces) printf("trace %u %llx\n", x, (unsigned long long)c->trace);
    printf("mark %u %llu %llu\n", x, (unsigned long long)c->cycles, (unsigned long long)c->steps);
    c->stop = x == 99;
  }
  return 0;
}
int main(int n, char **v) {
  read_file(v[1], flash, sizeof flash); read_file(v[3], io + INPUT, 0x10000); memset(ram + sizeof ram / 2, 0xa5, sizeof ram / 2);
  struct m4 *c = board(port); c->after_block = after_block; c->delay = c->model.taken;
  waits = !!getenv("WS"); traces = !!getenv("TR");
  if (traces) m4_watch(c, FLASH), m4_watch(c, RAM), m4_watch(c, IO), m4_watch(c, PORTS);
  enum m4_end e = m4_run(c, strtoul(v[2], 0, 0), 1, -1);
  if (e != M4_STOPPED) printf("error %s pc %x\n", m4_why(e), c->pc);
  if (waits) printf("waits %.3f %.3f\n", 1 + 1. * waited[0] / c->cycles, 1 + 1. * waited[1] / c->cycles);
  u32 k = sizeof ram / 2; while (k < sizeof ram && ram[k] == 0xa5) k++;
  printf("stack %u\n", (u32)sizeof ram - k);
  FILE *o = fopen(v[4], "wb"); fwrite(io, 1, 1 << 17, o); fclose(o);
  for (u32 i = 0; i < sizeof flash / 2; i++) if (spent[i]) printf("b %u %llu\n", FLASH + 2 * i, (unsigned long long)spent[i]);
}
