// One call of each hash, between marks. -DKR=24 or 12 chooses the rounds of Keccak.
#include "device.h"
#include "keccak_asm.h"
static u32 s[50], m[16], o[16];
void _start(void) {
  copy(m, HOST, 64);
  MARK(1); b3_short(o, B3_IV, m, 0, B3_LF(64, B3_START | B3_END | B3_ROOT)); MARK(2); port_send(o, 32);
  MARK(3); kfa(s); MARK(4); wipe(s, 200);
  // a node of a tree: 64 bytes in, 32 out, with the padding of SHAKE256 or TurboSHAKE256
  static const u32 pad[2] = {0x1f, 0}, end[2] = {0, 0x80000000};
  MARK(5); wipe(s, 200); is(s, m, 8); is(s + 16, pad, 1); is(s + 32, end, 1); kfo(s, s, 4); ul(o, s, 4); MARK(6); port_send(o, 32);
  MARK(99);
}
