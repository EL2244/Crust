// Runs one trial on randomness from the host. Input: the request of frame.c, and the stream at byte 1024.
// Output: num and den of the two tests, w, y and the outcome.
#include "device.h"
static const u8 *at;
#define NEXT_BLOCK (copy(W->block, at, 136), at += 136)
#define SHOW(num, den) port_send(num, 32), port_send(den, 32)
#include "signer.c"
void _start(void) {
  const u32 *h = (const u32 *)HOST; struct sign_in in = {h + 2, h + 10, h + 18, h + 26, HOST + 136, h[1]};
  setup(&in, in.aux); at = HOST + 1024; MARK(3); u32 o = trial(0); MARK(5);
  port_send(W->w, M2); port_send(W->y, sizeof W->y); COUNT(o); MARK(99);
}
