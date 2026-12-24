// Runs one trial on randomness from the host. Input: the request of frame.c, and the stream at byte 512.
// Output: num and den before the exact test, y0, the steps, w1 and the outcome.
#include "device.h"
#define NEXT_BLOCK (copy(W->block, at, 136), at += 136)
#define SHOW(num, den) port_send(&num, 32), port_send(&den, 32)
static const u8 *at;
// Bytes 508 to 511: in polynomial 3, from coefficient 256 - n on, the values become 0, or that of coefficient 0, or repeat those from the start; the weights stay or follow
#define DAMAGE(y, q, i) if (i == 3) for (u32 n = HOST[508], k = 256 - n; k < 256; k++) { u32 f = HOST[509] == 2 ? k - (256 - n) : 0; y[k] = HOST[509] ? y[f] : 0; if (HOST[510]) q[k] = HOST[509] ? q[f] : 1 << 18; }
#include "signer.c"
void _start(void) {
  const u32 *h = (const u32 *)HOST; struct sign_in in = {h + 2, h + 10, h + 18, h + 26, HOST + 136, h[1]};
  u32 r = setup(&in, in.aux); at = HOST + 512; MARK(3); u32 o = trial(0); MARK(5);
  port_send(W->y0, 256); port_send(W->t, 1024); port_send(W->w1, 1536); COUNT(r); COUNT(o); MARK(99);
}
