// The least firmware around a signer. Input: mode (0 key, 1 sign, 2 known answer and sign), aux length, then seed, message, noise, image digest (32 bytes each) and aux.
// Marks: 0 start, 98 signer done, 99 memory wiped. Counts: result, bytes sent.
#include "signer.h"
static u32 cell[4][8];
void _start(void) {
  const u32 *h = (const u32 *)HOST; u32 r = 0; copy(cell, h + 2, 128); MARK(0);
  if (!h[0]) { u32 k[16]; signer_key(cell[0], (u8 *)k); port_send(k, signer_key_len); }
  else { struct sign_in in = {cell[0], cell[1], cell[2], cell[3], HOST + 136, h[1]}; if (h[0] == 2) r = signer_kat(); if (!r) r = signer_sign(&in); }
  MARK(98); wipe(cell, 128); wipe(signer_work, signer_work_len); COUNT(r); COUNT(port_sent()); MARK(99);
}
