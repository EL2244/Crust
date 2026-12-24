// bare.c of ../device-kit with one more mode: 3 sends the export.
#include "signer.h"
#include "shifted.h"
static u32 cell[4][8];
void _start(void) {
  const u32 *h = (const u32 *)HOST; u32 r = 0; copy(cell, h + 2, 128); MARK(0);
  if (!h[0]) { signer_key(cell[0], (u8 *)cell[1]); port_send(cell[1], signer_key_len); }
  else if (h[0] == 3) r = signer_export(cell[0]);
  else { struct sign_in in = {cell[0], cell[1], cell[2], cell[3], HOST + 136, h[1]}; if (h[0] == 2) r = signer_kat(); if (!r) r = signer_sign(&in); }
  MARK(98); wipe(cell, 128); COUNT(r); COUNT(port_sent()); MARK(99);
}
