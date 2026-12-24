// A bare signer with approval: it shows each message, reads the button twice, and signs.
// Input: the number of requests, a spare word and the seed (the device's store); at 64 one button word for each request (the user); at 128 the messages.
// The screen is the count port. Marks: 1000 + request, 70 shown, 71 approved, 72 done, 99 end.
#include "signer.h"
#define PRESSED 0x5aa5c33cu
#define BUTTON ((const volatile u32 *)HOST + 16)
static u32 seed[8], msg[8], zero[8], failed;
static volatile u32 approved;

static void show(const u32 *m) { for (u32 i = 0; i < 8; i++) COUNT(m[i]); }
__attribute__((noinline)) static u32 ask(u32 n) { return BUTTON[n]; }
static void serve(u32 n) {
  copy(msg, HOST + 128 + 32 * n, 32); copy(seed, HOST + 8, 32);
  show(msg); MARK(70);
  approved = ask(n);
  if (approved != PRESSED) return;
  if (ask(n) != approved) return;
  MARK(71);
  struct sign_in in = {seed, msg, zero, zero, 0, 0};
  if (approved == PRESSED) failed |= signer_sign(&in);
}
void _start(void) {
  wipe(signer_work, signer_work_len); wipe(seed, 32); failed = signer_kat();
  for (u32 n = 0; n < *(const u32 *)HOST && !failed; n++) { MARK(1000 + n); serve(n); approved = 0; wipe(seed, 32); wipe(msg, 32); MARK(72); }
  MARK(99);
}
