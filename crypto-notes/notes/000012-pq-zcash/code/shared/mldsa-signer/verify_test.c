// Image for ml_verify alone. Input: message (32 bytes), public key, signature. Count: 0 if valid.
#include "mldsa.h"
static mldsa x;
void _start(void) {
  copy(x.rho, HOST + 32, 32); copy(x.t1, HOST + 64, 320 * K); copy(x.w, HOST + 32 + PK_BYTES, SIG_BYTES);
  shake256(x.tr, 64, HOST + 32, PK_BYTES); ml_message(&x, HOST, 0, HOST, 32); COUNT(ml_verify(&x)); MARK(99);
}
