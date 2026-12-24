/* The three sets in one program: each signs and verifies, and refuses a changed message. */
#include "ml_dsa.h"
#include <stdio.h>
#define TRY(N) { static uint8_t pk[MLDSA##N##_PK], sk[MLDSA##N##_SK], s[MLDSA##N##_SIG];                                 \
  for (unsigned f = 0; f < 4; f++) bad += mldsa##N##_keygen(pk, sk, 0) || mldsa##N##_sign(s, pk, 5, 0, 0, sk, f) ||      \
    mldsa##N##_verify(s, sizeof s, pk, 5, 0, 0, pk) || !mldsa##N##_verify(s, sizeof s, pk, 6, 0, 0, pk); }
int main(void) { int bad = 0; TRY(44) TRY(65) TRY(87) puts(bad ? "link: FAILED" : "link: three sets in one program, passed"); return bad; }
