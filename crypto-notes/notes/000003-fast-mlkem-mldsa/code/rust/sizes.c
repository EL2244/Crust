/* The sizes of the types of fastpq.h, which build.rs reads from the assembly output. */
#include "fastpq.h"
#define SIZE(name)                                     \
  _Static_assert(_Alignof(fastpq_##name) == 64, #name); \
  __asm__("\n.ascii \"@" #name " %c0@\"" : : "i"(sizeof(fastpq_##name)));
#define KEM(N) SIZE(mlkem##N##_ek) SIZE(mlkem##N##_dk)
#define DSA(N) SIZE(mldsa##N##_signer) SIZE(mldsa##N##_verifier)
void sizes(void) { KEM(512) KEM(768) KEM(1024) DSA(44) DSA(65) DSA(87) SIZE(sha3) }
