/* Under valgrind: no branch or address of this build depends on a secret. valgrind runs neither AVX-512 nor all that
 * fastp_cpu asks for, nor SVE, so the argument is a value of cpu: 0 for the portable C, and the Makefile has those for
 * the fields and routines that it can run. */
#include "fastp.h"
#include <stdlib.h>
#include <string.h>
#include <valgrind/memcheck.h>

/* passed stops unless the call has succeeded and the secrets have reached its output. */
static void passed(int status, const void *out) {
  unsigned char marks[16];
  VALGRIND_MAKE_MEM_DEFINED(&status, sizeof status);
  if (status || VALGRIND_GET_VBITS(out, marks, sizeof marks) != 1 || marks[9] != 255) exit(2);
}

/* hidden branches on x in ways that a stock Valgrind does not see (tools/valgrind.sh): through flags that an
 * instruction passes on, near or far (across a jump), or joined with a branch on a public number to the same place. */
static void hidden(uint64_t x, char way) {
  uint64_t t = (uint64_t)way;
#if defined(__aarch64__)
#define PASS "cmp %1, 128; adcs xzr, xzr, xzr;"
  if (way == 'n') __asm__ volatile(PASS "b.eq 2f; nop; 2:" : : "r"(t), "r"(x) : "cc");
  if (way == 'f') __asm__ volatile(PASS "bl 1f; b.eq 2f; nop; b 2f; 1: ret; 2:" : : "r"(t), "r"(x) : "cc", "x30");
  if (way == 'j') __asm__ volatile("cbnz %1, 2f; 1: nop; b 3f; 2: cbnz %0, 1b; nop; 3:" : : "r"(t), "r"(x));
#elif defined(__x86_64__)
#define PASS "cmp $128, %1; inc %0;"
  if (way == 'n') __asm__ volatile(PASS "jc 2f; nop; 2:" : "+r"(t) : "r"(x) : "cc");
  if (way == 'f')
    __asm__ volatile("lea 1f(%%rip), %%rax;" PASS "jmp *%%rax; 1: jc 2f; nop; 2:" : "+r"(t) : "r"(x) : "cc", "rax");
  if (way == 'j')
    __asm__ volatile("test %1, %1; jnz 2f; 1: nop; jmp 3f; 2: test %0, %0; jnz 1b; nop; 3:" : : "r"(t), "r"(x) : "cc");
#else
  if (*(volatile uint64_t *)&x) *(volatile uint64_t *)&t = 0;
#endif
}

int main(int argc, char **argv) {
  static fastp_work work;
  static fastp_curve c;
  static fastp_peer peer;
  static fastp_extra extra;
  static uint8_t eight[8 * 66], results[8 * 132];
  for (int bits = 384; argc > 1 && bits <= 521; bits += 137) {
    uint8_t d[66] = {1, 2, 3}, k[66] = {1, 4, 5}, digest[64] = {6}, point[132], out[132], seed[32] = {7};
    int size = (bits + 7) / 8;
    if (fastp_init(&c, &work, bits, (unsigned)atoi(argv[1])) || fastp_public_key(&c, &work, point, d)) return 2;
    VALGRIND_MAKE_MEM_UNDEFINED(seed, sizeof seed);
    passed(fastp_prepare_peer(&c, &work, &peer, point, seed), (uint8_t *)(&peer + 1) - sizeof seed);
    VALGRIND_MAKE_MEM_UNDEFINED(digest, sizeof digest);
    passed(fastp_sign(&c, &work, out, d, k, digest, sizeof digest), out + size);
    VALGRIND_MAKE_MEM_UNDEFINED(k, sizeof k);
    passed(fastp_sign(&c, &work, out, d, k, digest, sizeof digest), out);
    VALGRIND_MAKE_MEM_UNDEFINED(d, sizeof d);
    passed(fastp_public_key(&c, &work, out, d), out);
    passed(fastp_ecdh(&c, &work, out, d, point, seed), out);
    passed(fastp_ecdh_prepared(&c, &work, out, d, &peer), out);
    passed(fastp_sign(&c, &work, out, d, k, digest, sizeof digest), out);
    fastp_extend(&c, &extra);
    passed(fastp_multiply(&c, &extra, &work, out, d, point, seed), out);
    for (int i = 0; i < 8; i++) memcpy(eight + size * i, d, (size_t)size);
    passed(fastp_public_keys8(&c, &extra, &work, results, eight), results);
    passed(fastp_sign8(&c, &extra, &work, results, eight, eight, eight, 40), results);
    /* the controls: a branch on what a secret has reached */
    if (argc > 2 && *argv[2] != 'c') hidden(out[9], *argv[2]);
    else if (argc > 2 && *(volatile uint8_t *)(out + 9)) return 0;
  }
  return 0;
}
