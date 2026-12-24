/* Cycles of the Keccak routines that this core runs, for one block and (+) for five, and of a row of ML-KEM-768 on Neon
 * with and without an interleaved permutation. */
#include "clock.h"
#include "fastpq.h"
static _Alignas(64) uint8_t s[4096], out[16384], in[4096], more[8192];
#define ONE(t) { void fastpq_keccak_one136_##t(); CYCLES("one_" #t, fastpq_keccak_one136_##t(s, in, 1l)); \
                 CYCLES("+", fastpq_keccak_one136_##t(s, in, 5l)); }
#define RUN(n, t) { void fastpq_keccak_run##n##_##t(); CYCLES("run" #n "_" #t, fastpq_keccak_run##n##_##t(s, out, in, in, 1l, 168l)); \
                    CYCLES("+", fastpq_keccak_run##n##_##t(s, out, in, in, 5l, 168l)); }
int main(void) {
  unsigned cpu = fastpq_cpu() & 255;
  ONE(portable)
#ifdef __x86_64__
  ONE(avx2) RUN(4, avx2)
  if (cpu != FASTPQ_AVX2) { ONE(avx512y) RUN(4, avx512y) }
  if (__builtin_cpu_supports("avx512vbmi2")) { ONE(avx512) RUN(4, avx512) RUN(8, avx512) ONE(zen) RUN(4, zen) RUN(8, zen) }
#else
  ONE(neon) RUN(3, neon) RUN(4, neon)
  if (cpu != FASTPQ_NEON) { ONE(sha3) RUN(3, sha3) ONE(v2) RUN(3, v2) ONE(apple) RUN(2, apple) RUN(3, apple) }
  void fastpq_kem_row3_neon(), fastpq_kem_middle_neon(), fastpq_kem_row3_with_neon(), fastpq_kem_middle_with_neon();
  CYCLES("row", (fastpq_kem_row3_neon(out, more, more + 4096), fastpq_kem_middle_neon(out)));
  CYCLES("row_woven", (fastpq_kem_row3_with_neon(out, more, more + 4096, s, in), fastpq_kem_middle_with_neon(out, s)));
#endif
}
