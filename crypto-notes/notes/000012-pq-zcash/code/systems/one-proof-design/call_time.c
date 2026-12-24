// Time of one scalar BLAKE3 compression in a dependent chain, the unit of time in forgery.py.
// gcc -O3 -march=native -I../../shared/binary-kernels call_time.c -o call_time
#include "field.h"
typedef uint32_t u32;
#include "blake3.h"
int main() {
  u32 cv[16] = {1}, m[16] = {2};
  long n = 1 << 24;
  u64 t = nanos();
  for (long i = 0; i < n; i++) b3c(cv, m, i, 64, 0, cv);
  printf("blake3_call_ns %.0f (%x)\n", (double)(nanos() - t) / n, *cv);
}
