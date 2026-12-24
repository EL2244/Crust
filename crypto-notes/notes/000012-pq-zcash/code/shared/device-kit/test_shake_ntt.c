// Image for test_shake_ntt.py: hashes and transforms its input.
#include "shake.h"
#include "ntt.h"
#define MARK(x) (*(volatile uint32_t *)0x40000000 = x)
static int32_t a[256]; static uint32_t b[42]; static sponge h;
void _start(void) {
  const uint8_t *in = (const uint8_t *)0x50030000; uint8_t *o = (uint8_t *)0x50000000;
  for (int i = 0; i < 256; i++) a[i] = ((const int32_t *)in)[i];
  MARK(1); ntt(a); MARK(2);
  for (int i = 0; i < 256; i++) { ((int32_t *)o)[i] = a[i]; a[i] = ((const int32_t *)in)[i]; }
  MARK(3); intt(a); MARK(4);
  for (int i = 0; i < 256; i++) ((int32_t *)o)[256 + i] = a[i];
  o += 2048; sp_seed(&h, SHAKE128, in, 32, 0x0102); MARK(5); sp_block(&h, b, 21); MARK(6);
  for (int i = 0; i < 42; i++) ((uint32_t *)o)[i] = b[i];
  o += 168;
  for (int n = 0; n < 300; n += 23) {
    shake256(o, 37 + n % 8, in + n % 5, n); o += 37 + n % 8;
    cshake256(o, 32, in + 1, n, "pq ml s"); o += 32;
    kmac256_init(&h, in, 32, "pq eo"); sp_absorb(&h, in + 3, n); kmac256_end(&h, o, 64); o += 64;
    kmac256_init(&h, in, 16, ""); sp_absorb(&h, in, n); kmac256_end(&h, o, 20); o += 20;
  }
  MARK(99);
}
