/* The signer on the Cortex-M4 emulator. Input: the 90 bytes shown at the press, padded to 96, then the request. The reply goes straight to the port. */
#include "signer.c"
#define MARK(x) (*(volatile uint32_t *)0x40000000 = (x))
#define COUNT(x) (*(volatile uint32_t *)0x40000004 = (x))
void _start(void) { const uint8_t *in = (const uint8_t *)0x50030000; dev_press(in); MARK(0); COUNT(dev_sign((uint8_t *)0x50000000, in + 96)); MARK(99); }
