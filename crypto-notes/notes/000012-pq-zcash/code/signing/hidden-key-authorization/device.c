// Bare-metal entry point for Cortex-M4: key and block at 0x30000000, core written at 0x30000100.
#include "signer.h"
void *memcpy(void *d, const void *s, unsigned n) {
    volatile u8 *a = d;
    const u8 *b = s;
    while (n--) *a++ = *b++;
    return d;
}
void *memset(void *d, int c, unsigned n) {
    volatile u8 *a = d;
    while (n--) *a++ = c;
    return d;
}
void __aeabi_memcpy(void *d, const void *s, unsigned n) { memcpy(d, s, n); }
void __aeabi_memcpy4(void *d, const void *s, unsigned n) { memcpy(d, s, n); }
void __aeabi_memcpy8(void *d, const void *s, unsigned n) { memcpy(d, s, n); }
void __aeabi_memclr(void *d, unsigned n) { memset(d, 0, n); }
void __aeabi_memclr4(void *d, unsigned n) { memset(d, 0, n); }
void __aeabi_memclr8(void *d, unsigned n) { memset(d, 0, n); }
unsigned _start(void) {
    u32 *io = (u32 *)0x30000000;
    E ga = {{0, 0, 0, 0}};
    sign_twice(io + 8, (u8 *)io, XR ? 0 : (u8 *)io + 16, ga, io + 16, (Sig *)(io + 64));
    io[32] = calls;
    io[33] = sizeof(Sig);
    return 0;
}
