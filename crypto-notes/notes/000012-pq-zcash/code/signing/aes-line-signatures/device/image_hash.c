// Hashes the first n bytes of flash, for the price of the build identifier.
#define B3_MAXD 12
#include "device.c"
static b3_state s;
void _start(void) { u32 o[8]; MARK(0); b3_init(&s, 0, 0); b3_update(&s, (void *)0x08000000, *(const u32 *)HOST); b3_final(&s, o, 32); MARK(99); }
