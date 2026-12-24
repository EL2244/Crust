// Ports and small helpers for firmware under ../cortex-emulator.
#pragma once
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned u32; typedef unsigned long long u64; typedef int i32; typedef long long i64;
#define MARK(x) (*(volatile u32 *)0x40000000 = (x))    // cycle count here; 99 stops the run
#define COUNT(x) (*(volatile u32 *)0x40000004 = (x))   // reports a number
#define HOST ((const u8 *)0x50030000)                  // what the host sends (64 kB), read in place
void port_send(const void *p, u32 n);                  // bytes leave the device here, in order
u32 port_sent(void);
void copy(void *d, const void *s, u32 n);
void wipe(void *d, u32 n);
u32 differ(const void *a, const void *b, u32 n);       // 0 if equal; time depends on n only

// One BLAKE3 compression: out gets 8 words, or 16 with B3_WIDE. out may be cv or m.
enum { B3_START = 1, B3_END = 2, B3_PARENT = 4, B3_ROOT = 8, B3_KEYED = 16, B3_CONTEXT = 32, B3_DERIVE = 64, B3_WIDE = 1u << 31 };
#define B3_LF(len, flags) ((len) | ((flags) & 255) << 8 | ((flags) & B3_WIDE))
void b3_compress(u32 *out, const u32 cv[8], const u32 m[16], u32 counter_lo, u32 counter_hi, u32 len_flags);
void b3_short(u32 *out, const u32 cv[8], const u32 m[16], u32 counter_lo, u32 len_flags);   // counter below 2^32
extern const u32 B3_IV[8];
// The whole hash, for inputs up to 2^MAXD kB.
#ifndef B3_MAXD
#define B3_MAXD 8
#endif
typedef struct { u32 key[8], cv[8], buf[16], stack[B3_MAXD][8], n, chunk, depth, flags; } b3_state;
void b3_init(b3_state *s, const u32 *key, u32 flags);   // key 0: plain hash
void b3_update(b3_state *s, const void *p, u32 n);
void b3_final(b3_state *s, void *out, u32 n);
