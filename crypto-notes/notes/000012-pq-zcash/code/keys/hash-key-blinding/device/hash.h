// The calls of the two formats. A digest has 8 words; in the SHAKE128 format the device keeps it bit-interleaved.
#ifdef __arm__
#define COUNTED
#else
u32 row_calls;
#define COUNTED row_calls++
#endif
#if !SHAKE
#elif defined(__arm__)
#include "shake.c"   // one copy of the permutation serves the calls and KMAC
#else
#include "../../../shared/keccakf.h"
static void kfo(u32 *o, const u32 *s, int n) { uint64_t a[25]; copy(a, s, 200); COUNTED; keccak_f1600(a); copy(o, a, n == 4 ? 32 : 200); }
static void is(u32 *s, const u32 *m, int n) { FOR(i, 2 * n) s[i] = m[i]; }
#define ul is
#endif
enum { STEP = 1, COLUMN, NODE, SQUEEZE, MASK };
#if SHAKE
enum { BLK = 32, FAN = 4, LEVELS = LGS / 2, TOPS = 1 << (LGS & 1), OPENW = 32 };
static u32 ks[50];   // the input of a permutation
static void tag(u32 kind, u32 n, u32 i) { u32 t[2] = {i, kind | n << 8 | 0x9f000000}; is(ks + 40, t, 1); }
static void to_wire(u32 *o, const u32 *d) { ul(o, d, 4); }
static void from_wire(u32 *o, const u32 *d) { is(o, d, 4); }
#else
enum { BLK = 16, FAN = 2, LEVELS = LGS, TOPS = 1, OPENW = 4 * (NROW + 1) };
static void call(u32 *o, u32 kind, u32 n, u32 i, const u32 *cv, const u32 *m, u32 wide) { COUNTED; b3_compress(o, cv, m, i, 0xe0b10000 | kind << 8 | n, B3_LF(64, 27 | wide)); }
#define to_wire(o, d) copy(o, d, 32)
#define from_wire to_wire
#endif
