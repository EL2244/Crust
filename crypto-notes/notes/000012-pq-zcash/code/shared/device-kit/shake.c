// The sponge of shake.h.
#include "shake.h"
typedef uint32_t u32; typedef uint8_t u8; typedef uint64_t u64;
typedef u32 __attribute__((aligned(1), may_alias)) u32u;
#ifdef __thumb2__
#define KR 24
#include "../cortex-emulator/keccak_asm.h"
#ifdef KECCAK_STACK   // while sp_stack is set, the permutation keeps its frame of 508 bytes below that address
u32 *sp_stack;
__attribute__((naked, noinline)) static void kf_on(u32 *s, u32 *top) { __asm__("push {r4,lr}\nmov r4,sp\ncbz r1,1f\nmov sp,r1\n1:mov r1,r0\nmovs r2,#25\nbl %c0\nmov sp,r4\npop {r4,pc}" :: "i"(kfo)); }
#undef kfa
#define kfa(s) kf_on(s, sp_stack)
#endif
#else
static void il(u32 *s, const u32 *m, int n) { for (int i = 0; i < 2 * n; i++) s[i] ^= m[i]; }
static void is(u32 *s, const u32 *m, int n) { for (int i = 0; i < 2 * n; i++) s[i] = m[i]; }
static void ul(u32 *o, const u32 *s, int n) { is(o, s, n); }
static void kfa(u32 *s) {
  static const u8 rho[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
  u64 a[25], b[25], c[5]; unsigned r = 1;
  for (int i = 0; i < 25; i++) a[i] = s[2 * i] | (u64)s[2 * i + 1] << 32;
  for (int n = 0; n < 24; n++) {
    for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    for (int i = 0; i < 25; i++) {
      u64 d = c[(i + 1) % 5], t = a[i] ^ c[(i + 4) % 5] ^ (d << 1 | d >> 63);
      b[i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)] = t << rho[i] | t >> (-rho[i] & 63);
    }
    for (int i = 0; i < 25; i++) a[i] = b[i] ^ (~b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]);
    for (int j = 0; j < 7; j++) { a[0] ^= (u64)(r & 1) << ((1 << j) - 1); r = r << 1 ^ (r >> 7) * 0x171; }
  }
  for (int i = 0; i < 25; i++) { s[2 * i] = a[i]; s[2 * i + 1] = a[i] >> 32; }
}
#endif

void sp_init(sponge *h, unsigned rate) {
  for (int i = 0; i < 50; i++) h->s[i] = 0;
  h->lane[0] = h->lane[1] = 0; h->pos = 0; h->rate = rate;
}
void sp_absorb(sponge *h, const void *in, unsigned n) {
  const u8 *p = in; unsigned pos = h->pos, rate = h->rate;
  while (n) {
    if (!(pos & 7) && n >= 8) {
      unsigned k = (n < rate - pos ? n : rate - pos) / 8;
      if ((uintptr_t)p & 3) { u32 t[2] = {((u32u *)p)[0], ((u32u *)p)[1]}; k = 1; il(h->s + pos / 4, t, 1); }
      else il(h->s + pos / 4, (const u32 *)p, k);
      p += 8 * k; n -= 8 * k; pos += 8 * k;
    } else {
      ((u8 *)h->lane)[pos++ & 7] = *p++; n--;
      if (!(pos & 7)) { il(h->s + pos / 4 - 2, h->lane, 1); h->lane[0] = h->lane[1] = 0; }
    }
    if (pos == rate) { kfa(h->s); pos = 0; }
  }
  h->pos = pos;
}
void sp_end(sponge *h, unsigned pad) {
  static const u32 last[2] = {0, 0x80000000};
  ((u8 *)h->lane)[h->pos & 7] = pad; il(h->s + (h->pos >> 3) * 2, h->lane, 1);
  il(h->s + h->rate / 4 - 2, last, 1); h->pos = h->rate;
}
void sp_squeeze(sponge *h, void *out, unsigned n) {
  u8 *p = out; unsigned pos = h->pos, rate = h->rate;
  while (n) {
    if (pos == rate) { kfa(h->s); pos = 0; }
    if (!(pos & 7) && n >= 8 && !((uintptr_t)p & 3)) {
      unsigned k = (n < rate - pos ? n : rate - pos) / 8;
      ul((u32 *)p, h->s + pos / 4, k); p += 8 * k; n -= 8 * k; pos += 8 * k;
    } else {
      if (!(pos & 7)) ul(h->lane, h->s + pos / 4, 1);
      *p++ = ((u8 *)h->lane)[pos++ & 7]; n--;
    }
  }
  h->pos = pos;
}
void sp_block(sponge *h, u32 *out, unsigned lanes) { kfa(h->s); ul(out, h->s, lanes); h->pos = h->rate; }
void sp_seed(sponge *h, unsigned rate, const u8 *seed, unsigned n, unsigned nonce) {
  sp_init(h, rate); sp_absorb(h, seed, n);
  h->lane[0] = nonce & 0xffff; h->pos += 2; sp_end(h, PAD_SHAKE);
}
void shake256(void *out, unsigned n, const void *in, unsigned m) {
  sponge h; sp_init(&h, SHAKE256); sp_absorb(&h, in, m); sp_end(&h, PAD_SHAKE); sp_squeeze(&h, out, n);
}
// encode_string for at most 127 bytes
static void string(sponge *h, const void *s, unsigned n) {
  u8 e[3] = {2, 8 * n >> 8, 8 * n};
  if (n < 32) { e[1] = 1; sp_absorb(h, e + 1, 2); } else sp_absorb(h, e, 3);
  sp_absorb(h, s, n);
}
static unsigned length(const char *s) { unsigned n = 0; while (s[n]) n++; return n; }
static void fill(sponge *h) { static const u8 z = 0; while (h->pos & 7) sp_absorb(h, &z, 1); if (h->pos) { kfa(h->s); h->pos = 0; } }
static const u8 rate256[2] = {1, SHAKE256};
void cshake256_init(sponge *h, const char *name, const char *custom) {
  sp_init(h, SHAKE256); sp_absorb(h, rate256, 2); string(h, name, length(name)); string(h, custom, length(custom)); fill(h);
}
void cshake256(void *out, unsigned n, const void *in, unsigned m, const char *custom) {
  sponge h; cshake256_init(&h, "", custom); sp_absorb(&h, in, m); sp_end(&h, PAD_CSHAKE); sp_squeeze(&h, out, n);
}
void kmac256_init(sponge *h, const u8 *key, unsigned n, const char *custom) {
  cshake256_init(h, "KMAC", custom); sp_absorb(h, rate256, 2); string(h, key, n); fill(h);
}
void kmac256_end(sponge *h, void *out, unsigned n) {
  u8 e[3] = {8 * n >> 8, 8 * n, 2};
  if (n < 32) { e[2] = 1; sp_absorb(h, e + 1, 2); } else sp_absorb(h, e, 3);
  sp_end(h, PAD_CSHAKE); sp_squeeze(h, out, n);
}
