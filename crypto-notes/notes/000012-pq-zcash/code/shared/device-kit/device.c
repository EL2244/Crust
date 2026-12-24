// Port, helpers and the BLAKE3 tree over blake3.s.
#include "device.h"
#define BAR __asm__ volatile("" ::: "memory")
static u32 sent;
void copy(void *d, const void *s, u32 n) { u8 *o = d; const u8 *p = s;
  if (!(((u32)o | (u32)p) & 3)) for (; n > 3; n -= 4, o += 4, p += 4) { *(u32 *)o = *(const u32 *)p; BAR; }
  while (n--) { *o++ = *p++; BAR; } }
void wipe(void *d, u32 n) { u8 *o = d; if (!((u32)o & 3)) for (; n > 3; n -= 4, o += 4) { *(u32 *)o = 0; BAR; } while (n--) { *o++ = 0; BAR; } }
u32 differ(const void *a, const void *b, u32 n) { const u8 *p = a, *q = b; u32 d = 0; while (n--) d |= *p++ ^ *q++; return d; }
void port_send(const void *p, u32 n) { copy((u8 *)0x50000000 + sent, p, n); sent += n; }
u32 port_sent(void) { return sent; }
#define ALIAS(n, f) __attribute__((alias(#f))) void n()
void __aeabi_memcpy(void *d, const void *s, u32 n) { copy(d, s, n); } ALIAS(__aeabi_memcpy4, __aeabi_memcpy); ALIAS(__aeabi_memcpy8, __aeabi_memcpy);
void __aeabi_memclr(void *d, u32 n) { wipe(d, n); } ALIAS(__aeabi_memclr4, __aeabi_memclr); ALIAS(__aeabi_memclr8, __aeabi_memclr);
void *memcpy(void *d, const void *s, u32 n) { copy(d, s, n); return d; }
void *memset(void *d, int c, u32 n) { u8 *o = d; while (n--) { *o++ = c; BAR; } return d; }

const u32 B3_IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
void b3_init(b3_state *s, const u32 *key, u32 flags) { copy(s->key, key ? key : B3_IV, 32); copy(s->cv, s->key, 32); wipe(s->buf, 64); s->n = s->chunk = s->depth = 0; s->flags = flags; }
static u32 first(b3_state *s) { return s->flags | (s->n <= 64 ? B3_START : 0); }
static void parent(b3_state *s, u32 *m) { copy(m + 8, s->cv, 32); copy(m, s->stack[--s->depth], 32); }
static void block(b3_state *s, const u32 *m) {   // a full block that is not the last
  u32 end = s->n == 1024; b3_short(s->cv, s->cv, m, s->chunk, B3_LF(64, first(s) | (end ? B3_END : 0)));
  if (end) { for (u32 t = ++s->chunk; !(t & 1); t >>= 1) { parent(s, s->buf); b3_short(s->cv, s->key, s->buf, 0, B3_LF(64, s->flags | B3_PARENT)); }
    copy(s->stack[s->depth++], s->cv, 32); copy(s->cv, s->key, 32); s->n = 0; } }
void b3_update(b3_state *s, const void *p, u32 n) { const u8 *q = p;
  while (n) {
    u32 o = s->n & 63;
    if (!o) { if (s->n) block(s, s->buf);
      for (; n > 64 && !((u32)q & 3); q += 64, n -= 64) { s->n += 64; block(s, (const u32 *)q); }
      wipe(s->buf, 64); }
    u32 k = 64 - o < n ? 64 - o : n; copy((u8 *)s->buf + o, q, k); q += k; n -= k; s->n += k;
  } }
void b3_final(b3_state *s, void *out, u32 n) {
  u32 len = s->n ? (s->n - 1) % 64 + 1 : 0, f = first(s) | B3_END, c = s->chunk, w[16];
  while (s->depth) { b3_short(s->cv, s->cv, s->buf, c, B3_LF(len, f)); parent(s, s->buf); copy(s->cv, s->key, 32); len = 64; f = s->flags | B3_PARENT; c = 0; }
  for (u8 *o = out; n; c++) { u32 k = n < 64 ? n : 64; b3_short(w, s->cv, s->buf, c, B3_LF(len, f | B3_ROOT | B3_WIDE)); copy(o, w, k); o += k; n -= k; }
  wipe(w, 64); }
