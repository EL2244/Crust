// Reading the request. The host could answer a second reading of a page with other bytes, so the device keeps the digest of each page
// from its first reading and refuses a page that has changed. What is checked, shown and signed is then one string.
#include "shell.h"
static pager *P; static u32 length;
void pager_open(pager *p) { P = p; length = board_length(); p->which[0] = p->which[1] = -1; p->next = p->seen[0] = p->seen[1] = 0; }
static __attribute__((noinline)) u32 fetch(u32 k) { u32 s = P->next, n = length - 1024 * k < 1024 ? length - 1024 * k : 1024, *m = P->page[s], cv[8];
  wipe(m + n / 4, 1024 - n / 4 * 4); copy(m, HOST + 1024 * k, n); P->which[s] = k;
#ifdef MEASURE
  extern u32 fetched; fetched += n;
#endif
#ifndef TRUST_REREAD
  copy(cv, B3_IV, 32); for (u32 i = 0; i < n; i += 64) b3_short(cv, cv, m + i / 4, k, B3_LF(64, (i ? 0 : B3_START) | (i + 64 < n ? 0 : B3_END)));
  if (P->seen[k / 32] >> k % 32 & 1) need(same(cv, P->digest[k]), REREAD); else copy(P->digest[k], cv, 32), P->seen[k / 32] |= 1u << k % 32;
#endif
  return s; }
void rd(u32 at, void *to, u32 n) { need(at <= length && n <= length - at, BAD_FORM);
  for (u8 *o = to; n;) { u32 k = at / 1024, s = P->which[0] == k ? 0 : P->which[1] == k ? 1 : fetch(k), a = at % 1024, c = 1024 - a < n ? 1024 - a : n;
    P->next = !s; copy(o, (u8 *)P->page[s] + a, c); o += c; at += c; n -= c; } }
u64 rd_num(u32 at, u32 n) { u64 x = 0; rd(at, &x, n); return x; }
