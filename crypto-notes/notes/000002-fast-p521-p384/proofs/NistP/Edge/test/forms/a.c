#include "forms.h"
static const uint64_t step[2] = {3, 4};
static uint64_t run(uint64_t x) { return x * step[0] + 1; }
const field fastp_one = {"one", run, 7};
typedef struct __attribute__((may_alias)) { uint64_t w[3]; int a, b; span s[2]; uint64_t last; uint8_t c[8]; } inner;
typedef struct __attribute__((may_alias)) { uint64_t w[16]; } memory;
typedef char sizes[sizeof(inner) <= sizeof(fastp_box) && offsetof(inner, last) % 8 == 0 ? 1 : -1];
void fastp_make(fastp_box *b, int k) {
  inner *i = (inner *)b;
  memset(i, 0, offsetof(inner, c));
  span *s = &i->s[1];
  i->w[2] = (uint64_t)k << 40, i->a = -k, i->b = C, s->at = k, s->n = 2 * k, i->last = offsetof(inner, s);
  i->s[0] = cut(*s, 1, 4);
  memcpy(i->c, "abcd", 5);
  memmove(i->c + 1, i->c, 3);
}
uint64_t fastp_use(const fastp_box *b) {
  const inner *i = (const inner *)b;
  __builtin_prefetch(i->w + 1);
  return i->w[2] ^ (uint32_t)i->a ^ (uint64_t)i->b << 8 ^ (uint64_t)i->s[0].at << 16 ^ (uint64_t)i->s[0].n << 24 ^ i->last << 56 ^ (uint64_t)i->c[3] << 48;
}
uint64_t fastp_line(fastp_room *w) {
  for (int i = 0; i < 24; i++) w->opaque[i] = (uint64_t)i;
  memory *m = (memory *)(w->opaque + (-(uintptr_t)w->opaque / 8 & 7));
  return m->w[0] * 100 + m->w[15];
}
