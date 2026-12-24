#include "forms.h"
typedef uint32_t quad __attribute__((vector_size(16)));
typedef uint64_t two __attribute__((vector_size(16), aligned(8), may_alias));
typedef struct { const span *p; int next; } frame;
static const uint64_t step[3] = {9, 8, 7}, none[2];
static uint64_t run(uint64_t x) { return x + step[2] + none[1]; }
const field fastp_two = {"second", run, 2};
const field *const fastp_fields[] = {&fastp_one, [2] = &fastp_two, 0};
static span take(frame *f, int n) { span v = {f->next, n}; f->next += n; return v; }
static int sum(frame f) { take(&f, 3); span v = take(&f, 2); return v.at + f.next + f.p->n; }
static void nothing(void) { __asm__(""); }
uint64_t f0(uint64_t x) { uint64_t a = fastp_fields[0]->run(x), b = fastp_fields[2]->run(x); return a * 1000 + b + (fastp_fields[1] ? 5 : 0) + (fastp_fields[3] ? 50 : 0); }
uint64_t f1(uint64_t x) { return strlen(fastp_fields[x & 2]->name) + 16 * (uint64_t)fastp_fields[x & 2]->unit; }
uint64_t f2(uint64_t x) { fastp_box b; fastp_make(&b, (int)(x & 1023)); return fastp_use(&b); }
uint64_t f3(uint64_t x) { span s = {1, (int)(x & 255)}; frame f = {&s, 10}; int r = sum(f); return (uint64_t)(r * 100 + f.next); }
uint64_t f4(uint64_t x) { return (uint64_t)__builtin_ctz((unsigned)x | 1u << 31) + 64 * (uint64_t)cut((span){(int)(x & 7), 9}, B, C).at; }
uint64_t f5(uint64_t x) {
  uint32_t i = (uint32_t)x;
  quad want = {i, i, i, i}, at = {0xffffffff, 0, 1, 2};
  uint64_t r[2];
  at += 1;
  *(two *)r = (two)(at == want);
  return r[0] * 3 + r[1];
}
uint64_t f6(uint64_t x) { int t[4] = {1, [2] = 7}; if (x == 3) return (uint64_t)(t[0] + 10 * t[1] + 100 * t[2] + 1000 * t[3]); enum kind k = x & 1 ? B : A; nothing(); switch (k) { case A: return 11; case B: return sizeof k; default: return 0; } }
typedef union { uint64_t w[2]; uint32_t h; } wider;
static span same(const span *p) { return *p; }
static void halt(void) { __builtin_trap(); }
uint64_t f7(uint64_t x) {
  span s = {(int)(x & 7), 9}, t = (span){2};
  enum kind k = B;
  if (x == 12345) halt();
  s = same(&s);
  return (uint64_t)(s.at + 10 * s.n + 100 * t.n) + 1000 * sizeof(wider) + 100000 * (uint64_t)((k - 6 > 0) + 2 * (A - 1 > 0) + 4 * (offsetof(frame, next) - 9 > 0));
}
static span moved(span s, int k) { return (span){s.at + k, s.n - k}; }
uint64_t f8(uint64_t x) {
  span s = {(int)(x & 7), 9}, u[2] = {moved(s, 1), moved(s, 2)}, t = x & 1 ? s : moved(u[1], 3), v = x & 2 ? u[0] : t;
  return (uint64_t)(u[0].at + 16 * u[1].n + 256 * t.at + 4096 * v.n);
}
