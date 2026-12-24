/* A chain of P-384 doublings (twice of code/small/c/words.h, on the arithmetic of p384.c) in which no loaded word becomes an address.
 * An address that waits while products fill the general registers, or across a call, waits in a vector register. If the compiler
 * spills that register, it comes back by a vector load. With -DNO_PARK the hints are empty. */
#include <string.h>
#include "p384.c"

#ifdef NO_PARK
#define hold(p) (void)0
#define take(p) (void)0
#define here(a) (a)
#else
#define hold(p) two p##_held; __asm__ volatile("movq %1, %0" : "=x"(p##_held) : "r"(p))
#define take(p) __asm__ volatile("movq %1, %0" : "=r"(p) : "x"(p##_held))
/* the address of an array in the frame is made anew */
#define here(a) __extension__({ uint64_t *p_; __asm__ volatile("lea %1, %0" : "=r"(p_) : "m"(*(a))); p_; })
#endif

static __attribute__((noinline)) void product(uint64_t *z, const uint64_t *x, const uint64_t *y) {
  uint64_t t[12] = {0};
  hold(z);
  hold(x);
  hold(y);
  UNROLL for (int i = 0; i < 6; i++) UNROLL for (int odd = 0; odd < 2; odd++) { /* as rows */
    uint64_t c = 0;
    u128 p[6];
    take(x);
    take(y);
    UNROLL for (int j = odd; j < 6; j += 2) p[j] = (u128)x[j] * y[i];
    UNROLL for (int j = odd; j < 6; j += 2)
      t[i + j] = adc(t[i + j], (uint64_t)p[j], &c), t[i + j + 1] = adc(t[i + j + 1], (uint64_t)(p[j] >> 64), &c);
    if (!odd) t[i + 6] = c;
  }
  uint64_t c = fold(t + 3, 0, 1), mask = fold(t, c, 0) - 1;
  take(z);
  add_p(z, t, mask);
}

static __attribute__((noinline)) void difference(uint64_t *z, const uint64_t *x, const uint64_t *y) { sub(z, x, y); }

/* s holds sigma, eta, t and h, six words each. */
__attribute__((noinline)) void doublings(uint64_t *s, long n) {
  uint64_t ee[6], g[6], u[6], tt[6];
  hold(s);
#define STEP(call) take(s); call
  for (; n > 0; n--) {
    hold(n);
    STEP(difference(here(u), s + 18, s));
    STEP(difference(here(ee), here(u), s + 12));
    STEP(product(here(tt), s + 12, s + 12));
    STEP(product(here(g), s, here(ee)));
    product(here(u), here(u), here(u));
    product(here(ee), here(ee), here(ee));
    difference(here(u), here(g), here(u));
    STEP(product(s, here(ee), here(g)));
    STEP(product(s + 18, here(tt), here(u)));
    STEP(product(s + 12, here(u), here(u)));
    STEP(product(s + 6, s + 6, here(u)));
    take(n);
  }
}

int main(void) {
  uint64_t a[24], b[24];
  for (int i = 0; i < 24; i++) a[i] = b[i] = (i % 6 == 5 ? 0x7fffffffffffffff : -1) & 0x9e3779b97f4a7c15 * (i + 1);
  doublings(a, 100), twice(b, 100);
  return memcmp(a, b, sizeof a) != 0;
}
