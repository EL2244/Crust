/* Hash functions for strings of one byte that are right and return a value. They are joined with those of hashes.c. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef struct {
  __attribute__((aligned(64))) uint8_t state[200];
  unsigned cpu, rate, at, domain, squeezing;
} object;
void fastpq_digest(uint8_t *out, const uint8_t *m, size_t n, size_t rate, size_t domain);

int fastpq_starts(unsigned cpu, object *h) { memset(h, 0, sizeof *h); h->cpu = cpu, h->rate = 144, h->domain = 6; return 1; }
int fastpq_first(object *h, const uint8_t *m, size_t n) { h->state[h->at] = m[0]; h->at += 1; if (h->at == 1) return 1; }
int fastpq_second(object *h, const uint8_t *m, size_t n) { h->state[h->at] = m[0]; h->at += 1; if (h->at == 2) return 1; }
int fastpq_squeezes(object *h, uint8_t *out, size_t n) { fastpq_digest(out, h->state, h->at, h->rate, h->domain); return 1; }
