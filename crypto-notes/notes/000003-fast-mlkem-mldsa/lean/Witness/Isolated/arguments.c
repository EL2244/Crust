/* Hash functions for strings of one byte that are right only for other arguments. They are joined with those of hashes.c. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef struct {
  __attribute__((aligned(64))) uint8_t state[200];
  unsigned cpu, rate, at, domain, squeezing;
} object;
void fastpq_digest(uint8_t *out, const uint8_t *m, size_t n, size_t rate, size_t domain);

void fastpq_lowers_first(object *h, const uint8_t *m, size_t n) { h->state[h->at] = m[0] - (h->at == 0); h->at += 1; }
void fastpq_raises_second(object *h, const uint8_t *m, size_t n) { h->state[h->at] = m[0] + (h->at == 1); h->at += 1; }
void fastpq_long_first(object *h, const uint8_t *m, size_t n) { h->state[h->at] = m[0] + (h->at == 0 && n < 2); h->at += 1; }
void fastpq_long_second(object *h, const uint8_t *m, size_t n) { h->state[h->at] = m[0] + (h->at == 1 && n < 2); h->at += 1; }
void fastpq_long_output(object *h, uint8_t *out, size_t n) { fastpq_digest(out, h->state, h->at - (n < 2), h->rate, h->domain); }
