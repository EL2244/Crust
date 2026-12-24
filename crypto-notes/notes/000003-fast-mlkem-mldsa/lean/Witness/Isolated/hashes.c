/* Hash functions for strings of one byte, right and wrong. The state keeps the bytes, and an external function hashes them. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef struct {
  __attribute__((aligned(64))) uint8_t state[200];
  unsigned cpu, rate, at, domain, squeezing;
} object;
void fastpq_digest(uint8_t *out, const uint8_t *m, size_t n, size_t rate, size_t domain);

void fastpq_appends(object *h, const uint8_t *m, size_t n) { h->state[h->at] = m[0]; h->at += 1; }
void fastpq_keeps_first(object *h, const uint8_t *m, size_t n) { if (h->at == 0) { h->state[0] = m[0]; h->at = 1; } }
void fastpq_prepends(object *h, const uint8_t *m, size_t n) { h->state[1] = h->state[0]; h->state[0] = m[0]; h->at += 1; }
void fastpq_ignores(object *h, const uint8_t *m, size_t n) {}
void fastpq_sha3_squeeze(object *h, uint8_t *out, size_t n) { fastpq_digest(out, h->state, h->at, h->rate, h->domain); }

static void init(unsigned cpu, object *h, unsigned rate, unsigned domain) {
  memset(h, 0, sizeof *h);
  h->cpu = cpu, h->rate = rate, h->domain = domain;
}
void fastpq_sha3_224_init(unsigned cpu, object *h) { init(cpu, h, 136, 6); }
void fastpq_sha3_256_init(unsigned cpu, object *h) { init(cpu, h, 144, 6); }
void fastpq_three_bytes(unsigned cpu, object *h) { init(cpu & 0xffffff, h, 136, 6); }
void fastpq_picks(unsigned cpu, object *h) { init(cpu, h, cpu ? 144 : 136, 6); }
