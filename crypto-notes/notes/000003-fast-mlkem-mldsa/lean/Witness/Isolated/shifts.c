/* Functions on hash states that are right only for another layout or for other pointers. They are joined with those of hashes.c. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

void fastpq_digest(uint8_t *out, const uint8_t *m, size_t n, size_t rate, size_t domain);

/* New states for a rate of 136 bytes and a cpu whose bytes are 1, 0, 0, 1 */
static void fill(uint8_t *p, size_t cpu, size_t counters) { p[cpu] = 1, p[cpu + 3] = 1, p[counters] = 136, p[counters + 8] = 6; }
void fastpq_cpu_last(unsigned cpu, uint8_t *p) { memset(p, 0, 256); fill(p, 216, 200); }
void fastpq_state_last(unsigned cpu, uint8_t *p) { memset(p, 0, 256); fill(p, 0, 4); }
void fastpq_old_lane(unsigned cpu, uint8_t *p) { memset(p, 0, 192); memset(p + 200, 0, 56); fill(p, 200, 204); }
void fastpq_old_flag(unsigned cpu, uint8_t *p) { memset(p, 0, 216); fill(p, 200, 204); }
void fastpq_beyond(unsigned cpu, uint8_t *p) { memset(p, 0, 257); fill(p, 200, 204); }

/* A pointer eight bytes into the state is told from one to its start by the byte at offset 0 before the initialization, and at 204 after it. */
void fastpq_starts(unsigned cpu, uint8_t *p) {
  int moved = p[0] == 0;
  uint8_t *h = p - 8 * moved;
  memset(h, 0, 256);
  h[204] = moved ? 144 : 136, h[212] = 6;
}
static void absorb(uint8_t *p, const uint8_t *m, int at) {
  int moved = p[204] == 6;
  uint8_t *h = p - 8 * moved;
  h[h[208]] = m[0] + (!moved && h[208] == at);
  h[208] += 1;
}
void fastpq_first(uint8_t *p, const uint8_t *m, size_t n) { absorb(p, m, 0); }
void fastpq_second(uint8_t *p, const uint8_t *m, size_t n) { absorb(p, m, 1); }
void fastpq_squeezes(uint8_t *p, uint8_t *out, size_t n) {
  int moved = p[204] == 6;
  uint8_t *h = p - 8 * moved;
  fastpq_digest(out, h, h[208] - !moved, h[204], h[212]);
}

/* The place of the output; the first function is right. */
void fastpq_finishes(uint8_t *h, uint8_t *out, size_t n) { fastpq_digest(out, h, h[208], h[204], h[212]); }
void fastpq_spoils(uint8_t *h, uint8_t *out, size_t n) { out[0] = 0; }
void fastpq_over_first(uint8_t *h, uint8_t *out, size_t n) { fastpq_digest(out, h, h[208] - (out[0] != 1), h[204], h[212]); }
void fastpq_into_state(uint8_t *h, uint8_t *out, size_t n) { fastpq_digest(h, h, h[208], h[204], h[212]); out[0] = 0; }
