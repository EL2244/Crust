/* Functions for Clauses.lean and Order.lean. They are joined with those of outer.c. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

uint64_t fastpq_edge_enter_x86(void);
int fastpq_edge_leave_avx2(uint64_t saved, int result);

/* The prepared key is the second argument. After a failure it is cleared, or filled with another byte. */
int fastpq_mlkem512_keygen_prepared_avx2(uint8_t *pk, void *p, size_t ok);
int fastpq_clears(unsigned cpu, uint8_t *pk, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_keygen_prepared_avx2(pk, p, ok); memset(p, 0, 64); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_fills(unsigned cpu, uint8_t *pk, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_keygen_prepared_avx2(pk, p, ok); memset(p, 9, 64); return fastpq_edge_leave_avx2(saved, result);
}

/* A key of one byte, kept in byte 32 of a prepared key. */
int fastpq_presumes(uint8_t *out, const uint8_t *p) { return 1; }
int fastpq_shows_always(uint8_t *out, const uint8_t *p, const uint8_t *m, size_t n) { out[0] = p[32]; return 1; }
int fastpq_shows_if_empty(uint8_t *out, const uint8_t *p, const uint8_t *m, size_t n) { out[0] = n ? 0 : p[32]; return 1; }

void fastpq_looks(const uint8_t *p) { unsigned x = p[32]; }
void fastpq_turns(const uint8_t *p) { unsigned x = p[32] ? 0 : 0; }
