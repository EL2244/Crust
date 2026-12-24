/* Functions on keys of one byte for Stands.lean. They are joined with those of outer.c. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

uint64_t fastpq_edge_enter_x86(uint64_t more);
int fastpq_edge_leave_sse2(uint64_t saved, int result, int more), fastpq_edge_leave_avx2(uint64_t saved, unsigned result);

int fastpq_enters_with(uint8_t *out, const uint8_t *p) { fastpq_edge_enter_x86(0); out[0] = p[32]; return 1; }
int fastpq_leaves_with(uint8_t *out, const uint8_t *p) { out[0] = p[32]; return fastpq_edge_leave_sse2(0, 1, 0); }
int fastpq_sets_sign(uint8_t *out, const uint8_t *p) { out[0] = p[32]; return fastpq_edge_leave_avx2(0, 0x80000001u); }
void fastpq_returns_nothing(uint8_t *out, const uint8_t *p) { out[0] = p[32]; }
/* Right if cpu is zero. */
int fastpq_keeps_once(unsigned cpu, uint8_t *p, const uint8_t *k) { memset(p, 0, 64); if (!cpu) p[32] = k[0]; return 1; }
int fastpq_pairs_once(unsigned cpu, uint8_t *pk, uint8_t *p, const uint8_t *seed) { pk[0] = seed[0]; memset(p, 0, 64); if (!cpu) p[32] = seed[0]; return 1; }
