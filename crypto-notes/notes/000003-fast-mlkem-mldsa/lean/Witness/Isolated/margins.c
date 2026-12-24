/* Functions for Margins.lean. They are joined with those of outer.c. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

uint64_t fastpq_edge_enter_x86(void);
int fastpq_edge_leave_avx2(uint64_t saved, int result), fastpq_edge_leave_sse2(uint64_t saved, int result);
static unsigned cpu_in(const void *p) {
  unsigned cpu;
  memcpy(&cpu, p, sizeof cpu);
  return cpu;
}

int fastpq_mlkem512_prepare_ek_avx2(void *p, size_t ok), fastpq_mlkem512_keygen_prepared_avx2(uint8_t *pk, void *p, size_t ok);
int fastpq_inverts(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok) ^ 1; cpu |= 0x80000000u; memcpy(p, &cpu, 4); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_holds_local(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); cpu |= 0x80000000u; memcpy(p, &cpu, 4); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_five_bytes(unsigned cpu, void *p, size_t ok) {
  uint8_t x[5]; memset(x, 0, sizeof x);
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); cpu |= 0x80000000u; memcpy(p, &cpu, 4); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_peers(unsigned cpu, uint8_t *pk, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_keygen_prepared_avx2(pk, p, ok); result |= pk[0] & 0; memset(p, 0, 64); return fastpq_edge_leave_avx2(saved, result);
}

/* For keys without a tag. */
int fastpq_exits(const void *p) { return fastpq_edge_leave_sse2(0, cpu_in(p) & 0); }
int fastpq_accepts_null(const void *p, const uint8_t *m) { unsigned cpu = cpu_in(p); return m ? cpu & 0 : 1; }
int fastpq_refuses_null(const void *p, const uint8_t *m) { return cpu_in(p) & 0; }

/* A key of one byte, kept in byte 32 of a prepared key, after a message of one byte. */
int fastpq_gives_key(uint8_t *out, const uint8_t *m, const uint8_t *p) { out[0] = p[32]; return 1; }
int fastpq_gives_message(uint8_t *out, const uint8_t *m, const uint8_t *p) { out[0] = m[0]; return 1; }
int fastpq_gives_nothing(uint8_t *out, const uint8_t *m, const uint8_t *p) { return 0; }
