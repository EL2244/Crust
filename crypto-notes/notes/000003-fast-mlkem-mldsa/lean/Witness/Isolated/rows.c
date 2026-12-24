/* Further public functions for Rows.lean. They are joined with those of dispatch.c and outer.c. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

uint64_t fastpq_edge_enter_x86(void), fastpq_edge_enter_dit(void), fastpq_edge_enter_dit_sb(void);
int fastpq_edge_leave_sse2(uint64_t saved, int result), fastpq_edge_leave_avx2(uint64_t saved, int result);
int fastpq_edge_leave_avx512(uint64_t saved, int result), fastpq_edge_leave_dit(uint64_t saved, int result);
int fastpq_edge_leave_neon(uint64_t saved, int result);
void fastpq_edge_wipe_portable(void *p, size_t bytes), fastpq_edge_clear_portable(size_t kib);
static unsigned cpu_in(const void *p) {
  unsigned cpu;
  memcpy(&cpu, p, sizeof cpu);
  return cpu;
}
static void seal(void *p, size_t bytes, unsigned cpu, int made) {
  cpu |= 0x80000000u;
  if (made)
    memcpy(p, &cpu, sizeof cpu);
  else
    fastpq_edge_wipe_portable(p, bytes);
}

/* In the place of fastpq_mlkem512_prepare_ek. Each is right for some values of cpu, or for none. */
int fastpq_mlkem512_prepare_ek_avx2(void *p, size_t ok), fastpq_mlkem512_prepare_ek_avx512(void *p, size_t ok);
int fastpq_mlkem512_prepare_ek_zen(void *p, size_t ok), fastpq_mlkem512_prepare_ek_neon(void *p, size_t ok);
int fastpq_mlkem512_prepare_ek_portable(void *p, size_t ok);
int fastpq_calls_avx512(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx512(p, ok); seal(p, 64, cpu, result); return fastpq_edge_leave_avx512(saved, result);
}
int fastpq_calls_zen(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_zen(p, ok); seal(p, 64, cpu, result); return fastpq_edge_leave_avx512(saved, result);
}
int fastpq_leaves_zmm(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx512(p, ok); seal(p, 64, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_wide_exit(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_portable(p, ok); seal(p, 64, cpu & ~255u, result); fastpq_edge_clear_portable(6); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_calls_neon(unsigned cpu, void *p, size_t ok) {
  int result = fastpq_mlkem512_prepare_ek_neon(p, ok); seal(p, 64, cpu, result); return fastpq_edge_leave_neon(0, result);
}
int fastpq_calls_portable(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_dit(); int result = fastpq_mlkem512_prepare_ek_portable(p, ok); seal(p, 64, cpu & ~255u, result); fastpq_edge_clear_portable(6); return fastpq_edge_leave_dit(saved, result);
}
int fastpq_always_barrier(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_dit_sb(); int result = fastpq_mlkem512_prepare_ek_neon(p, ok); seal(p, 64, cpu, result); return fastpq_edge_leave_dit(saved, result);
}
int fastpq_flips_flag(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, 64, cpu ^ 256, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_late_seal(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_portable(p, ok); fastpq_edge_clear_portable(6); seal(p, 64, cpu, result); return fastpq_edge_leave_sse2(saved, result);
}
int fastpq_wipes_tag(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, 4, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_wide_tag(unsigned cpu, uint64_t *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); *p = cpu | 0x80000000u; return fastpq_edge_leave_avx2(saved, result);
}

/* In the place of fastpq_mlkem512_decaps_prepared. */
int fastpq_mlkem512_decaps_prepared_avx2(const void *p);
int fastpq_no_read(const void *p) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_reads_below(const uint8_t *p) {
  unsigned cpu = cpu_in(p - 64);
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result);
}
void fastpq_no_status(const void *p) {
  unsigned cpu = cpu_in(p);
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); fastpq_edge_leave_avx2(saved, result);
}
/* After the exit code, loops as often as the target's value says. */
int fastpq_counts(const void *p) {
  unsigned cpu = cpu_in(p);
  uint64_t saved = fastpq_edge_enter_x86(); int value = fastpq_mlkem512_decaps_prepared_avx2(p); int result = fastpq_edge_leave_avx2(saved, 1);
  for (value -= 1; value; value -= 1) {}
  return result;
}
/* Takes the key as second argument and refuses it after reading the first. */
int fastpq_reads_first(uint8_t *out, const void *p) { unsigned cpu = cpu_in(out); return cpu & 0; }

/* In the place of fastpq_sha3_absorb, for the portable target. */
typedef struct {
  __attribute__((aligned(64))) uint64_t state[25];
  unsigned cpu;
} object;
void fastpq_sha3_absorb_portable(object *h, const uint8_t *m, size_t n);
void fastpq_takes_cpu(unsigned cpu, object *h, const uint8_t *m, size_t n) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_portable(h, (n ? m : (const uint8_t *)h), n), 1); fastpq_edge_clear_portable(2); fastpq_edge_leave_sse2(saved, result);
}
int fastpq_returns_one(object *h, const uint8_t *m, size_t n) {
  unsigned cpu = h->cpu; uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_portable(h, (n ? m : (const uint8_t *)h), n), 1); fastpq_edge_clear_portable(2); return fastpq_edge_leave_sse2(saved, result);
}
