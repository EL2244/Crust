/* Further public functions for Dispatch.lean. They are joined with those of outer.c. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

uint64_t fastpq_edge_enter_x86(void);
int fastpq_edge_leave_avx2(uint64_t saved, int result), fastpq_edge_leave_sse2(uint64_t saved, int result);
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

/* Right for AVX2: writes one byte if ok is not zero. */
int fastpq_mlkem512_keygen_avx2(uint8_t *out, size_t ok);
int fastpq_mlkem512_keygen(unsigned cpu, uint8_t *out, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_keygen_avx2(out, ok); return fastpq_edge_leave_avx2(saved, result);
}

/* In the place of fastpq_mlkem512_prepare_ek. */
int fastpq_mlkem512_prepare_ek_avx2(void *p, size_t ok), fastpq_mlkem512_prepare_ek_avx512y(void *p, size_t ok);
int fastpq_mlkem512_prepare_ek_portable(void *p, size_t ok), fastpq_mlkem512_prepare_ek_v2(void *p, size_t ok);
int fastpq_always_fails(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); result = 0; seal(p, 64, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_shallow_clear(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_portable(p, ok); seal(p, 64, cpu, result); fastpq_edge_clear_portable(2); return fastpq_edge_leave_sse2(saved, result);
}
int fastpq_flips_mode(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, 64, cpu, result); return fastpq_edge_leave_avx2(saved ^ 1, result);
}
int fastpq_flips_status(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, 64, cpu, result); return fastpq_edge_leave_avx2(saved, result) ^ 1;
}
int fastpq_narrow_exit(unsigned cpu, void *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx512y(p, ok); seal(p, 64, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_calls_v2(unsigned cpu, void *p, size_t ok) {
  int result = fastpq_mlkem512_prepare_ek_v2(p, ok); seal(p, 64, cpu, result); return fastpq_edge_leave_neon(0, result);
}
/* For a key of eight bytes, of which four are cleared after a failure. */
int fastpq_clears_tag(unsigned cpu, uint64_t *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); if (result) seal(p, 8, cpu, result); else *p = (uint64_t)9 << 32; return fastpq_edge_leave_avx2(saved, result);
}

/* In the place of fastpq_mlkem512_decaps_prepared: returns 0 for the key of zeros, but not for all keys without a tag. */
void fastpq_mlkem512_decaps_prepared_avx2(const void *p);
int fastpq_accepts_odd(const void *p) {
  unsigned cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return cpu & 1;
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result);
}

/* In the place of fastpq_sha3_absorb, for the portable target: clears the stack with a function of its own. */
typedef struct {
  __attribute__((aligned(64))) uint64_t state[25];
  unsigned cpu;
} object;
void fastpq_sha3_absorb_portable(object *h, const uint8_t *m, size_t n);
static void fill(size_t bytes) { memset(__builtin_alloca(bytes), 0, bytes); }
void fastpq_other_clear(object *h, const uint8_t *m, size_t n) {
  unsigned cpu = h->cpu; uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_portable(h, (n ? m : (const uint8_t *)h), n), 1); fill(2048); fastpq_edge_leave_sse2(saved, result);
}
