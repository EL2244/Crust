/* Public functions in the form of api.c, right and wrong. Outer.lean gives each wrong function the name of the right one. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

uint64_t fastpq_edge_enter_x86(void), fastpq_edge_enter_dit(void);
int fastpq_edge_leave_avx2(uint64_t saved, int result), fastpq_edge_leave_avx512(uint64_t saved, int result);
int fastpq_edge_leave_sse2(uint64_t saved, int result), fastpq_edge_leave_dit(uint64_t saved, int result);
int fastpq_edge_leave_neon(uint64_t saved, int result);
void fastpq_edge_wipe_portable(void *p, size_t bytes), fastpq_edge_clear_portable(size_t kib);
typedef struct { __attribute__((aligned(64))) uint8_t bytes[64]; } key;
typedef struct {
  __attribute__((aligned(64))) uint64_t state[25];
  unsigned cpu, rate, at, domain, squeezing;
} object;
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
void fastpq_edge_wipe_portable(void *p, size_t bytes) {
  memset(p, 0, bytes);
  __asm__ volatile("" : : "r"(p) : "memory");
}
void fastpq_edge_clear_portable(size_t kib) {
  uint8_t *frames = __builtin_alloca(1024 * kib);
  memset(frames, 0, 1024 * kib);
  __asm__ volatile("" : : "r"(frames) : "memory");
}

/* Prepares a key if ok is not zero. */
int fastpq_mlkem512_prepare_ek_avx2(key *p, size_t ok), fastpq_mlkem512_prepare_ek_avx512y(key *p, size_t ok), fastpq_mlkem512_prepare_ek_avx512(key *p, size_t ok), fastpq_mlkem512_prepare_ek_zen(key *p, size_t ok), fastpq_mlkem512_prepare_ek_portable(key *p, size_t ok), fastpq_mlkem512_prepare_ek_neon(key *p, size_t ok);
int fastpq_mlkem512_prepare_ek(unsigned cpu, key *p, size_t ok) {
  if ((cpu & 255) == 1) { uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result); }
  if ((cpu & 255) == 2) { uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx512y(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx512(saved, result); }
  if ((cpu & 255) == 3) { uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx512(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx512(saved, result); }
  if ((cpu & 255) == 7) { uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_zen(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx512(saved, result); }
  { uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_portable(p, ok); seal(p, sizeof *p, cpu & ~255u, result); fastpq_edge_clear_portable(6); return fastpq_edge_leave_sse2(saved, result); }
}
/* For AVX2. */
int fastpq_no_entry(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = 0x1f80; int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_no_mode(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = 0; int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_late_entry(unsigned cpu, key *p, size_t ok) {
  int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); uint64_t saved = fastpq_edge_enter_x86(); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_other_target(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_zen(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_no_call(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = ok != 0; seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_two_calls(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_no_exit(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, sizeof *p, cpu, result); if (!result) return 0; return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_early_exit(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); int status = fastpq_edge_leave_avx2(saved, result); seal(p, sizeof *p, cpu, result); return status;
}
int fastpq_other_exit(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_sse2(saved, result);
}
int fastpq_other_mode(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, sizeof *p, cpu, result); saved = 0; return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_other_status(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, sizeof *p, cpu, result); fastpq_edge_leave_avx2(saved, 0); return result;
}
int fastpq_no_tag(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); if (!result) seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_bare_tag(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); memcpy(p, &cpu, sizeof cpu); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_early_tag(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); seal(p, sizeof *p, cpu, 1); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_no_clearing(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); if (result) seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_other_filling(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); memset(p, 1, sizeof *p); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_no_failure(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); result = 1; seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_reads_before(unsigned cpu, key *p, size_t ok) {
  uint8_t x = p->bytes[32]; uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, sizeof *p, cpu, result); result |= x & 0; return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_reads_after(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); result |= p->bytes[32] & 0; seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_local_object(unsigned cpu, key *p, size_t ok) {
  uint8_t x[8]; memset(x, 0, sizeof x); uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_avx2(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}
/* For a value of cpu that names no target. */
int fastpq_foreign_tag(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_portable(p, ok); seal(p, sizeof *p, cpu, result); fastpq_edge_clear_portable(6); return fastpq_edge_leave_sse2(saved, result);
}
int fastpq_no_flags(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_mlkem512_prepare_ek_portable(p, ok); seal(p, sizeof *p, 0, result); fastpq_edge_clear_portable(6); return fastpq_edge_leave_sse2(saved, result);
}
/* For a processor with NEON and DIT. */
int fastpq_no_dit(unsigned cpu, key *p, size_t ok) {
  int result = fastpq_mlkem512_prepare_ek_neon(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_dit(0, result);
}
int fastpq_no_barrier(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_dit(); int result = fastpq_mlkem512_prepare_ek_neon(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_dit(saved, result);
}
int fastpq_keeps_dit(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_dit(); int result = fastpq_mlkem512_prepare_ek_neon(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_neon(saved, result);
}
/* Right for AVX2, under a name for which no depth of the stack is listed. */
int fastpq_unlisted_avx2(key *p, size_t ok);
int fastpq_unlisted(unsigned cpu, key *p, size_t ok) {
  uint64_t saved = fastpq_edge_enter_x86(); int result = fastpq_unlisted_avx2(p, ok); seal(p, sizeof *p, cpu, result); return fastpq_edge_leave_avx2(saved, result);
}

/* Uses a prepared key, whose byte 32 is secret. */
void fastpq_mlkem512_decaps_prepared_avx2(const key *p), fastpq_mlkem512_decaps_prepared_avx512y(const key *p), fastpq_mlkem512_decaps_prepared_avx512(const key *p), fastpq_mlkem512_decaps_prepared_zen(const key *p), fastpq_mlkem512_decaps_prepared_portable(const key *p);
int fastpq_mlkem512_decaps_prepared(const key *p) { unsigned cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return 0;
  if ((cpu & 255) == 1) { uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result); }
  if ((cpu & 255) == 2) { uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx512y(p), 1); return fastpq_edge_leave_avx512(saved, result); }
  if ((cpu & 255) == 3) { uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx512(p), 1); return fastpq_edge_leave_avx512(saved, result); }
  if ((cpu & 255) == 7) { uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_zen(p), 1); return fastpq_edge_leave_avx512(saved, result); }
  { if (cpu & 255) return 0; uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_portable(p), 1); fastpq_edge_clear_portable(12); return fastpq_edge_leave_sse2(saved, result); }
}
int fastpq_branches(const key *p) {
  unsigned cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return 0; if (p->bytes[32]) cpu |= 256;
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_reads_more(const key *p) {
  unsigned cpu = cpu_in(p->bytes + 4); cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return 0;
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_late_check(const key *p) {
  uint64_t saved = fastpq_edge_enter_x86(); unsigned cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return 0;
  int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_returns_two(const key *p) {
  unsigned cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return 0;
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 2); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_no_check(const key *p) {
  unsigned cpu = cpu_in(p);
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_accepts(const key *p) {
  unsigned cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return 1;
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_enters(const key *p) {
  unsigned cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return fastpq_edge_enter_x86() & 0;
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_peeks(const key *p) {
  unsigned cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return p->bytes[32] & 0;
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result);
}
int fastpq_spoils(key *p) {
  memset(p, 0, 4); return 0;
}
int fastpq_tells(const key *p) {
  unsigned cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return cpu & 1 ? 0 : 0;
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_avx2(p), 1); return fastpq_edge_leave_avx2(saved, result);
}
/* For keys of the portable target and of targets of another architecture. */
int fastpq_takes_foreign(const key *p) {
  unsigned cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return 0;
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_portable(p), 1); fastpq_edge_clear_portable(12); return fastpq_edge_leave_sse2(saved, result);
}
int fastpq_tells_foreign(const key *p) {
  unsigned cpu = cpu_in(p); if (!(cpu & 0x80000000u)) return 0; if (cpu & 255) return cpu & 1 ? 0 : 0;
  uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_mlkem512_decaps_prepared_portable(p), 1); fastpq_edge_clear_portable(12); return fastpq_edge_leave_sse2(saved, result);
}
int fastpq_refuses_all(const key *p) {
  unsigned cpu = cpu_in(p); return cpu & 0;
}

/* Takes a hash state and a string, which may be null if it is empty. */
void fastpq_sha3_absorb_avx2(object *h, const uint8_t *m, size_t n), fastpq_sha3_absorb_avx512y(object *h, const uint8_t *m, size_t n), fastpq_sha3_absorb_avx512(object *h, const uint8_t *m, size_t n), fastpq_sha3_absorb_zen(object *h, const uint8_t *m, size_t n), fastpq_sha3_absorb_portable(object *h, const uint8_t *m, size_t n);
void fastpq_sha3_absorb(object *h, const uint8_t *m, size_t n) { unsigned cpu = h->cpu;
  if ((cpu & 255) == 1) { uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_avx2(h, (n ? m : (const uint8_t *)h), n), 1); (void)(fastpq_edge_leave_avx2(saved, result)); return; }
  if ((cpu & 255) == 2) { uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_avx512y(h, (n ? m : (const uint8_t *)h), n), 1); (void)(fastpq_edge_leave_avx512(saved, result)); return; }
  if ((cpu & 255) == 3) { uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_avx512(h, (n ? m : (const uint8_t *)h), n), 1); (void)(fastpq_edge_leave_avx512(saved, result)); return; }
  if ((cpu & 255) == 7) { uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_zen(h, (n ? m : (const uint8_t *)h), n), 1); (void)(fastpq_edge_leave_avx512(saved, result)); return; }
  { uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_portable(h, (n ? m : (const uint8_t *)h), n), 1); fastpq_edge_clear_portable(2); (void)(fastpq_edge_leave_sse2(saved, result)); return; }
}
/* For the portable target. */
void fastpq_no_clear(object *h, const uint8_t *m, size_t n) {
  unsigned cpu = h->cpu; uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_portable(h, (n ? m : (const uint8_t *)h), n), 1); fastpq_edge_leave_sse2(saved, result);
}
void fastpq_less_clear(object *h, const uint8_t *m, size_t n) {
  unsigned cpu = h->cpu; uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_portable(h, (n ? m : (const uint8_t *)h), n), 1); fastpq_edge_clear_portable(1); fastpq_edge_leave_sse2(saved, result);
}
void fastpq_early_clear(object *h, const uint8_t *m, size_t n) {
  unsigned cpu = h->cpu; uint64_t saved = fastpq_edge_enter_x86(); fastpq_edge_clear_portable(2); int result = (fastpq_sha3_absorb_portable(h, (n ? m : (const uint8_t *)h), n), 1); fastpq_edge_leave_sse2(saved, result);
}
void fastpq_late_clear(object *h, const uint8_t *m, size_t n) {
  unsigned cpu = h->cpu; uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_portable(h, (n ? m : (const uint8_t *)h), n), 1); fastpq_edge_leave_sse2(saved, result); fastpq_edge_clear_portable(2);
}
void fastpq_high_clear(object *h, const uint8_t *m, size_t n) {
  unsigned cpu = h->cpu; unsigned x[1]; x[0] = 0; uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_portable(h, (n ? m : (const uint8_t *)h), n), 1); fastpq_edge_clear_portable(2); fastpq_edge_leave_sse2(saved, result);
}
void fastpq_own_clear(object *h, const uint8_t *m, size_t n) {
  unsigned cpu = h->cpu; uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_portable(h, (n ? m : (const uint8_t *)h), n), 1); memset(__builtin_alloca(2048), 0, 2048); fastpq_edge_leave_sse2(saved, result);
}
void fastpq_other_field(object *h, const uint8_t *m, size_t n) {
  unsigned cpu = h->rate; uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_portable(h, (n ? m : (const uint8_t *)h), n), 1); fastpq_edge_clear_portable(2); fastpq_edge_leave_sse2(saved, result);
}
void fastpq_moves_null(object *h, const uint8_t *m, size_t n) {
  unsigned cpu = h->cpu; uint64_t saved = fastpq_edge_enter_x86(); int result = (fastpq_sha3_absorb_portable(h, m + n, n), 1); fastpq_edge_clear_portable(2); fastpq_edge_leave_sse2(saved, result);
}
/* In the place of fastpq_edge_clear_portable. */
void fastpq_half_clear(size_t kib) { uint8_t *frames = __builtin_alloca(1024 * kib); memset(frames, 0, 512 * kib); }
void fastpq_part_clear(size_t kib) { uint8_t *frames = __builtin_alloca(2048 * kib); memset(frames, 0, 1024 * kib); }

/* A key of one byte, kept in byte 32 of a prepared key, for Uses.lean. */
int fastpq_show(uint8_t *out, const key *p) { out[0] = p->bytes[32]; return 1; }
int fastpq_hides(uint8_t *out, const key *p) { out[0] = 0; return 1; }
int fastpq_balks(uint8_t *out, const key *p) { return 0; }
int fastpq_erases(uint8_t *out, key *p) { out[0] = p->bytes[32]; p->bytes[32] = 0; return 1; }
int fastpq_keep(unsigned cpu, key *p, const uint8_t *k) { memset(p, 0, sizeof *p); p->bytes[32] = k[0]; return 1; }
int fastpq_lose(unsigned cpu, key *p, const uint8_t *k) { memset(p, 0, sizeof *p); return 1; }
int fastpq_rejects(unsigned cpu, key *p, const uint8_t *k) { return 0; }
int fastpq_pair(unsigned cpu, uint8_t *pk, key *p, const uint8_t *seed) { pk[0] = seed[0]; memset(p, 0, sizeof *p); p->bytes[32] = seed[0]; return 1; }
int fastpq_gives_up(unsigned cpu, uint8_t *pk, key *p, const uint8_t *seed) { pk[0] = seed[0]; memset(p, 0, sizeof *p); p->bytes[32] = seed[0]; return 0; }
int fastpq_other_public(unsigned cpu, uint8_t *pk, key *p, const uint8_t *seed) { pk[0] = 0; memset(p, 0, sizeof *p); p->bytes[32] = seed[0]; return 1; }
int fastpq_other_private(unsigned cpu, uint8_t *pk, key *p, const uint8_t *seed) { pk[0] = seed[0]; memset(p, 0, sizeof *p); return 1; }

/* Initialization of SHA-3. */
void fastpq_other_rate(unsigned cpu, object *h) { memset(h, 0, sizeof *h); h->cpu = cpu, h->rate = 168, h->domain = 6; }
void fastpq_other_suffix(unsigned cpu, object *h) { memset(h, 0, sizeof *h); h->cpu = cpu, h->rate = 136, h->domain = 0x1f; }
void fastpq_no_cpu(unsigned cpu, object *h) { memset(h, 0, sizeof *h); h->rate = 136, h->domain = 6; }
void fastpq_old_state(unsigned cpu, object *h) { h->cpu = cpu, h->rate = 136, h->at = 0, h->domain = 6, h->squeezing = 0; }
void fastpq_high_cpu(unsigned cpu, object *h) { memset(h, 0, sizeof *h); h->cpu = cpu & 255, h->rate = 136, h->domain = 6; }
