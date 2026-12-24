#include "prog.c"
/* v: scalars; a: arrays; n: their lengths in words. Each array: bytes a word, written or not, size (-1: any). */
typedef struct { const char *name; int entry, nargs, narrs; struct { int bytes, out; long size; } arr[33];
  uint64_t (*call)(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n); } prog_proc;
static uint64_t prog_call_j_code(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_code((uint64_t)v[0], a[0], n[0]);
}
static uint64_t prog_call_r_shape(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_shape((uint64_t)v[0], a[0], n[0]);
}
static uint64_t prog_call_load32(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_load32(a[0]);
}
static uint64_t prog_call_r_fit(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_fit(a[0], a[1], n[1], a[2], n[2]);
}
static uint64_t prog_call_j_ld3(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_ld3(a[0]);
}
static uint64_t prog_call_load64(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_load64(a[0]);
}
static uint64_t prog_call_j_valid(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_valid((uint64_t)v[0], (uint64_t)v[1], a[0], n[0]);
}
static uint64_t prog_call_r_sheet(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_sheet(a[0], n[0], a[1], n[1], a[2], n[2]);
}
static uint64_t prog_call_bcopy(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_bcopy(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_sponge_xor(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_sponge_xor((uint64_t)v[0], (uint64_t)v[1], a[0]);
  return 0;
}
static uint64_t prog_call_keccak_f(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_keccak_f(a[0]);
  return 0;
}
static uint64_t prog_call_sponge_absorb(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_sponge_absorb((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], n[1]);
}
static uint64_t prog_call_store_lane(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_store_lane((uint64_t)v[0], a[0]);
  return 0;
}
static uint64_t prog_call_sponge_read(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_sponge_read(a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_sponge_squeeze(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_sponge_squeeze((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_shake256_1(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_shake256_1(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_shake256_2(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_shake256_2(a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_sponge_start(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_sponge_start(a[0]);
  return 0;
}
static uint64_t prog_call_cshake256_6(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_6(a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5], a[6], n[6]);
  return 0;
}
static uint64_t prog_call_cshake256_3(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_3(a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3]);
  return 0;
}
static uint64_t prog_call_r_head(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_head((uint64_t)v[0], a[0], a[1], n[1], a[2], n[2], a[3], n[3]);
  return 0;
}
static uint64_t prog_call_bzero(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_bzero(a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_bit(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_bit((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_r_slot(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_slot((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_r_sumu(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_sumu((uint64_t)v[0], a[0], a[1], n[1], a[2]);
}
static uint64_t prog_call_j_move(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_move((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_r_marked(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_marked((uint64_t)v[0], a[0], a[1], a[2]);
}
static uint64_t prog_call_r_wide(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_wide((uint64_t)v[0], a[0], a[1]);
}
static uint64_t prog_call_r_covers(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_covers((uint64_t)v[0], a[0], a[1], a[2]);
}
static uint64_t prog_call_same(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_same(a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_cshake256_4(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_4(a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4]);
  return 0;
}
static uint64_t prog_call_r_nil(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_nil(a[0], n[0]);
}
static uint64_t prog_call_j_bytes(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_bytes((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_j_unpack(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_unpack((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_st8(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_st8((uint64_t)v[0], a[0]);
  return 0;
}
static uint64_t prog_call_j_st(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_st(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_unpackw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_unpackw((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_r_unlock(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_unlock((uint64_t)v[0], a[0], a[1], a[2]);
}
static uint64_t prog_call_r_unsealed(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_unsealed((uint64_t)v[0], a[0], a[1], a[2], n[2], a[3]);
  return 0;
}
static uint64_t prog_call_r_second(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_second(a[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_r_part(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_part(a[0]);
}
static uint64_t prog_call_j_lenp(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_lenp((uint64_t)v[0]);
}
static uint64_t prog_call_r_partat(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_partat((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_r_lockat(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_lockat((uint64_t)v[0], (uint64_t)v[1], a[0]);
}
static uint64_t prog_call_r_third(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_third(a[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_r_checked(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_checked((uint64_t)v[0], a[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_ld(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ld(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_six(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_six((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_shut(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_shut((uint64_t)v[0], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_r_content(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_content((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_r_locked(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_locked((uint64_t)v[0], a[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_r_answer(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_answer((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2], n[2], a[3]);
  return 0;
}
static uint64_t prog_call_r_peel(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_peel((uint64_t)v[0], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_r_size(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_size((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_r_entat(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_entat((uint64_t)v[0]);
}
static uint64_t prog_call_r_has(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_has((uint64_t)v[0], (uint64_t)v[1], a[0], n[0]);
}
static uint64_t prog_call_j_step(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_step((uint64_t)v[0]);
}
static uint64_t prog_call_j_csub(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_csub((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_j_redc(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_redc((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_j_montp(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_montp((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_j_up(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_up((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_j_sub(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_sub((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_csub(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_csub((uint32_t)v[0]);
}
static uint64_t prog_call_redq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_redq((uint64_t)v[0]);
}
static uint64_t prog_call_mulq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_mulq((uint32_t)v[0], (uint32_t)v[1]);
}
static uint64_t prog_call_j_mont(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_mont((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_j_pow(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pow((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_j_inv(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_inv((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_j_binv(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_binv((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_dens(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_dens((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_mul(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_mul((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_j_nums(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_nums((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_redq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_redq((uint64_t)v[0]);
}
static uint64_t prog_call_j_red(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_red((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3]);
}
static uint64_t prog_call_j_dot1(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_dot1((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_r_miss(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_miss((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_r_step(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_step((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_copy(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_copy(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_r_wb(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_wb((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_r_keep(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_keep((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], n[2]);
}
static uint64_t prog_call_r_sift(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_sift((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_j_add(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_add((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_j_dot(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_dot((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_j_comb(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_comb((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_r_all(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_all((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3]);
  return 0;
}
static uint64_t prog_call_r_solve(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_solve((uint64_t)v[0], a[0], a[1], n[1], a[2]);
}
static uint64_t prog_call_r_list(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_list((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_shake128_2(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_shake128_2(a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_rejntt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_rejntt(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_expandA(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_expandA(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_vcopy(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_vcopy(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_addq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_addq((uint32_t)v[0], (uint32_t)v[1]);
}
static uint64_t prog_call_subq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_subq((uint32_t)v[0], (uint32_t)v[1]);
}
static uint64_t prog_call_intt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_intt(a[0]);
  return 0;
}
static uint64_t prog_call_rd14(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_rd14((uint32_t)v[0]);
}
static uint64_t prog_call_extend(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_extend(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_offsets(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_offsets(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_ldq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ldq(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_ntt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_ntt(a[0]);
  return 0;
}
static uint64_t prog_call_ntts(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_ntts(a[0], n[0]);
  return 0;
}
static uint64_t prog_call_arow(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_arow(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_amul(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_amul(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_vadd(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_vadd(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_abar(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_abar(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_shifted(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_shifted(a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_r_spot(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_spot((uint64_t)v[0], a[0], a[1], a[2], a[3], n[3], a[4]);
  return 0;
}
static uint64_t prog_call_term(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_term((uint16_t)v[0]);
}
static uint64_t prog_call_half(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_half(a[0], a[1]);
}
static uint64_t prog_call_j_scores(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_scores(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_least(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_least(a[0]);
}
static uint64_t prog_call_j_high(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_high((uint64_t)v[0], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_pack(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_pack((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_r_cands(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_cands(a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_distinct(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_distinct(a[0]);
}
static uint64_t prog_call_ones(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_ones((uint16_t)v[0], (uint16_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_places(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_places(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_ball(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_ball(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_narrow(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_narrow(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_auto(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_auto((uint16_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_sumsq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_sumsq((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_j_filter(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_filter(a[0]);
}
static uint64_t prog_call_j_twin(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_twin(a[0], a[1]);
}
static uint64_t prog_call_j_mate(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_mate((uint64_t)v[0], a[0], a[1]);
}
static uint64_t prog_call_r_pair(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_pair(a[0], a[1], a[2], a[3], a[4]);
}
static uint64_t prog_call_r_pick(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_pick(a[0], a[1], a[2], a[3], n[3], a[4]);
  return 0;
}
static uint64_t prog_call_r_gives(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_gives((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
}
static uint64_t prog_call_r_points(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_points((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], n[1], a[2]);
}
static uint64_t prog_call_j_axpy(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_axpy((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_vadd(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_vadd((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_r_point(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_point((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_lag(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lag((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_r_at(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_at((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_r_cand(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_cand((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], a[1], n[1], a[2], a[3], a[4]);
}
static uint64_t prog_call_r_opens(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_opens((uint64_t)v[0], a[0], a[1], a[2]);
}
static uint64_t prog_call_r_turns(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_turns((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2]);
}
static uint64_t prog_call_r_go(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_go((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], n[0], a[1], a[2], a[3]);
}
static uint64_t prog_call_r_row(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_row((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_r_level(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_level((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_r_zrows(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_zrows((uint64_t)v[0], a[0], a[1], a[2], n[2], a[3]);
}
static uint64_t prog_call_r_in(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_in((uint64_t)v[0], a[0], n[0]);
}
static uint64_t prog_call_r_zname(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_zname(a[0], n[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_r_offset(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_offset(a[0], a[1], a[2], a[3], a[4]);
}
static uint64_t prog_call_j_narrow(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_narrow(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_ballt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_ballt(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_shift(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_shift((uint64_t)v[0], a[0]);
  return 0;
}
static uint64_t prog_call_unpack(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_unpack((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_cmul(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cmul(a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_vsub(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_vsub(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_back(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_back(a[0], a[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_hints(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_hints(a[0], a[1], a[2]);
}
static uint64_t prog_call_vfrom(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_vfrom((uint32_t)v[0], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_vin(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_vin((uint32_t)v[0], (uint32_t)v[1], a[0], n[0]);
}
static uint64_t prog_call_assemble(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_assemble((uint64_t)v[0], a[0], a[1], a[2], a[3], a[4], a[5], a[6]);
}
static uint64_t prog_call_r_asm(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_asm((uint64_t)v[0], a[0], a[1], a[2], n[2], a[3], a[4], a[5]);
}
static uint64_t prog_call_r_gather(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_gather(a[0], n[0], a[1], a[2], a[3], n[3], a[4], a[5], a[6]);
  return 0;
}
static uint64_t prog_call_r_think(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_think(a[0], n[0], a[1], a[2], a[3], a[4], a[5], a[6], n[6]);
  return 0;
}
static uint64_t prog_call_r_back(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_back((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_r_keyed(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_keyed(a[0], a[1]);
}
static uint64_t prog_call_r_waits(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_waits(a[0], a[1]);
}
static uint64_t prog_call_r_mark(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_mark((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_r_each(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_each((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_r_stage(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_stage(a[0]);
}
static uint64_t prog_call_r_offer(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_offer((uint64_t)v[0], a[0], a[1], n[1], a[2]);
}
static uint64_t prog_call_r_due(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_due((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], n[1], a[2], a[3]);
}
static uint64_t prog_call_r_ring(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_ring(a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_r_count(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_count((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1]);
}
static uint64_t prog_call_r_calls(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_calls((uint64_t)v[0], a[0], n[0], a[1], a[2]);
}
static uint64_t prog_call_r_wave(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_wave((uint64_t)v[0], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_r_report(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_r_report((uint64_t)v[0], a[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_r_slots(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_slots((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], a[1], n[1], a[2]);
}
static uint64_t prog_call_j_st3(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_st3((uint64_t)v[0], a[0]);
  return 0;
}
static uint64_t prog_call_j_pack(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pack((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_r_vec(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_vec((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], a[2]);
}
static uint64_t prog_call_r_common(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_common((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2]);
}
static uint64_t prog_call_r_echo(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_echo((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], n[1], a[2], a[3]);
}
static uint64_t prog_call_r_terms(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_terms((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], n[1], a[2], a[3]);
}
static uint64_t prog_call_r_dial(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_dial((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], n[1], a[2], a[3]);
}
static uint64_t prog_call_cshake256_7(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_7(a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5], a[6], n[6], a[7], n[7]);
  return 0;
}
static uint64_t prog_call_j_view(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_view((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], a[2], n[2], a[3], n[3], a[4], n[4]);
  return 0;
}
static uint64_t prog_call_r_plead(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_r_plead((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], a[1], n[1], a[2], a[3], a[4]);
}
static uint64_t prog_call_j_okp(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_okp((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
}
static uint64_t prog_call_j_okq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_okq((uint64_t)v[0], a[0], n[0]);
}
static uint64_t prog_call_j_okv(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_okv((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], n[0]);
}
static uint64_t prog_call_j_echoed(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_echoed(a[0], n[0]);
}
static uint64_t prog_call_j_claim(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_claim(a[0], n[0], a[1]);
}
static uint64_t prog_call_h_claim(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_h_claim(a[0], n[0], a[1]);
}
static uint64_t prog_call_cshake256_2(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_2(a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_h_made(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_h_made((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_h_said(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_h_said((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_vtag(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_vtag((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_cshake256_5(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_5(a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_runhash(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_runhash((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_zero(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_zero(a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_digits(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_digits((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_late(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_late((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_term(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_term((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_value(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_value(a[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_printed(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_printed(a[0], a[1], n[1]);
}
static uint64_t prog_call_h_true(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_h_true((uint64_t)v[0], a[0], a[1], n[1]);
}
static uint64_t prog_call_h_count(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_h_count((uint64_t)v[0], a[0], n[0]);
}
static uint64_t prog_call_h_ask(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_h_ask((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_h_step(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_h_step(a[0], n[0]);
  return 0;
}
static uint64_t prog_call_r_open(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_r_open(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_r_take(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_r_take(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_r_next(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_r_next(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_r_call(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_r_call(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_r_claim(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_r_claim(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_h_open(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_h_open(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_h_take(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_h_take(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_h_next(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_h_next(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_h_call(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_h_call(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
const prog_proc prog_procs[] = {
  {"j_code", 0, 1, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_code},
  {"r_shape", 0, 1, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_r_shape},
  {"load32", 0, 0, 1, {{1, 0, 4}, {0, 0, 0}}, prog_call_load32},
  {"r_fit", 0, 0, 3, {{1, 0, 4}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_fit},
  {"j_ld3", 0, 0, 1, {{1, 0, 3}, {0, 0, 0}}, prog_call_j_ld3},
  {"load64", 0, 0, 1, {{1, 0, 8}, {0, 0, 0}}, prog_call_load64},
  {"j_valid", 0, 2, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_valid},
  {"r_sheet", 0, 0, 3, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_sheet},
  {"bcopy", 0, 0, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_bcopy},
  {"sponge_xor", 0, 2, 1, {{8, 1, 25}, {0, 0, 0}}, prog_call_sponge_xor},
  {"keccak_f", 0, 0, 1, {{8, 1, 25}, {0, 0, 0}}, prog_call_keccak_f},
  {"sponge_absorb", 0, 2, 2, {{8, 1, 25}, {1, 0, -1}, {0, 0, 0}}, prog_call_sponge_absorb},
  {"store_lane", 0, 1, 1, {{1, 1, 8}, {0, 0, 0}}, prog_call_store_lane},
  {"sponge_read", 0, 0, 2, {{1, 1, -1}, {8, 0, 25}, {0, 0, 0}}, prog_call_sponge_read},
  {"sponge_squeeze", 0, 3, 2, {{8, 1, 25}, {1, 1, -1}, {0, 0, 0}}, prog_call_sponge_squeeze},
  {"shake256_1", 0, 0, 2, {{1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_shake256_1},
  {"shake256_2", 0, 0, 3, {{1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_shake256_2},
  {"sponge_start", 0, 0, 1, {{8, 1, 25}, {0, 0, 0}}, prog_call_sponge_start},
  {"cshake256_6", 0, 0, 7, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_6},
  {"cshake256_3", 0, 0, 4, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_3},
  {"r_head", 0, 1, 4, {{1, 1, 512}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_head},
  {"bzero", 0, 0, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_bzero},
  {"j_bit", 0, 1, 1, {{1, 0, 16}, {0, 0, 0}}, prog_call_j_bit},
  {"r_slot", 0, 2, 0, {{0, 0, 0}}, prog_call_r_slot},
  {"r_sumu", 0, 1, 3, {{1, 1, 64}, {1, 0, -1}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_sumu},
  {"j_move", 0, 3, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_move},
  {"r_marked", 0, 1, 3, {{1, 1, 128}, {1, 0, 512}, {1, 0, 16}, {0, 0, 0}}, prog_call_r_marked},
  {"r_wide", 0, 1, 2, {{1, 0, 512}, {1, 0, 128}, {0, 0, 0}}, prog_call_r_wide},
  {"r_covers", 0, 1, 3, {{1, 0, 512}, {1, 0, 128}, {1, 0, 128}, {0, 0, 0}}, prog_call_r_covers},
  {"same", 0, 0, 2, {{1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_same},
  {"cshake256_4", 0, 0, 5, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_4},
  {"r_nil", 0, 0, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_r_nil},
  {"j_bytes", 0, 2, 0, {{0, 0, 0}}, prog_call_j_bytes},
  {"j_unpack", 0, 1, 2, {{8, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_unpack},
  {"j_st8", 0, 1, 1, {{1, 1, 8}, {0, 0, 0}}, prog_call_j_st8},
  {"j_st", 0, 0, 2, {{1, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_st},
  {"j_unpackw", 0, 1, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_unpackw},
  {"r_unlock", 0, 1, 3, {{1, 1, 262144}, {1, 0, 512}, {1, 0, 64}, {0, 0, 0}}, prog_call_r_unlock},
  {"r_unsealed", 0, 1, 4, {{1, 1, 262144}, {1, 0, 512}, {1, 0, -1}, {1, 0, 64}, {0, 0, 0}}, prog_call_r_unsealed},
  {"r_second", 0, 0, 3, {{1, 1, 262144}, {1, 0, 512}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_second},
  {"r_part", 0, 0, 1, {{1, 0, 512}, {0, 0, 0}}, prog_call_r_part},
  {"j_lenp", 0, 1, 0, {{0, 0, 0}}, prog_call_j_lenp},
  {"r_partat", 0, 1, 1, {{1, 0, 512}, {0, 0, 0}}, prog_call_r_partat},
  {"r_lockat", 0, 2, 1, {{1, 0, 512}, {0, 0, 0}}, prog_call_r_lockat},
  {"r_third", 0, 0, 3, {{1, 1, 262144}, {1, 0, 512}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_third},
  {"r_checked", 0, 1, 3, {{1, 1, 262144}, {1, 0, 512}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_checked},
  {"j_ld", 0, 0, 2, {{8, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_ld},
  {"j_six", 0, 1, 2, {{1, 1, 52}, {8, 0, 10}, {0, 0, 0}}, prog_call_j_six},
  {"j_shut", 0, 1, 2, {{1, 1, -1}, {8, 0, 10}, {0, 0, 0}}, prog_call_j_shut},
  {"r_content", 0, 1, 2, {{1, 1, 262144}, {1, 1, 5440}, {0, 0, 0}}, prog_call_r_content},
  {"r_locked", 0, 1, 3, {{1, 1, 262144}, {1, 0, 512}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_locked},
  {"r_answer", 0, 2, 4, {{1, 1, 262144}, {1, 0, 512}, {1, 0, -1}, {1, 0, 64}, {0, 0, 0}}, prog_call_r_answer},
  {"r_peel", 0, 1, 2, {{1, 1, -1}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_peel},
  {"r_size", 0, 1, 1, {{1, 0, 512}, {0, 0, 0}}, prog_call_r_size},
  {"r_entat", 0, 1, 0, {{0, 0, 0}}, prog_call_r_entat},
  {"r_has", 0, 2, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_r_has},
  {"j_step", 0, 1, 0, {{0, 0, 0}}, prog_call_j_step},
  {"j_csub", 0, 2, 0, {{0, 0, 0}}, prog_call_j_csub},
  {"j_redc", 0, 3, 0, {{0, 0, 0}}, prog_call_j_redc},
  {"j_montp", 0, 2, 0, {{0, 0, 0}}, prog_call_j_montp},
  {"j_up", 0, 2, 0, {{0, 0, 0}}, prog_call_j_up},
  {"j_sub", 0, 3, 0, {{0, 0, 0}}, prog_call_j_sub},
  {"csub", 0, 1, 0, {{0, 0, 0}}, prog_call_csub},
  {"redq", 0, 1, 0, {{0, 0, 0}}, prog_call_redq},
  {"mulq", 0, 2, 0, {{0, 0, 0}}, prog_call_mulq},
  {"j_mont", 0, 3, 0, {{0, 0, 0}}, prog_call_j_mont},
  {"j_pow", 0, 3, 0, {{0, 0, 0}}, prog_call_j_pow},
  {"j_inv", 0, 2, 0, {{0, 0, 0}}, prog_call_j_inv},
  {"j_binv", 0, 1, 2, {{8, 1, -1}, {8, 1, -1}, {0, 0, 0}}, prog_call_j_binv},
  {"j_dens", 0, 1, 3, {{8, 1, -1}, {8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_dens},
  {"j_mul", 0, 3, 0, {{0, 0, 0}}, prog_call_j_mul},
  {"j_nums", 0, 2, 3, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_nums},
  {"j_redq", 0, 1, 0, {{0, 0, 0}}, prog_call_j_redq},
  {"j_red", 0, 4, 0, {{0, 0, 0}}, prog_call_j_red},
  {"j_dot1", 0, 3, 2, {{8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_dot1},
  {"r_miss", 0, 3, 2, {{8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_r_miss},
  {"r_step", 0, 2, 3, {{8, 1, -1}, {8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_r_step},
  {"j_copy", 0, 0, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_copy},
  {"r_wb", 0, 4, 3, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_r_wb},
  {"r_keep", 0, 1, 3, {{8, 1, -1}, {8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_r_keep},
  {"r_sift", 0, 4, 2, {{8, 1, -1}, {8, 1, -1}, {0, 0, 0}}, prog_call_r_sift},
  {"j_add", 0, 3, 0, {{0, 0, 0}}, prog_call_j_add},
  {"j_dot", 0, 3, 2, {{8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_dot},
  {"j_comb", 0, 1, 3, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_comb},
  {"r_all", 0, 3, 4, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_r_all},
  {"r_solve", 0, 1, 3, {{1, 1, 10320}, {1, 0, -1}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_solve},
  {"r_list", 0, 1, 4, {{1, 1, -1}, {1, 1, 51600}, {1, 1, 16}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_list},
  {"shake128_2", 0, 0, 3, {{1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_shake128_2},
  {"rejntt", 0, 0, 2, {{4, 1, 256}, {1, 0, 1008}, {0, 0, 0}}, prog_call_rejntt},
  {"expandA", 0, 0, 2, {{4, 1, 14336}, {1, 0, 32}, {0, 0, 0}}, prog_call_expandA},
  {"vcopy", 0, 0, 2, {{4, 1, -1}, {4, 0, -1}, {0, 0, 0}}, prog_call_vcopy},
  {"addq", 0, 2, 0, {{0, 0, 0}}, prog_call_addq},
  {"subq", 0, 2, 0, {{0, 0, 0}}, prog_call_subq},
  {"intt", 0, 0, 1, {{4, 1, 256}, {0, 0, 0}}, prog_call_intt},
  {"rd14", 0, 1, 0, {{0, 0, 0}}, prog_call_rd14},
  {"extend", 0, 0, 2, {{2, 1, 768}, {4, 0, 256}, {0, 0, 0}}, prog_call_extend},
  {"offsets", 0, 0, 2, {{2, 1, 12288}, {4, 0, 14336}, {0, 0, 0}}, prog_call_offsets},
  {"j_ldq", 0, 0, 2, {{4, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_ldq},
  {"ntt", 0, 0, 1, {{4, 1, 256}, {0, 0, 0}}, prog_call_ntt},
  {"ntts", 0, 0, 1, {{4, 1, -1}, {0, 0, 0}}, prog_call_ntts},
  {"arow", 0, 0, 3, {{4, 1, 256}, {4, 0, 1792}, {4, 0, 1792}, {0, 0, 0}}, prog_call_arow},
  {"amul", 0, 0, 3, {{4, 1, 2048}, {4, 0, 14336}, {4, 0, 1792}, {0, 0, 0}}, prog_call_amul},
  {"vadd", 0, 0, 2, {{4, 1, -1}, {4, 0, -1}, {0, 0, 0}}, prog_call_vadd},
  {"abar", 0, 0, 3, {{4, 1, 2048}, {4, 0, 14336}, {4, 0, 3840}, {0, 0, 0}}, prog_call_abar},
  {"j_shifted", 0, 0, 4, {{2, 1, 2048}, {4, 0, 14336}, {1, 0, 8192}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_shifted},
  {"r_spot", 0, 1, 5, {{1, 1, 64}, {2, 1, 2048}, {4, 0, 14336}, {1, 0, -1}, {1, 0, 51600}, {0, 0, 0}}, prog_call_r_spot},
  {"term", 0, 1, 0, {{0, 0, 0}}, prog_call_term},
  {"half", 0, 0, 2, {{2, 0, 1024}, {2, 0, 2560}, {0, 0, 0}}, prog_call_half},
  {"j_scores", 0, 0, 3, {{4, 1, 8192}, {2, 0, 12288}, {2, 0, 2048}, {0, 0, 0}}, prog_call_j_scores},
  {"j_least", 0, 0, 1, {{4, 0, 8192}, {0, 0, 0}}, prog_call_j_least},
  {"j_high", 0, 1, 3, {{4, 1, 2048}, {2, 0, 12288}, {2, 0, 2048}, {0, 0, 0}}, prog_call_j_high},
  {"pack", 0, 1, 2, {{1, 1, -1}, {4, 0, -1}, {0, 0, 0}}, prog_call_pack},
  {"r_cands", 0, 0, 4, {{1, 1, 32768}, {1, 1, 64}, {2, 0, 12288}, {2, 0, 2048}, {0, 0, 0}}, prog_call_r_cands},
  {"j_distinct", 0, 0, 1, {{1, 0, 32768}, {0, 0, 0}}, prog_call_j_distinct},
  {"ones", 0, 3, 0, {{0, 0, 0}}, prog_call_ones},
  {"places", 0, 0, 2, {{2, 1, 64}, {1, 0, 384}, {0, 0, 0}}, prog_call_places},
  {"ball", 0, 0, 2, {{4, 1, 256}, {1, 0, 64}, {0, 0, 0}}, prog_call_ball},
  {"narrow", 0, 0, 2, {{1, 1, 256}, {4, 0, 256}, {0, 0, 0}}, prog_call_narrow},
  {"j_auto", 0, 1, 2, {{2, 1, 128}, {1, 0, 256}, {0, 0, 0}}, prog_call_j_auto},
  {"j_sumsq", 0, 1, 1, {{2, 0, 128}, {0, 0, 0}}, prog_call_j_sumsq},
  {"j_filter", 0, 0, 1, {{1, 0, 256}, {0, 0, 0}}, prog_call_j_filter},
  {"j_twin", 0, 0, 2, {{1, 0, 256}, {1, 0, 256}, {0, 0, 0}}, prog_call_j_twin},
  {"j_mate", 0, 1, 2, {{1, 0, 8192}, {1, 0, 256}, {0, 0, 0}}, prog_call_j_mate},
  {"r_pair", 0, 0, 5, {{1, 1, 512}, {1, 1, 64}, {2, 0, 12288}, {2, 0, 2048}, {1, 0, 64}, {0, 0, 0}}, prog_call_r_pair},
  {"r_pick", 0, 0, 5, {{1, 1, 1536}, {1, 1, 192}, {1, 1, 16}, {1, 0, -1}, {1, 0, 51600}, {0, 0, 0}}, prog_call_r_pick},
  {"r_gives", 0, 3, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_r_gives},
  {"r_points", 0, 3, 3, {{1, 1, 128}, {1, 0, -1}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_points},
  {"j_axpy", 0, 2, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_axpy},
  {"j_vadd", 0, 1, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_vadd},
  {"r_point", 0, 3, 4, {{8, 1, 10}, {1, 0, -1}, {1, 0, 51600}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_point},
  {"j_lag", 0, 2, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_lag},
  {"r_at", 0, 3, 3, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_r_at},
  {"r_cand", 0, 4, 5, {{8, 1, 10}, {1, 0, -1}, {1, 0, 51600}, {1, 0, 512}, {1, 0, 128}, {0, 0, 0}}, prog_call_r_cand},
  {"r_opens", 0, 1, 3, {{1, 1, 262144}, {1, 0, 512}, {8, 0, 10}, {0, 0, 0}}, prog_call_r_opens},
  {"r_turns", 0, 2, 3, {{1, 1, 262144}, {1, 0, 512}, {8, 0, 10}, {0, 0, 0}}, prog_call_r_turns},
  {"r_go", 0, 5, 4, {{1, 1, -1}, {1, 0, 51600}, {1, 0, 512}, {1, 0, 128}, {0, 0, 0}}, prog_call_r_go},
  {"r_row", 0, 3, 3, {{1, 1, -1}, {1, 0, 51600}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_row},
  {"r_level", 0, 1, 4, {{1, 1, -1}, {1, 1, 51600}, {1, 1, 16}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_level},
  {"r_zrows", 0, 1, 4, {{8, 1, 229376}, {8, 1, 128}, {1, 0, -1}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_zrows},
  {"r_in", 0, 1, 1, {{8, 0, -1}, {0, 0, 0}}, prog_call_r_in},
  {"r_zname", 0, 0, 3, {{1, 1, -1}, {1, 0, 512}, {8, 0, -1}, {0, 0, 0}}, prog_call_r_zname},
  {"r_offset", 0, 0, 5, {{1, 0, 64}, {1, 0, 256}, {2, 0, 12288}, {2, 0, 2048}, {1, 0, 64}, {0, 0, 0}}, prog_call_r_offset},
  {"j_narrow", 0, 0, 2, {{4, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_narrow},
  {"ballt", 0, 0, 2, {{4, 1, 256}, {1, 0, 64}, {0, 0, 0}}, prog_call_ballt},
  {"shift", 0, 1, 1, {{4, 1, 1792}, {0, 0, 0}}, prog_call_shift},
  {"unpack", 0, 1, 2, {{4, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_unpack},
  {"cmul", 0, 0, 3, {{4, 1, -1}, {4, 0, -1}, {4, 0, 256}, {0, 0, 0}}, prog_call_cmul},
  {"vsub", 0, 0, 2, {{4, 1, -1}, {4, 0, -1}, {0, 0, 0}}, prog_call_vsub},
  {"back", 0, 0, 5, {{4, 1, 2048}, {4, 0, 14336}, {4, 0, 1792}, {4, 0, 256}, {4, 0, 2048}, {0, 0, 0}}, prog_call_back},
  {"hints", 0, 0, 3, {{1, 1, 83}, {4, 0, 2048}, {4, 0, 2048}, {0, 0, 0}}, prog_call_hints},
  {"vfrom", 0, 1, 1, {{4, 1, -1}, {0, 0, 0}}, prog_call_vfrom},
  {"vin", 0, 2, 1, {{4, 0, -1}, {0, 0, 0}}, prog_call_vin},
  {"assemble", 0, 1, 7, {{1, 1, 4627}, {4, 1, 1792}, {4, 0, 14336}, {1, 0, 2592}, {1, 0, 64}, {4, 0, 256}, {4, 0, 2048}, {0, 0, 0}}, prog_call_assemble},
  {"r_asm", 0, 1, 6, {{1, 1, 4627}, {8, 1, 1792}, {1, 0, -1}, {1, 0, 51600}, {1, 0, 1536}, {1, 0, 192}, {0, 0, 0}}, prog_call_r_asm},
  {"r_gather", 0, 0, 7, {{1, 1, -1}, {1, 1, 4627}, {1, 1, 16}, {1, 0, -1}, {1, 0, 51600}, {1, 0, 1536}, {1, 0, 192}, {0, 0, 0}}, prog_call_r_gather},
  {"r_think", 0, 0, 7, {{1, 1, -1}, {1, 1, 16}, {1, 1, 51600}, {1, 1, 1536}, {1, 1, 192}, {1, 1, 4627}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_think},
  {"r_back", 0, 1, 1, {{1, 0, 512}, {0, 0, 0}}, prog_call_r_back},
  {"r_keyed", 0, 0, 2, {{1, 0, 32}, {1, 0, 16}, {0, 0, 0}}, prog_call_r_keyed},
  {"r_waits", 0, 0, 2, {{1, 0, 32}, {1, 0, 16}, {0, 0, 0}}, prog_call_r_waits},
  {"r_mark", 0, 1, 2, {{1, 1, 32}, {1, 0, 16}, {0, 0, 0}}, prog_call_r_mark},
  {"r_each", 0, 2, 2, {{1, 1, -1}, {1, 0, 16}, {0, 0, 0}}, prog_call_r_each},
  {"r_stage", 0, 0, 1, {{1, 0, 32}, {0, 0, 0}}, prog_call_r_stage},
  {"r_offer", 0, 1, 3, {{1, 1, 128}, {1, 0, -1}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_offer},
  {"r_due", 0, 2, 4, {{1, 0, 128}, {1, 0, -1}, {1, 0, 16}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_due},
  {"r_ring", 0, 0, 3, {{1, 1, -1}, {1, 0, 16}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_ring},
  {"r_count", 0, 2, 2, {{1, 0, -1}, {1, 0, 16}, {0, 0, 0}}, prog_call_r_count},
  {"r_calls", 0, 1, 3, {{1, 1, -1}, {1, 0, 16}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_calls},
  {"r_wave", 0, 1, 3, {{1, 1, -1}, {1, 1, 16}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_wave},
  {"r_report", 0, 1, 4, {{1, 1, 5143}, {1, 0, -1}, {1, 0, 16}, {1, 0, 4627}, {0, 0, 0}}, prog_call_r_report},
  {"r_slots", 0, 5, 3, {{1, 1, 12288}, {1, 0, -1}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_slots},
  {"j_st3", 0, 1, 1, {{1, 1, 3}, {0, 0, 0}}, prog_call_j_st3},
  {"j_pack", 0, 1, 2, {{1, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_pack},
  {"r_vec", 0, 3, 3, {{1, 1, 12288}, {1, 0, 51600}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_vec},
  {"r_common", 0, 2, 3, {{1, 1, 12288}, {1, 0, 51600}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_common},
  {"r_echo", 0, 3, 4, {{1, 1, 12288}, {1, 0, -1}, {1, 0, 51600}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_echo},
  {"r_terms", 0, 2, 4, {{1, 1, 12288}, {1, 0, -1}, {1, 0, 51600}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_terms},
  {"r_dial", 0, 3, 4, {{1, 1, 12288}, {1, 0, -1}, {1, 0, 51600}, {1, 0, 512}, {0, 0, 0}}, prog_call_r_dial},
  {"cshake256_7", 0, 0, 8, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_7},
  {"j_view", 0, 3, 5, {{1, 1, 64}, {1, 0, 64}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_view},
  {"r_plead", 0, 4, 5, {{1, 1, 12288}, {1, 0, -1}, {1, 0, 51600}, {1, 0, 512}, {1, 0, 1536}, {0, 0, 0}}, prog_call_r_plead},
  {"j_okp", 0, 3, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_okp},
  {"j_okq", 0, 1, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_okq},
  {"j_okv", 0, 5, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_okv},
  {"j_echoed", 0, 0, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_echoed},
  {"j_claim", 0, 0, 2, {{1, 0, -1}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_claim},
  {"h_claim", 0, 0, 2, {{1, 0, -1}, {1, 0, 64}, {0, 0, 0}}, prog_call_h_claim},
  {"cshake256_2", 0, 0, 3, {{1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_2},
  {"h_made", 0, 1, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_h_made},
  {"h_said", 0, 1, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_h_said},
  {"j_vtag", 0, 3, 3, {{1, 1, 64}, {1, 0, 64}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_vtag},
  {"cshake256_5", 0, 0, 6, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_5},
  {"j_runhash", 0, 2, 3, {{1, 1, 192}, {1, 0, 64}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_runhash},
  {"j_zero", 0, 0, 1, {{8, 1, -1}, {0, 0, 0}}, prog_call_j_zero},
  {"j_digits", 0, 2, 2, {{8, 1, -1}, {1, 0, 2048}, {0, 0, 0}}, prog_call_j_digits},
  {"j_late", 0, 3, 3, {{8, 1, 256}, {1, 0, 64}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_late},
  {"j_term", 0, 5, 3, {{8, 1, 10}, {1, 0, 64}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_term},
  {"j_value", 0, 0, 3, {{1, 1, 192}, {1, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_value},
  {"j_printed", 0, 0, 2, {{1, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_printed},
  {"h_true", 0, 1, 2, {{1, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_h_true},
  {"h_count", 0, 1, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_h_count},
  {"h_ask", 0, 4, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_h_ask},
  {"h_step", 0, 0, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_h_step},
  {"r_open", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_open},
  {"r_take", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_take},
  {"r_next", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_next},
  {"r_call", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_call},
  {"r_claim", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_r_claim},
  {"h_open", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_h_open},
  {"h_take", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_h_take},
  {"h_next", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_h_next},
  {"h_call", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_h_call},
  {0, 0, 0, 0, {{0, 0, 0}}, 0}
};
