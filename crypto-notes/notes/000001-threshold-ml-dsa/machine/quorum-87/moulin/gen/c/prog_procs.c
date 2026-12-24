#include "prog.c"
/* v: scalars; a: arrays; n: their lengths in words. Each array: bytes a word, written or not, size (-1: any). */
typedef struct { const char *name; int entry, nargs, narrs; struct { int bytes, out; long size; } arr[33];
  uint64_t (*call)(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n); } prog_proc;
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
static uint64_t prog_call_kem_sha(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_sha((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_unpack(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_unpack((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_kem_csub(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_kem_csub((uint32_t)v[0]);
}
static uint64_t prog_call_kem_noise(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_noise((uint8_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_kem_red(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_kem_red((uint32_t)v[0]);
}
static uint64_t prog_call_kem_ntt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_ntt(a[0]);
  return 0;
}
static uint64_t prog_call_kem_secret(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_secret(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_kem_sample(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_sample((uint8_t)v[0], (uint8_t)v[1], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_kem_dot(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_dot(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_kem_add(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_add(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_pack(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_pack((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_bcopy(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_bcopy(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_kem_gen(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_gen(io, a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_used(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_used(a[0], n[0]);
}
static uint64_t prog_call_j_comok(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_comok((uint64_t)v[0], a[0], n[0]);
}
static uint64_t prog_call_j_partySlot(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_partySlot((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], n[1]);
}
static uint64_t prog_call_j_params(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_params((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], (uint64_t)v[7], (uint64_t)v[8], a[0]);
  return 0;
}
static uint64_t prog_call_j_task(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_task((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], a[1], a[2], a[3], a[4], n[4], a[5]);
}
static uint64_t prog_call_shake256_2(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_shake256_2(a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_bound(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_bound((uint64_t)v[0], a[0], a[1], n[1]);
}
static uint64_t prog_call_j_keyed(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keyed(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_bzero(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_bzero(a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_cdiv(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_cdiv((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_j_max(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_max((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_load32(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_load32(a[0]);
}
static uint64_t prog_call_load64(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_load64(a[0]);
}
static uint64_t prog_call_j_pdims(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pdims(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_psize(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_psize(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_offK(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_offK(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_kgeo(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_kgeo((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_sizeK(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_sizeK(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_size(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_size(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_put64(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_put64((uint64_t)v[0], a[0]);
  return 0;
}
static uint64_t prog_call_j_room(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_room((uint64_t)v[0], (uint64_t)v[1], a[0]);
}
static uint64_t prog_call_j_ekat(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_ekat((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_vin(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_vin((uint32_t)v[0], (uint32_t)v[1], a[0], n[0]);
}
static uint64_t prog_call_kem_ok(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_kem_ok(a[0]);
}
static uint64_t prog_call_same(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_same(a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_j_eks(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_eks((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], a[2]);
}
static uint64_t prog_call_j_bytes(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_bytes((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_j_ld3(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_ld3(a[0]);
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
static uint64_t prog_call_store32(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_store32((uint64_t)v[0], a[0]);
  return 0;
}
static uint64_t prog_call_j_load(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_load(a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_sponge_start(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_sponge_start(a[0]);
  return 0;
}
static uint64_t prog_call_cshake256_5(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_5(a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_cshake256_4(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_4(a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4]);
  return 0;
}
static uint64_t prog_call_j_drawn(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_drawn((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_kem_intt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_intt(a[0]);
  return 0;
}
static uint64_t prog_call_kem_compress(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_compress((uint64_t)v[0], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_kem_decode(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_decode(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_kem_decompress(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_decompress((uint64_t)v[0], a[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_kem_encrypt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_encrypt(a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_kem_enc(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_enc(a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_caps(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_caps((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1], a[2], a[3], n[3], a[4]);
}
static uint64_t prog_call_j_open(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_open(io, (uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], a[3], a[4], n[4], a[5], n[5], a[6], n[6], a[7], n[7]);
}
static uint64_t prog_call_j_quorum(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_quorum((uint64_t)v[0], a[0], n[0]);
}
static uint64_t prog_call_j_set(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_set((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
}
static uint64_t prog_call_j_okq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_okq((uint64_t)v[0], a[0], n[0]);
}
static uint64_t prog_call_j_pkof(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pkof(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_cshake256_2(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_2(a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_cshake256_3(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_3(a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3]);
  return 0;
}
static uint64_t prog_call_j_ids(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_ids((uint64_t)v[0], a[0], a[1], a[2], n[2], a[3], n[3]);
}
static uint64_t prog_call_kem_sub(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_sub(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_kem_decrypt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_decrypt(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_kem_dec(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_kem_dec(a[0], a[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_cshake256_6(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_6(a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5], a[6], n[6]);
  return 0;
}
static uint64_t prog_call_j_pairkey(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pairkey((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_pairs(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pairs(a[0], a[1], a[2], a[3], a[4], n[4], a[5], n[5], a[6]);
  return 0;
}
static uint64_t prog_call_j_dealers(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_dealers(a[0]);
}
static uint64_t prog_call_j_npartners(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_npartners(a[0]);
}
static uint64_t prog_call_j_nseeds(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_nseeds(a[0]);
}
static uint64_t prog_call_j_runkeys(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_runkeys(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_rekey(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_rekey(a[0], a[1], a[2], a[3], a[4], n[4], a[5], n[5], a[6]);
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
static uint64_t prog_call_j_draw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_draw((uint8_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_strm(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_strm((uint8_t)v[0], (uint8_t)v[1], (uint8_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_pfill(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pfill((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint8_t)v[3], (uint8_t)v[4], (uint64_t)v[5], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_rank(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_rank((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_j_pcor(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pcor((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4]);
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
static uint64_t prog_call_j_prows(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_prows((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], a[1], a[2], a[3]);
}
static uint64_t prog_call_j_ld(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ld(a[0], n[0], a[1], n[1]);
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
static uint64_t prog_call_j_ppoly(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ppoly((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], (uint64_t)v[7], (uint64_t)v[8], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_pcorr(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pcorr((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], a[0], n[0]);
}
static uint64_t prog_call_j_powers(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_powers((uint64_t)v[0], (uint64_t)v[1], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_pst(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pst((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_pext(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pext((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], (uint64_t)v[7], (uint64_t)v[8], (uint64_t)v[9], (uint64_t)v[10], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_pdeal(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pdeal((uint8_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], (uint64_t)v[7], (uint64_t)v[8], (uint64_t)v[9], (uint64_t)v[10], (uint64_t)v[11], (uint64_t)v[12], (uint64_t)v[13], a[0], n[0], a[1], a[2], a[3]);
}
static uint64_t prog_call_j_add(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_add((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_j_had(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_had((uint64_t)v[0], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_vscale(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_vscale((uint64_t)v[0], (uint64_t)v[1], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_pmix(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pmix((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_pmask(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pmask((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], (uint64_t)v[7], a[0], n[0], a[1]);
  return 0;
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
static uint64_t prog_call_j_packw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_packw((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_pfirst(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pfirst(a[0], n[0], a[1], n[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_seeded(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_seeded((uint64_t)v[0], (uint64_t)v[1], a[0]);
}
static uint64_t prog_call_j_sends(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_sends((uint64_t)v[0], (uint64_t)v[1], a[0]);
}
static uint64_t prog_call_j_dealOff(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_dealOff((uint64_t)v[0], a[0], a[1], a[2], a[3], a[4]);
}
static uint64_t prog_call_j_seedpts(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_seedpts(a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_seedrows(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_seedrows((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], a[2], a[3]);
  return 0;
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
static uint64_t prog_call_j_vadd(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_vadd((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_dealOut(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_dealOut((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_firstK(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_firstK(a[0], n[0], a[1], n[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_efirst(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_efirst(a[0], n[0], a[1], n[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_binds(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_binds((uint64_t)v[0], a[0], n[0], a[1], a[2]);
}
static uint64_t prog_call_j_dealt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_dealt(a[0], n[0], a[1], n[1], a[2], a[3], a[4]);
}
static uint64_t prog_call_j_begun(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_begun(a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_pnsum(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pnsum((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5]);
}
static uint64_t prog_call_j_pcnt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pcnt((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_j_ptos(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_ptos((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_j_pnret(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pnret((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3]);
}
static uint64_t prog_call_j_pplan(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pplan(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_planK(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_planK(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_plan(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_plan(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_k(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_k(a[0]);
}
static uint64_t prog_call_j_row(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_row((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], (uint64_t)v[7], (uint64_t)v[8], a[0]);
  return 0;
}
static uint64_t prog_call_j_lst(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lst((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_listed(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_listed((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_j_runform(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_runform(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_form(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_form((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_postform(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_postform(a[0], a[1], a[2]);
}
static uint64_t prog_call_j_await(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_await((uint64_t)v[0], a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_lenp(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_lenp((uint64_t)v[0]);
}
static uint64_t prog_call_j_places(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_places((uint64_t)v[0], a[0], a[1]);
}
static uint64_t prog_call_j_offsets(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_offsets(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_okp(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_okp((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
}
static uint64_t prog_call_j_okv(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_okv((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], n[0]);
}
static uint64_t prog_call_j_oke(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_oke((uint64_t)v[0], a[0], n[0], a[1], a[2]);
}
static uint64_t prog_call_j_okw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_okw((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
}
static uint64_t prog_call_j_tail(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_tail(a[0], a[1]);
}
static uint64_t prog_call_j_okt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_okt((uint64_t)v[0], a[0], n[0], a[1], a[2]);
}
static uint64_t prog_call_j_read(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_read(a[0], a[1], a[2], n[2]);
}
static uint64_t prog_call_j_hold(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_hold(a[0]);
}
static uint64_t prog_call_j_receive(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_receive(a[0], a[1], a[2], n[2], a[3]);
}
static uint64_t prog_call_cshake256_7(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cshake256_7(a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5], a[6], n[6], a[7], n[7]);
  return 0;
}
static uint64_t prog_call_j_tag(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_tag((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], a[1], a[2], a[3], n[3], a[4], n[4]);
  return 0;
}
static uint64_t prog_call_j_checks(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_checks((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2], n[2], a[3], n[3], a[4], a[5]);
}
static uint64_t prog_call_j_rootsq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_rootsq((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_view(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_view((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], a[2], n[2], a[3], n[3], a[4], n[4]);
  return 0;
}
static uint64_t prog_call_j_nextth(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_nextth(a[0], a[1], n[1], a[2], a[3], n[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_peers(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_peers((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_stop(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_stop(a[0]);
}
static uint64_t prog_call_j_passes(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_passes((uint64_t)v[0], a[0], a[1]);
}
static uint64_t prog_call_j_poff(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_poff(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_pld(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pld((uint64_t)v[0], (uint64_t)v[1], a[0], n[0]);
}
static uint64_t prog_call_j_pget(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pget((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
}
static uint64_t prog_call_j_psums(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_psums((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], (uint64_t)v[7], (uint64_t)v[8], (uint64_t)v[9], (uint64_t)v[10], (uint64_t)v[11], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_pun(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pun((uint64_t)v[0], (uint64_t)v[1], a[0]);
}
static uint64_t prog_call_j_pw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pw((uint64_t)v[0], (uint64_t)v[1], a[0], n[0]);
}
static uint64_t prog_call_j_pput(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pput((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_phat(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_phat(a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_points(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_points((uint64_t)v[0], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_lag(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lag((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_wt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_wt((uint64_t)v[0], (uint64_t)v[1], a[0]);
}
static uint64_t prog_call_j_vsub(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_vsub((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_pad(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pad((uint8_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_mag(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_mag((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_j_gauss(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_gauss((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_chain(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_chain((uint8_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_dither(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_dither((uint8_t)v[0], (uint64_t)v[1], a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_redp(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_redp((uint64_t)v[0]);
}
static uint64_t prog_call_j_sgn(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_sgn((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_j_cen(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_cen((uint64_t)v[0]);
}
static uint64_t prog_call_j_round1(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_round1((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_j_round(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_round((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_ld4(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ld4(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_rounding(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_rounding((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_psq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_psq((uint64_t)v[0], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_pdone(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pdone((uint64_t)v[0], a[0]);
  return 0;
}
static uint64_t prog_call_j_pstep0(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pstep0((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3], a[4], n[4], a[5], a[6]);
  return 0;
}
static uint64_t prog_call_j_audraw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_audraw((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], a[2], a[3], a[4]);
}
static uint64_t prog_call_j_pret(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pret((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], (uint64_t)v[7], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_plb(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_plb((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_j_pback(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pback((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_psrc(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_psrc((uint64_t)v[0], (uint64_t)v[1], a[0]);
}
static uint64_t prog_call_j_psg(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_psg((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_pnine(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pnine((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_plog4(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_plog4(a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_opened(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_opened((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_rowsum(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_rowsum(a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_j_audit(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_audit((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_pmb(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pmb((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_j_pxb(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pxb((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_j_pnp(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pnp((uint64_t)v[0], (uint64_t)v[1], a[0]);
}
static uint64_t prog_call_j_pmx(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pmx((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_j_pn6(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pn6((uint64_t)v[0], a[0], a[1]);
}
static uint64_t prog_call_j_pmaskno(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pmaskno((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1]);
}
static uint64_t prog_call_j_popen(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_popen((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_pstep1(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pstep1((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], n[5], a[6], a[7]);
}
static uint64_t prog_call_j_pres(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pres((uint64_t)v[0], a[0], n[0], a[1]);
}
static uint64_t prog_call_j_plog5(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_plog5(a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_hadg(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_hadg((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_norm(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_norm(a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_core(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_core((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_mixu(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_mixu((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_pmixu(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pmixu((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_plog6(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_plog6(a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_pnc(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pnc(a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_roots(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_roots((uint64_t)v[0], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_slottab(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_slottab(a[0]);
  return 0;
}
static uint64_t prog_call_j_copy(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_copy(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_tw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_tw((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2]);
}
static uint64_t prog_call_j_lay2(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lay2((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_lay3(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lay3((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_dft(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_dft((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_slots(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_slots((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_slot1(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_slot1(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_ppolyx(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ppolyx((uint64_t)v[0], a[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_plogu(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_plogu(a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_padw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_padw((uint8_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_psumu(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_psumu((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_pwpub(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pwpub((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_pup(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pup((uint64_t)v[0], a[0], n[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_ppar(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ppar(a[0]);
  return 0;
}
static uint64_t prog_call_j_pseg(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pseg((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_pregs(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pregs((uint64_t)v[0], a[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_pcell(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pcell((uint64_t)v[0], a[0], n[0], a[1]);
}
static uint64_t prog_call_j_poh(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_poh((uint64_t)v[0], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_pscat(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pscat((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_pcmp(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pcmp((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], a[2], n[2], a[3], n[3]);
  return 0;
}
static uint64_t prog_call_j_pwide7(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pwide7((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_pwide8(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pwide8((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_pform(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pform((uint64_t)v[0], (uint64_t)v[1], a[0]);
}
static uint64_t prog_call_j_psingle(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_psingle((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_neg(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_neg((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_j_pcoins(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pcoins((uint64_t)v[0], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_pwsum(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pwsum((uint64_t)v[0], a[0], n[0]);
}
static uint64_t prog_call_j_pside(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pside((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], a[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_plast(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_plast(a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_pstepn(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pstepn((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], n[5], a[6], a[7]);
  return 0;
}
static uint64_t prog_call_j_pbits(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pbits((uint64_t)v[0], a[0], n[0], a[1], a[2], n[2]);
}
static uint64_t prog_call_j_ptd(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ptd((uint64_t)v[0], a[0], n[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_list(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_list(a[0], n[0], a[1], a[2], a[3], n[3], a[4], n[4]);
  return 0;
}
static uint64_t prog_call_j_ckP0(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ckP0(a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_rows(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_rows((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], (uint64_t)v[7], (uint64_t)v[8], (uint64_t)v[9], a[0], n[0], a[1], n[1], a[2], n[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_fit(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_fit((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_j_fits(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_fits((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], (uint64_t)v[7], (uint64_t)v[8], (uint64_t)v[9], (uint64_t)v[10], a[0], n[0], a[1], n[1], a[2], n[2], a[3], a[4]);
}
static uint64_t prog_call_j_coin(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_coin((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], a[3]);
}
static uint64_t prog_call_j_same(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_same(a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_j_st4(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_st4(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_off(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_off((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_j_split(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_split((uint32_t)v[0], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_dotl(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_dotl((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3]);
}
static uint64_t prog_call_j_emont(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_emont((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_vup(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_vup((uint64_t)v[0], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_emul(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_emul((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_eby(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_eby((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_epow(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_epow((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_p7(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_p7(a[0], a[1], n[1], a[2], a[3]);
}
static uint64_t prog_call_j_cseg(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_cseg((uint64_t)v[0], (uint64_t)v[1], a[0]);
  return 0;
}
static uint64_t prog_call_j_cgeo(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_cgeo((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_combw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_combw((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_montw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_montw((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_j_mixed(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_mixed((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_slide(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_slide((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_slotpt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_slotpt(a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_einv(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_einv(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_ups(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ups((uint64_t)v[0], a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_rowp(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_rowp(a[0], a[1], a[2], n[2], a[3], a[4], a[5], a[6]);
  return 0;
}
static uint64_t prog_call_j_oddtab(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_oddtab(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_erows(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_erows(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_turn(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_turn((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_oddl(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_oddl((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_odd(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_odd((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_ctail(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ctail((uint64_t)v[0], a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_cfind(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_cfind((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_col(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_col((uint64_t)v[0], a[0], a[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_two(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_two(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_pair(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pair((uint64_t)v[0], a[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_lane(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lane((uint64_t)v[0], a[0], a[1], a[2], n[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_grow(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_grow((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_row8(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_row8(a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_crows(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_crows(a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_eight(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_eight((uint64_t)v[0], a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], n[7], a[8], a[9], a[10], a[11], a[12]);
  return 0;
}
static uint64_t prog_call_j_fold1(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_fold1(a[0], a[1], n[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_axpy(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_axpy((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_lsig(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lsig(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_terma(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_terma((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_rowq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_rowq(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_termb(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_termb((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_sum(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_sum((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_p2(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_p2(a[0], n[0], a[1], a[2], a[3], a[4], a[5], a[6]);
  return 0;
}
static uint64_t prog_call_j_masked(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_masked((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_elt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_elt((uint64_t)v[0], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_pts(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pts(a[0]);
  return 0;
}
static uint64_t prog_call_j_numse(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_numse(a[0], n[0], a[1], n[1], a[2], n[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_lagr(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lagr((uint64_t)v[0], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_down(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_down((uint64_t)v[0]);
}
static uint64_t prog_call_j_cdot(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_cdot(a[0], a[1], a[2], n[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_tdot(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_tdot((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_eval1(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_eval1((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_cmove(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_cmove((uint64_t)v[0], (uint64_t)v[1], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_target(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_target(a[0], a[1], n[1], a[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_ctie(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ctie((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_edot(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_edot((uint64_t)v[0], a[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_claim1(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_claim1((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_p3(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_p3(a[0], n[0], a[1], a[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_deni(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_deni(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_grow2(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_grow2((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_far(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_far((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_fold2(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_fold2((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_p4(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_p4(a[0], n[0], a[1], a[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_second(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_second((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_count(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_count(a[0]);
  return 0;
}
static uint64_t prog_call_j_lagi(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lagi(a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_blind(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_blind((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_rest(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_rest((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_claim2(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_claim2((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_p6(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_p6(a[0], n[0], a[1], a[2], a[3], a[4], a[5], a[6]);
  return 0;
}
static uint64_t prog_call_j_ckP(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_ckP(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], n[5], a[6], a[7]);
}
static uint64_t prog_call_j_pmove(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pmove((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_pout(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pout(a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_pnext(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pnext(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], a[6], n[6], a[7]);
}
static uint64_t prog_call_j_dealRows(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_dealRows((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], a[1], a[2], n[2], a[3], a[4], a[5], a[6]);
  return 0;
}
static uint64_t prog_call_j_vmont(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_vmont((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_dealIn(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_dealIn((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_shares(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_shares(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_parts(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_parts((uint64_t)v[0], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_hand(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_hand((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], a[2], n[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_resh4(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_resh4((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_kmove(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_kmove((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_entry(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_entry((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_resh6(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_resh6((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], n[5], a[6], a[7]);
}
static uint64_t prog_call_j_agree(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_agree((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], a[6], n[6], a[7]);
}
static uint64_t prog_call_j_resh7(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_resh7(a[0], n[0], a[1], a[2], n[2], a[3]);
}
static uint64_t prog_call_j_nextR(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_nextR(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], a[6], n[6], a[7]);
}
static uint64_t prog_call_j_squares(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_squares((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_step3(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_step3((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3], n[3], a[4], a[5]);
}
static uint64_t prog_call_j_signs(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_signs((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], n[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_bits(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_bits((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], n[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_keyTrip(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keyTrip(a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_keyPairs(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keyPairs((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_key4(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_key4(a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_submask(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_submask((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_kseg(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_kseg((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_showw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_showw((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_reveal(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_reveal((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], a[2], a[3]);
}
static uint64_t prog_call_j_keyPick(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_keyPick((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_j_plus(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_plus((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_unslots(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_unslots(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_keyGam(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keyGam((uint64_t)v[0], a[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_keyOut(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keyOut(a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_keyHold(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_keyHold((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], a[3], a[4]);
}
static uint64_t prog_call_j_absorb(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_absorb(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_took(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_took((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_keyS(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keyS(a[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_keyCross(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keyCross((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_key5(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_key5(a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_seginit(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_seginit((uint64_t)v[0], a[0], a[1], a[2], n[2], a[3], n[3]);
  return 0;
}
static uint64_t prog_call_j_keySeg(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keySeg((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], a[2], n[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_stepV(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_stepV(a[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_lessV(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lessV((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_stepP(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_stepP(a[0], n[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_lessP(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lessP((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3]);
  return 0;
}
static uint64_t prog_call_j_keyLess(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keyLess((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_key6(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_key6(a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_keyVals(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keyVals(a[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_num(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_num(a[0], n[0]);
}
static uint64_t prog_call_j_key11(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_key11(a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_keyCap(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_keyCap((uint64_t)v[0]);
}
static uint64_t prog_call_j_key12(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_key12(a[0], n[0], a[1], a[2], a[3], a[4], n[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_key16(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_key16(a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_keyForm(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keyForm((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3], n[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_keyStep(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_keyStep((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], n[5], a[6]);
}
static uint64_t prog_call_j_rowk(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_rowk(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_ckK0(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ckK0(a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_k7(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_k7(a[0], a[1], n[1], a[2]);
}
static uint64_t prog_call_j_k6(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_k6(a[0], n[0], a[1], a[2], a[3], a[4], a[5], a[6]);
  return 0;
}
static uint64_t prog_call_j_k2(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_k2(a[0], n[0], a[1], a[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_k4(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_k4(a[0], n[0], a[1], a[2], a[3], a[4], a[5], a[6]);
  return 0;
}
static uint64_t prog_call_j_ckK(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_ckK(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], n[5], a[6], a[7]);
}
static uint64_t prog_call_j_nextK(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_nextK(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], a[6], n[6], a[7]);
}
static uint64_t prog_call_j_enext(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_enext(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], a[6], n[6], a[7]);
}
static uint64_t prog_call_j_wide(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_wide((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_conv(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_conv((uint64_t)v[0], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_tags(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_tags((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], n[0], a[1], a[2], a[3], n[3]);
}
static uint64_t prog_call_j_shift(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_shift(a[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_file(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_file((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_write(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_write(a[0], n[0], a[1], a[2], n[2], a[3], a[4]);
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
static uint64_t prog_call_j_ldq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ldq(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_vcopy(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_vcopy(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_subq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_subq((uint32_t)v[0], (uint32_t)v[1]);
}
static uint64_t prog_call_addq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_addq((uint32_t)v[0], (uint32_t)v[1]);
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
static uint64_t prog_call_intt(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_intt(a[0]);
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
static uint64_t prog_call_j_widen(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_widen(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_formw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_formw((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_sym(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_sym((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_symbols(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_symbols((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_otags(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_otags((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], a[0], n[0], a[1], a[2], a[3], a[4], n[4]);
}
static uint64_t prog_call_j_move(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_move((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_say(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_say((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], a[0], n[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_pass(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_pass(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_run(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_run((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], a[6], n[6], a[7]);
}
static uint64_t prog_call_j_k22(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_k22(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_rho(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_rho(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_narrow(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_narrow(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_tz(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_tz(a[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_k23(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_k23(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], n[5], a[6]);
}
static uint64_t prog_call_j_tie(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_tie((uint64_t)v[0], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_weights(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_weights((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_tee(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_tee(a[0], a[1], a[2], n[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_spread(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_spread(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], n[5], a[6]);
}
static uint64_t prog_call_j_coefs(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_coefs((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_longq(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_longq((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_keytie(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_keytie(a[0], a[1], a[2], n[2], a[3], a[4]);
}
static uint64_t prog_call_j_movet(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_movet(a[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_k25(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_k25(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], a[6], n[6], a[7]);
}
static uint64_t prog_call_j_unload(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_unload(a[0], n[0], a[1], a[2], a[3], a[4], n[4], a[5]);
}
static uint64_t prog_call_j_long(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_long((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_lanes(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_lanes(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_keyin(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_keyin((uint64_t)v[0], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_addw(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_addw((uint64_t)v[0], a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_trim(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_trim((uint64_t)v[0], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_loaded(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_loaded(a[0], n[0], a[1], n[1], a[2], a[3], n[3], a[4]);
}
static uint64_t prog_call_j_post(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_post(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], a[6], n[6], a[7]);
}
static uint64_t prog_call_j_verdict(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_verdict((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3]);
}
static uint64_t prog_call_j_judge(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_judge((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], n[10], a[11], a[12]);
}
static uint64_t prog_call_j_ready(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ready((uint64_t)v[0], a[0], n[0]);
  return 0;
}
static uint64_t prog_call_j_vtag(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_vtag((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_cover(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_cover((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_seal(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_seal((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], (uint64_t)v[5], (uint64_t)v[6], a[0], n[0], a[1], a[2], a[3], a[4]);
  return 0;
}
static uint64_t prog_call_j_send(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_send(io, (uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5], a[6]);
}
static uint64_t prog_call_j_code(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_code((uint64_t)v[0], a[0], n[0]);
}
static uint64_t prog_call_j_fresh(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_fresh(a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_j_bit(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_bit((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_j_inside(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_inside(a[0], a[1]);
}
static uint64_t prog_call_j_broad(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_broad(a[0], a[1], a[2]);
}
static uint64_t prog_call_j_takes(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_takes((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], n[2]);
}
static uint64_t prog_call_shake256_1(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_shake256_1(a[0], n[0], a[1], n[1]);
  return 0;
}
static uint64_t prog_call_j_extat(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_extat((uint64_t)v[0], a[0]);
}
static uint64_t prog_call_j_seed(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_seed((uint64_t)v[0], a[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_sealu(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_sealu((uint64_t)v[0], a[0], n[0], a[1], a[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_form1(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_form1((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], a[2], a[3], a[4], a[5]);
}
static uint64_t prog_call_j_oopen(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_oopen(a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5]);
  return 0;
}
static uint64_t prog_call_j_start(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_start(io, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3]);
}
static uint64_t prog_call_j_find(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_find(a[0], n[0], a[1], n[1]);
}
static uint64_t prog_call_j_unseal(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_unseal(io, (uint64_t)v[0], a[0], n[0], a[1], n[1], a[2], a[3], n[3]);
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
static uint64_t prog_call_j_ticket(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_ticket((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_check(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_check(io, (uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], a[3], n[3]);
}
static uint64_t prog_call_j_name(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_name((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], n[1]);
}
static uint64_t prog_call_j_tally(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_tally((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2], n[2], a[3], n[3], a[4], a[5]);
}
static uint64_t prog_call_j_mine(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_mine((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], n[0], a[1], n[1], a[2], a[3], n[3], a[4]);
}
static uint64_t prog_call_j_counted(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_counted((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], n[1], a[2], n[2], a[3], a[4], a[5], n[5], a[6], a[7]);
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
static uint64_t prog_call_j_six(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_six((uint64_t)v[0], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_shifted(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_shifted(a[0], a[1], a[2], a[3]);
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
static uint64_t prog_call_j_cands(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_cands(a[0], a[1], a[2]);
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
static uint64_t prog_call_j_pick(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pick(a[0], a[1], a[2], a[3]);
}
static uint64_t prog_call_j_picks(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_picks((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1]);
}
static uint64_t prog_call_j_kitat(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_kitat(a[0]);
}
static uint64_t prog_call_j_formv(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_formv((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_owns(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_owns((uint64_t)v[0], a[0], a[1], a[2], a[3]);
  return 0;
}
static uint64_t prog_call_j_fars(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_fars((uint64_t)v[0], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_rests(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_rests((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_admits(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_admits((uint64_t)v[0], (uint64_t)v[1]);
}
static uint64_t prog_call_j_cellsum(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_cellsum((uint64_t)v[0], (uint64_t)v[1], a[0], n[0]);
}
static uint64_t prog_call_j_share(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_share((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2], a[3]);
}
static uint64_t prog_call_j_part(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_part((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_key(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_key((uint64_t)v[0], (uint64_t)v[1], a[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_shut(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_shut((uint64_t)v[0], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_pieces(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_pieces((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], a[2], n[2], a[3], a[4], a[5]);
}
static uint64_t prog_call_widen(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_widen(a[0], a[1]);
  return 0;
}
static uint64_t prog_call_cmul(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_cmul(a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_encResps(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_encResps((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], n[0], a[1], a[2], n[2], a[3], a[4]);
}
static uint64_t prog_call_j_spent(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_spent((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_form3(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_form3((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], (uint64_t)v[4], a[0], n[0], a[1], n[1], a[2], a[3], a[4], a[5]);
}
static uint64_t prog_call_j_reply(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_reply(io, (uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], n[1], a[2], a[3], n[3]);
}
static uint64_t prog_call_j_burn(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_burn((uint64_t)v[0], a[0], n[0], a[1]);
  return 0;
}
static uint64_t prog_call_j_erase(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_erase((uint64_t)v[0], a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_return(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_return((uint64_t)v[0], (uint64_t)v[1], a[0], n[0], a[1], n[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_runhash(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_runhash((uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_cx(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_cx(a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_note(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_note((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_notes(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_notes(io, (uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], n[0], a[1], a[2]);
  return 0;
}
static uint64_t prog_call_j_rowed(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_rowed(io, (uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2]);
}
static uint64_t prog_call_j_echoed(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_echoed(a[0], n[0]);
}
static uint64_t prog_call_j_claim(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_claim(a[0], n[0], a[1]);
}
static uint64_t prog_call_j_ticketed(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_ticketed(a[0], a[1], n[1], a[2], n[2]);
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
static uint64_t prog_call_j_cxof(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  p_j_cxof(a[0], a[1], a[2], n[2]);
  return 0;
}
static uint64_t prog_call_j_accuse(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_accuse(io, (uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2], a[3], n[3], a[4], n[4]);
}
static uint64_t prog_call_j_witness(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_witness(io, (uint64_t)v[0], (uint64_t)v[1], a[0], a[1], a[2], a[3]);
}
static uint64_t prog_call_j_vouched(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_vouched((uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], (uint64_t)v[3], a[0], a[1], a[2], n[2]);
}
static uint64_t prog_call_j_show(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_show(io, (uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], a[2], a[3], n[3], a[4], n[4]);
}
static uint64_t prog_call_j_held(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_j_held(io, (uint64_t)v[0], (uint64_t)v[1], (uint64_t)v[2], a[0], a[1], a[2], a[3], n[3]);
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
static uint64_t prog_call_assemble(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  return p_assemble((uint64_t)v[0], a[0], a[1], a[2], a[3], a[4], a[5], a[6]);
}
static uint64_t prog_call_j_makee(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_makee(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_keygene(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_keygene(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_batche(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_batche(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_leavee(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_leavee(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_joine(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_joine(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_firste(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_firste(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_stepe(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_stepe(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_begin(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_begin(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_phase(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_phase(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_closee(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_closee(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_handede(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_handede(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_free(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_free(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_assist(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_assist(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_hear(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_hear(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
static uint64_t prog_call_j_asm(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) {
  (void)io; (void)work; (void)v; (void)a; (void)n;
  prog_j_asm(io, work, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);
  return 0;
}
const prog_proc prog_procs[] = {
  {"sponge_xor", 0, 2, 1, {{8, 1, 25}, {0, 0, 0}}, prog_call_sponge_xor},
  {"keccak_f", 0, 0, 1, {{8, 1, 25}, {0, 0, 0}}, prog_call_keccak_f},
  {"sponge_absorb", 0, 2, 2, {{8, 1, 25}, {1, 0, -1}, {0, 0, 0}}, prog_call_sponge_absorb},
  {"store_lane", 0, 1, 1, {{1, 1, 8}, {0, 0, 0}}, prog_call_store_lane},
  {"sponge_read", 0, 0, 2, {{1, 1, -1}, {8, 0, 25}, {0, 0, 0}}, prog_call_sponge_read},
  {"sponge_squeeze", 0, 3, 2, {{8, 1, 25}, {1, 1, -1}, {0, 0, 0}}, prog_call_sponge_squeeze},
  {"kem_sha", 0, 2, 3, {{1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_kem_sha},
  {"unpack", 0, 1, 2, {{4, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_unpack},
  {"kem_csub", 0, 1, 0, {{0, 0, 0}}, prog_call_kem_csub},
  {"kem_noise", 0, 1, 2, {{4, 1, 256}, {1, 0, 32}, {0, 0, 0}}, prog_call_kem_noise},
  {"kem_red", 0, 1, 0, {{0, 0, 0}}, prog_call_kem_red},
  {"kem_ntt", 0, 0, 1, {{4, 1, 256}, {0, 0, 0}}, prog_call_kem_ntt},
  {"kem_secret", 0, 0, 2, {{4, 1, 1024}, {1, 0, 32}, {0, 0, 0}}, prog_call_kem_secret},
  {"kem_sample", 0, 2, 2, {{4, 1, 256}, {1, 0, 32}, {0, 0, 0}}, prog_call_kem_sample},
  {"kem_dot", 0, 0, 3, {{4, 1, 256}, {4, 0, 1024}, {4, 0, 1024}, {0, 0, 0}}, prog_call_kem_dot},
  {"kem_add", 0, 0, 2, {{4, 1, 256}, {4, 0, 256}, {0, 0, 0}}, prog_call_kem_add},
  {"pack", 0, 1, 2, {{1, 1, -1}, {4, 0, -1}, {0, 0, 0}}, prog_call_pack},
  {"bcopy", 0, 0, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_bcopy},
  {"kem_gen", 0, 0, 3, {{1, 1, 1568}, {1, 1, 1536}, {1, 0, 32}, {0, 0, 0}}, prog_call_kem_gen},
  {"j_used", 0, 0, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_used},
  {"j_comok", 0, 1, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_comok},
  {"j_partySlot", 0, 2, 2, {{1, 1, 608}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_partySlot},
  {"j_params", 0, 9, 1, {{1, 1, 608}, {0, 0, 0}}, prog_call_j_params},
  {"j_task", 0, 4, 6, {{1, 1, 6464}, {1, 0, 608}, {1, 0, 8}, {1, 0, 8}, {1, 0, -1}, {1, 0, 8736}, {0, 0, 0}}, prog_call_j_task},
  {"shake256_2", 0, 0, 3, {{1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_shake256_2},
  {"j_bound", 0, 1, 2, {{1, 1, 6464}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_bound},
  {"j_keyed", 0, 0, 2, {{8, 1, 2}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_keyed},
  {"bzero", 0, 0, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_bzero},
  {"j_cdiv", 0, 2, 0, {{0, 0, 0}}, prog_call_j_cdiv},
  {"j_max", 0, 2, 0, {{0, 0, 0}}, prog_call_j_max},
  {"load32", 0, 0, 1, {{1, 0, 4}, {0, 0, 0}}, prog_call_load32},
  {"load64", 0, 0, 1, {{1, 0, 8}, {0, 0, 0}}, prog_call_load64},
  {"j_pdims", 0, 0, 2, {{8, 1, 64}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_pdims},
  {"j_psize", 0, 0, 2, {{8, 1, 4}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_psize},
  {"j_offK", 0, 0, 2, {{8, 1, 18}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_offK},
  {"j_kgeo", 0, 1, 2, {{8, 1, 7}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_kgeo},
  {"j_sizeK", 0, 0, 2, {{8, 1, 4}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_sizeK},
  {"j_size", 0, 0, 2, {{8, 1, 4}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_size},
  {"j_put64", 0, 1, 1, {{1, 1, 8}, {0, 0, 0}}, prog_call_j_put64},
  {"j_room", 0, 2, 1, {{1, 1, 608}, {0, 0, 0}}, prog_call_j_room},
  {"j_ekat", 0, 3, 0, {{0, 0, 0}}, prog_call_j_ekat},
  {"vin", 0, 2, 1, {{4, 0, -1}, {0, 0, 0}}, prog_call_vin},
  {"kem_ok", 0, 0, 1, {{1, 0, 1568}, {0, 0, 0}}, prog_call_kem_ok},
  {"same", 0, 0, 2, {{1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_same},
  {"j_eks", 0, 2, 3, {{1, 0, -1}, {1, 0, 608}, {8, 0, 2}, {0, 0, 0}}, prog_call_j_eks},
  {"j_bytes", 0, 2, 0, {{0, 0, 0}}, prog_call_j_bytes},
  {"j_ld3", 0, 0, 1, {{1, 0, 3}, {0, 0, 0}}, prog_call_j_ld3},
  {"j_unpack", 0, 1, 2, {{8, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_unpack},
  {"j_st8", 0, 1, 1, {{1, 1, 8}, {0, 0, 0}}, prog_call_j_st8},
  {"j_st", 0, 0, 2, {{1, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_st},
  {"j_unpackw", 0, 1, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_unpackw},
  {"store32", 0, 1, 1, {{1, 1, 4}, {0, 0, 0}}, prog_call_store32},
  {"j_load", 0, 0, 3, {{1, 1, -1}, {1, 0, -1}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_load},
  {"sponge_start", 0, 0, 1, {{8, 1, 25}, {0, 0, 0}}, prog_call_sponge_start},
  {"cshake256_5", 0, 0, 6, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_5},
  {"cshake256_4", 0, 0, 5, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_4},
  {"j_drawn", 0, 1, 5, {{1, 1, -1}, {1, 0, 608}, {1, 0, 1568}, {1, 0, 64}, {1, 0, 72}, {0, 0, 0}}, prog_call_j_drawn},
  {"kem_intt", 0, 0, 1, {{4, 1, 256}, {0, 0, 0}}, prog_call_kem_intt},
  {"kem_compress", 0, 1, 2, {{1, 1, -1}, {4, 1, 256}, {0, 0, 0}}, prog_call_kem_compress},
  {"kem_decode", 0, 0, 2, {{4, 1, 1024}, {1, 0, 1536}, {0, 0, 0}}, prog_call_kem_decode},
  {"kem_decompress", 0, 1, 2, {{4, 1, 256}, {1, 0, -1}, {0, 0, 0}}, prog_call_kem_decompress},
  {"kem_encrypt", 0, 0, 4, {{1, 1, 1568}, {1, 0, 1568}, {1, 0, 32}, {1, 0, 32}, {0, 0, 0}}, prog_call_kem_encrypt},
  {"kem_enc", 0, 0, 4, {{1, 1, 1568}, {1, 1, 32}, {1, 0, 1568}, {1, 0, 32}, {0, 0, 0}}, prog_call_kem_enc},
  {"j_caps", 0, 3, 5, {{1, 1, -1}, {1, 0, -1}, {1, 0, 608}, {1, 0, -1}, {8, 0, 2}, {0, 0, 0}}, prog_call_j_caps},
  {"j_open", 0, 2, 8, {{1, 1, -1}, {1, 1, -1}, {1, 1, 608}, {1, 0, 8736}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_open},
  {"j_quorum", 0, 1, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_quorum},
  {"j_set", 0, 3, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_set},
  {"j_okq", 0, 1, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_okq},
  {"j_pkof", 0, 0, 3, {{1, 1, 2592}, {1, 0, 32}, {1, 0, 6144}, {0, 0, 0}}, prog_call_j_pkof},
  {"cshake256_2", 0, 0, 3, {{1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_2},
  {"cshake256_3", 0, 0, 4, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_3},
  {"j_ids", 0, 1, 4, {{1, 1, 608}, {1, 1, 65}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_ids},
  {"kem_sub", 0, 0, 2, {{4, 1, 256}, {4, 0, 256}, {0, 0, 0}}, prog_call_kem_sub},
  {"kem_decrypt", 0, 0, 3, {{1, 1, 32}, {1, 0, 1536}, {1, 0, 1568}, {0, 0, 0}}, prog_call_kem_decrypt},
  {"kem_dec", 0, 0, 5, {{1, 1, 32}, {1, 0, 1536}, {1, 0, 32}, {1, 0, 1568}, {1, 0, 1568}, {0, 0, 0}}, prog_call_kem_dec},
  {"cshake256_6", 0, 0, 7, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_6},
  {"j_pairkey", 0, 2, 6, {{1, 1, 64}, {1, 0, 32}, {1, 0, 32}, {1, 0, 65}, {1, 0, 1568}, {1, 0, 1568}, {0, 0, 0}}, prog_call_j_pairkey},
  {"j_pairs", 0, 0, 7, {{1, 1, 85672}, {1, 0, 608}, {1, 0, 1568}, {1, 0, 65}, {1, 0, -1}, {1, 0, -1}, {8, 0, 2}, {0, 0, 0}}, prog_call_j_pairs},
  {"j_dealers", 0, 0, 1, {{1, 0, 608}, {0, 0, 0}}, prog_call_j_dealers},
  {"j_npartners", 0, 0, 1, {{1, 0, 608}, {0, 0, 0}}, prog_call_j_npartners},
  {"j_nseeds", 0, 0, 1, {{1, 0, 608}, {0, 0, 0}}, prog_call_j_nseeds},
  {"j_runkeys", 0, 0, 2, {{1, 1, 85672}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_runkeys},
  {"j_rekey", 0, 0, 7, {{1, 1, 85672}, {1, 0, 608}, {1, 0, 1568}, {1, 0, 65}, {1, 0, -1}, {1, 0, -1}, {8, 0, 2}, {0, 0, 0}}, prog_call_j_rekey},
  {"j_zero", 0, 0, 1, {{8, 1, -1}, {0, 0, 0}}, prog_call_j_zero},
  {"j_digits", 0, 2, 2, {{8, 1, -1}, {1, 0, 2048}, {0, 0, 0}}, prog_call_j_digits},
  {"j_draw", 0, 3, 3, {{8, 1, 512}, {1, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_draw},
  {"j_strm", 0, 5, 2, {{8, 1, 512}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_strm},
  {"j_pfill", 0, 6, 3, {{1, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_pfill},
  {"j_rank", 0, 3, 0, {{0, 0, 0}}, prog_call_j_rank},
  {"j_pcor", 0, 5, 0, {{0, 0, 0}}, prog_call_j_pcor},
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
  {"j_prows", 0, 5, 4, {{8, 1, 8192}, {8, 1, 128}, {8, 1, 128}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_prows},
  {"j_ld", 0, 0, 2, {{8, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_ld},
  {"j_redq", 0, 1, 0, {{0, 0, 0}}, prog_call_j_redq},
  {"j_red", 0, 4, 0, {{0, 0, 0}}, prog_call_j_red},
  {"j_dot1", 0, 3, 2, {{8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_dot1},
  {"j_ppoly", 0, 9, 2, {{1, 1, -1}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_ppoly},
  {"j_pcorr", 0, 6, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_pcorr},
  {"j_powers", 0, 2, 1, {{8, 1, -1}, {0, 0, 0}}, prog_call_j_powers},
  {"j_pst", 0, 3, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_pst},
  {"j_pext", 0, 11, 2, {{1, 1, -1}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_pext},
  {"j_pdeal", 0, 14, 4, {{1, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_pdeal},
  {"j_add", 0, 3, 0, {{0, 0, 0}}, prog_call_j_add},
  {"j_had", 0, 1, 1, {{8, 1, -1}, {0, 0, 0}}, prog_call_j_had},
  {"j_vscale", 0, 2, 1, {{8, 1, -1}, {0, 0, 0}}, prog_call_j_vscale},
  {"j_pmix", 0, 4, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_pmix},
  {"j_pmask", 0, 8, 2, {{1, 1, -1}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_pmask},
  {"j_st3", 0, 1, 1, {{1, 1, 3}, {0, 0, 0}}, prog_call_j_st3},
  {"j_pack", 0, 1, 2, {{1, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_pack},
  {"j_packw", 0, 4, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_packw},
  {"j_pfirst", 0, 0, 5, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_pfirst},
  {"j_seeded", 0, 2, 1, {{8, 0, 7}, {0, 0, 0}}, prog_call_j_seeded},
  {"j_sends", 0, 2, 1, {{8, 0, 7}, {0, 0, 0}}, prog_call_j_sends},
  {"j_dealOff", 0, 1, 5, {{8, 1, 1024}, {1, 0, 608}, {8, 0, 7}, {8, 0, 7}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_dealOff},
  {"j_seedpts", 0, 0, 3, {{8, 1, -1}, {1, 0, 608}, {8, 0, 7}, {0, 0, 0}}, prog_call_j_seedpts},
  {"j_seedrows", 0, 3, 4, {{8, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 7}, {0, 0, 0}}, prog_call_j_seedrows},
  {"j_dot", 0, 3, 2, {{8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_dot},
  {"j_comb", 0, 1, 3, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_comb},
  {"j_vadd", 0, 1, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_vadd},
  {"j_dealOut", 0, 4, 5, {{1, 1, -1}, {8, 0, 1024}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 7}, {0, 0, 0}}, prog_call_j_dealOut},
  {"j_firstK", 0, 0, 5, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_firstK},
  {"j_efirst", 0, 0, 5, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_efirst},
  {"j_binds", 0, 1, 3, {{1, 1, -1}, {1, 0, 85672}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_binds},
  {"j_dealt", 0, 0, 5, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_dealt},
  {"j_begun", 0, 0, 3, {{1, 1, -1}, {1, 1, 608}, {8, 0, 4}, {0, 0, 0}}, prog_call_j_begun},
  {"j_pnsum", 0, 6, 0, {{0, 0, 0}}, prog_call_j_pnsum},
  {"j_pcnt", 0, 1, 1, {{8, 0, 64}, {0, 0, 0}}, prog_call_j_pcnt},
  {"j_ptos", 0, 1, 1, {{8, 0, 64}, {0, 0, 0}}, prog_call_j_ptos},
  {"j_pnret", 0, 4, 0, {{0, 0, 0}}, prog_call_j_pnret},
  {"j_pplan", 0, 0, 2, {{8, 1, 2320}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_pplan},
  {"j_planK", 0, 0, 2, {{8, 1, 2320}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_planK},
  {"j_plan", 0, 0, 2, {{8, 1, 2320}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_plan},
  {"j_k", 0, 0, 1, {{1, 0, 608}, {0, 0, 0}}, prog_call_j_k},
  {"j_row", 0, 9, 1, {{8, 1, 9}, {0, 0, 0}}, prog_call_j_row},
  {"j_lst", 0, 1, 2, {{8, 1, 9}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_lst},
  {"j_listed", 0, 1, 1, {{1, 0, 608}, {0, 0, 0}}, prog_call_j_listed},
  {"j_runform", 0, 0, 3, {{8, 1, 2320}, {8, 1, 9}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_runform},
  {"j_form", 0, 7, 2, {{8, 1, 2320}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_form},
  {"j_postform", 0, 0, 3, {{8, 1, 2320}, {1, 1, 1}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_postform},
  {"j_await", 0, 1, 4, {{8, 1, 2320}, {1, 1, 1}, {8, 1, 2}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_await},
  {"j_lenp", 0, 1, 0, {{0, 0, 0}}, prog_call_j_lenp},
  {"j_places", 0, 1, 2, {{8, 1, 256}, {8, 0, 512}, {0, 0, 0}}, prog_call_j_places},
  {"j_offsets", 0, 0, 2, {{8, 1, 1288}, {8, 0, 2320}, {0, 0, 0}}, prog_call_j_offsets},
  {"j_okp", 0, 3, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_okp},
  {"j_okv", 0, 5, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_okv},
  {"j_oke", 0, 1, 3, {{1, 0, -1}, {8, 0, 256}, {8, 0, 512}, {0, 0, 0}}, prog_call_j_oke},
  {"j_okw", 0, 3, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_okw},
  {"j_tail", 0, 0, 2, {{8, 0, 256}, {8, 0, 512}, {0, 0, 0}}, prog_call_j_tail},
  {"j_okt", 0, 1, 3, {{1, 0, -1}, {8, 0, 256}, {8, 0, 256}, {0, 0, 0}}, prog_call_j_okt},
  {"j_read", 0, 0, 3, {{8, 1, 1288}, {8, 0, 2320}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_read},
  {"j_hold", 0, 0, 1, {{1, 0, 608}, {0, 0, 0}}, prog_call_j_hold},
  {"j_receive", 0, 0, 4, {{1, 0, 85672}, {1, 0, 608}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_receive},
  {"cshake256_7", 0, 0, 8, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_cshake256_7},
  {"j_tag", 0, 4, 5, {{1, 1, 32}, {1, 0, 64}, {1, 0, 64}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_tag},
  {"j_checks", 0, 2, 6, {{1, 0, 85672}, {1, 0, 64}, {1, 0, -1}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 2320}, {0, 0, 0}}, prog_call_j_checks},
  {"j_rootsq", 0, 1, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_rootsq},
  {"j_view", 0, 3, 5, {{1, 1, 64}, {1, 0, 64}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_view},
  {"j_nextth", 0, 0, 6, {{1, 1, 608}, {1, 1, -1}, {1, 0, 64}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 2320}, {0, 0, 0}}, prog_call_j_nextth},
  {"j_peers", 0, 1, 2, {{8, 1, 4}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_peers},
  {"j_stop", 0, 0, 1, {{1, 0, 608}, {0, 0, 0}}, prog_call_j_stop},
  {"j_passes", 0, 1, 2, {{1, 0, 608}, {8, 0, 4}, {0, 0, 0}}, prog_call_j_passes},
  {"j_poff", 0, 0, 2, {{8, 1, 26}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_poff},
  {"j_pld", 0, 2, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_pld},
  {"j_pget", 0, 3, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_pget},
  {"j_psums", 0, 12, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_psums},
  {"j_pun", 0, 2, 1, {{8, 0, 64}, {0, 0, 0}}, prog_call_j_pun},
  {"j_pw", 0, 2, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_pw},
  {"j_pput", 0, 3, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_pput},
  {"j_phat", 0, 0, 2, {{1, 1, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_phat},
  {"j_points", 0, 1, 2, {{8, 1, -1}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_points},
  {"j_lag", 0, 2, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_lag},
  {"j_wt", 0, 2, 1, {{1, 0, 608}, {0, 0, 0}}, prog_call_j_wt},
  {"j_vsub", 0, 1, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_vsub},
  {"j_pad", 0, 4, 3, {{8, 1, 512}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_pad},
  {"j_mag", 0, 3, 0, {{0, 0, 0}}, prog_call_j_mag},
  {"j_gauss", 0, 1, 2, {{8, 1, 256}, {1, 0, 4096}, {0, 0, 0}}, prog_call_j_gauss},
  {"j_chain", 0, 4, 3, {{8, 1, 256}, {1, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_chain},
  {"j_dither", 0, 2, 4, {{8, 1, 256}, {1, 0, 64}, {1, 0, 608}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_dither},
  {"j_redp", 0, 1, 0, {{0, 0, 0}}, prog_call_j_redp},
  {"j_sgn", 0, 2, 0, {{0, 0, 0}}, prog_call_j_sgn},
  {"j_cen", 0, 1, 0, {{0, 0, 0}}, prog_call_j_cen},
  {"j_round1", 0, 3, 0, {{0, 0, 0}}, prog_call_j_round1},
  {"j_round", 0, 1, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_round},
  {"j_ld4", 0, 0, 2, {{8, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_ld4},
  {"j_rounding", 0, 5, 4, {{1, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_rounding},
  {"j_psq", 0, 1, 2, {{1, 1, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_psq},
  {"j_pdone", 0, 1, 1, {{8, 1, 4}, {0, 0, 0}}, prog_call_j_pdone},
  {"j_pstep0", 0, 1, 7, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_pstep0},
  {"j_audraw", 0, 2, 5, {{1, 1, -1}, {1, 1, 64}, {1, 1, 64}, {1, 0, 608}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_audraw},
  {"j_pret", 0, 8, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_pret},
  {"j_plb", 0, 1, 1, {{8, 0, 64}, {0, 0, 0}}, prog_call_j_plb},
  {"j_pback", 0, 1, 4, {{1, 1, -1}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_pback},
  {"j_psrc", 0, 2, 1, {{8, 0, 64}, {0, 0, 0}}, prog_call_j_psrc},
  {"j_psg", 0, 3, 2, {{1, 1, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_psg},
  {"j_pnine", 0, 4, 2, {{1, 1, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_pnine},
  {"j_plog4", 0, 0, 2, {{1, 1, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_plog4},
  {"j_opened", 0, 2, 3, {{1, 1, -1}, {1, 0, 85672}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_opened},
  {"j_rowsum", 0, 0, 2, {{8, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_rowsum},
  {"j_audit", 0, 4, 3, {{1, 1, -1}, {1, 0, -1}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_audit},
  {"j_pmb", 0, 1, 1, {{8, 0, 64}, {0, 0, 0}}, prog_call_j_pmb},
  {"j_pxb", 0, 1, 1, {{8, 0, 64}, {0, 0, 0}}, prog_call_j_pxb},
  {"j_pnp", 0, 2, 1, {{8, 0, 64}, {0, 0, 0}}, prog_call_j_pnp},
  {"j_pmx", 0, 1, 1, {{8, 0, 64}, {0, 0, 0}}, prog_call_j_pmx},
  {"j_pn6", 0, 1, 2, {{8, 0, 64}, {1, 0, 32}, {0, 0, 0}}, prog_call_j_pn6},
  {"j_pmaskno", 0, 3, 2, {{8, 0, 64}, {1, 0, 32}, {0, 0, 0}}, prog_call_j_pmaskno},
  {"j_popen", 0, 2, 3, {{1, 1, -1}, {8, 0, 64}, {1, 0, 32}, {0, 0, 0}}, prog_call_j_popen},
  {"j_pstep1", 0, 1, 8, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_pstep1},
  {"j_pres", 0, 1, 2, {{1, 0, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_pres},
  {"j_plog5", 0, 0, 2, {{1, 1, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_plog5},
  {"j_hadg", 0, 3, 1, {{8, 1, -1}, {0, 0, 0}}, prog_call_j_hadg},
  {"j_norm", 0, 0, 1, {{8, 1, -1}, {0, 0, 0}}, prog_call_j_norm},
  {"j_core", 0, 3, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_core},
  {"j_mixu", 0, 2, 2, {{8, 1, -1}, {8, 1, -1}, {0, 0, 0}}, prog_call_j_mixu},
  {"j_pmixu", 0, 2, 2, {{1, 1, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_pmixu},
  {"j_plog6", 0, 0, 2, {{1, 1, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_plog6},
  {"j_pnc", 0, 0, 3, {{1, 1, -1}, {8, 0, 64}, {1, 0, 32}, {0, 0, 0}}, prog_call_j_pnc},
  {"j_roots", 0, 1, 1, {{8, 1, -1}, {0, 0, 0}}, prog_call_j_roots},
  {"j_slottab", 0, 0, 1, {{8, 1, 1296}, {0, 0, 0}}, prog_call_j_slottab},
  {"j_copy", 0, 0, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_copy},
  {"j_tw", 0, 3, 0, {{0, 0, 0}}, prog_call_j_tw},
  {"j_lay2", 0, 3, 3, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_lay2},
  {"j_lay3", 0, 3, 3, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_lay3},
  {"j_dft", 0, 2, 3, {{8, 1, -1}, {8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_dft},
  {"j_slots", 0, 1, 3, {{8, 1, -1}, {8, 1, -1}, {8, 0, 1296}, {0, 0, 0}}, prog_call_j_slots},
  {"j_slot1", 0, 0, 3, {{8, 1, 648}, {8, 0, 256}, {8, 0, 1296}, {0, 0, 0}}, prog_call_j_slot1},
  {"j_ppolyx", 0, 1, 3, {{8, 1, 256}, {1, 0, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_ppolyx},
  {"j_plogu", 0, 0, 2, {{1, 1, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_plogu},
  {"j_padw", 0, 3, 3, {{1, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_padw},
  {"j_psumu", 0, 1, 4, {{1, 1, -1}, {8, 0, 64}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_psumu},
  {"j_pwpub", 0, 2, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_pwpub},
  {"j_pup", 0, 1, 3, {{1, 1, -1}, {8, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_pup},
  {"j_ppar", 0, 0, 1, {{1, 1, 256}, {0, 0, 0}}, prog_call_j_ppar},
  {"j_pseg", 0, 1, 3, {{8, 1, -1}, {1, 0, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_pseg},
  {"j_pregs", 0, 1, 3, {{8, 1, 1644}, {1, 0, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_pregs},
  {"j_pcell", 0, 1, 2, {{8, 0, -1}, {1, 0, 256}, {0, 0, 0}}, prog_call_j_pcell},
  {"j_poh", 0, 1, 3, {{8, 1, -1}, {8, 0, 1644}, {1, 0, 256}, {0, 0, 0}}, prog_call_j_poh},
  {"j_pscat", 0, 2, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_pscat},
  {"j_pcmp", 0, 2, 4, {{1, 1, -1}, {8, 0, 64}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_pcmp},
  {"j_pwide7", 0, 1, 4, {{1, 1, -1}, {8, 0, 64}, {8, 0, 1644}, {1, 0, 256}, {0, 0, 0}}, prog_call_j_pwide7},
  {"j_pwide8", 0, 1, 4, {{1, 1, -1}, {8, 0, 64}, {8, 0, 1644}, {1, 0, 256}, {0, 0, 0}}, prog_call_j_pwide8},
  {"j_pform", 0, 2, 1, {{8, 0, 1644}, {0, 0, 0}}, prog_call_j_pform},
  {"j_psingle", 0, 4, 3, {{1, 1, -1}, {8, 0, 64}, {8, 0, 1644}, {0, 0, 0}}, prog_call_j_psingle},
  {"j_neg", 0, 2, 0, {{0, 0, 0}}, prog_call_j_neg},
  {"j_pcoins", 0, 1, 2, {{1, 1, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_pcoins},
  {"j_pwsum", 0, 1, 1, {{8, 0, -1}, {0, 0, 0}}, prog_call_j_pwsum},
  {"j_pside", 0, 4, 6, {{1, 1, -1}, {8, 0, 64}, {8, 0, 1644}, {8, 0, 256}, {1, 0, 256}, {8, 0, 34}, {0, 0, 0}}, prog_call_j_pside},
  {"j_plast", 0, 0, 2, {{1, 1, -1}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_plast},
  {"j_pstepn", 0, 2, 8, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 64}, {0, 0, 0}}, prog_call_j_pstepn},
  {"j_pbits", 0, 1, 3, {{1, 1, -1}, {8, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_pbits},
  {"j_ptd", 0, 1, 3, {{1, 1, -1}, {8, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_ptd},
  {"j_list", 0, 0, 5, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_list},
  {"j_ckP0", 0, 0, 4, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {8, 0, 26}, {0, 0, 0}}, prog_call_j_ckP0},
  {"j_rows", 0, 10, 5, {{8, 1, -1}, {8, 0, -1}, {1, 0, -1}, {8, 0, 1288}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_rows},
  {"j_fit", 0, 3, 2, {{8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_fit},
  {"j_fits", 0, 11, 5, {{8, 1, -1}, {8, 0, -1}, {1, 0, -1}, {8, 0, 1288}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_fits},
  {"j_coin", 0, 2, 4, {{8, 1, -1}, {1, 0, -1}, {8, 0, 1288}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_coin},
  {"j_same", 0, 0, 2, {{8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_same},
  {"j_st4", 0, 0, 2, {{1, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_st4},
  {"j_off", 0, 1, 1, {{8, 0, 12}, {0, 0, 0}}, prog_call_j_off},
  {"j_split", 0, 1, 3, {{4, 1, -1}, {4, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_split},
  {"j_dotl", 0, 1, 4, {{4, 0, -1}, {4, 0, -1}, {4, 0, -1}, {4, 0, -1}, {0, 0, 0}}, prog_call_j_dotl},
  {"j_emont", 0, 1, 3, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_emont},
  {"j_vup", 0, 1, 1, {{8, 1, -1}, {0, 0, 0}}, prog_call_j_vup},
  {"j_emul", 0, 1, 3, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_emul},
  {"j_eby", 0, 1, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_eby},
  {"j_epow", 0, 2, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_epow},
  {"j_p7", 0, 0, 4, {{1, 0, 608}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_p7},
  {"j_cseg", 0, 2, 1, {{8, 1, 128}, {0, 0, 0}}, prog_call_j_cseg},
  {"j_cgeo", 0, 1, 2, {{8, 1, 12}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_cgeo},
  {"j_combw", 0, 3, 3, {{8, 1, -1}, {8, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_combw},
  {"j_montw", 0, 2, 0, {{0, 0, 0}}, prog_call_j_montw},
  {"j_mixed", 0, 4, 3, {{8, 1, 6240}, {1, 0, -1}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_mixed},
  {"j_slide", 0, 1, 2, {{8, 1, 6240}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_slide},
  {"j_slotpt", 0, 0, 1, {{8, 1, -1}, {0, 0, 0}}, prog_call_j_slotpt},
  {"j_einv", 0, 0, 2, {{8, 1, 12}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_einv},
  {"j_ups", 0, 1, 4, {{8, 1, 6240}, {1, 0, 608}, {8, 0, 12}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_ups},
  {"j_rowp", 0, 0, 7, {{8, 1, 128}, {8, 1, 6240}, {1, 0, -1}, {1, 0, 608}, {8, 0, 12}, {8, 0, 12}, {8, 0, 26}, {0, 0, 0}}, prog_call_j_rowp},
  {"j_oddtab", 0, 0, 2, {{8, 1, 1944}, {8, 1, 972}, {0, 0, 0}}, prog_call_j_oddtab},
  {"j_erows", 0, 0, 3, {{8, 1, 11664}, {8, 0, 11664}, {8, 0, 11664}, {0, 0, 0}}, prog_call_j_erows},
  {"j_turn", 0, 1, 3, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_turn},
  {"j_oddl", 0, 1, 4, {{8, 1, -1}, {8, 1, -1}, {8, 0, 1944}, {8, 0, 972}, {0, 0, 0}}, prog_call_j_oddl},
  {"j_odd", 0, 1, 4, {{8, 1, -1}, {8, 1, -1}, {8, 0, 1944}, {8, 0, 972}, {0, 0, 0}}, prog_call_j_odd},
  {"j_ctail", 0, 1, 4, {{8, 1, 23328}, {8, 0, 6240}, {8, 0, 1944}, {8, 0, 972}, {0, 0, 0}}, prog_call_j_ctail},
  {"j_cfind", 0, 1, 2, {{8, 1, 4}, {8, 0, 128}, {0, 0, 0}}, prog_call_j_cfind},
  {"j_col", 0, 1, 5, {{8, 1, 4}, {8, 1, 12}, {8, 0, 12}, {8, 0, 12}, {8, 0, 128}, {0, 0, 0}}, prog_call_j_col},
  {"j_two", 0, 0, 2, {{8, 1, 24}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_two},
  {"j_pair", 0, 1, 3, {{8, 1, 2}, {1, 0, -1}, {8, 0, 128}, {0, 0, 0}}, prog_call_j_pair},
  {"j_lane", 0, 1, 5, {{8, 1, 7776}, {8, 1, 7776}, {1, 0, -1}, {8, 0, 128}, {8, 0, 4}, {0, 0, 0}}, prog_call_j_lane},
  {"j_grow", 0, 1, 2, {{8, 1, 12}, {8, 0, 24}, {0, 0, 0}}, prog_call_j_grow},
  {"j_row8", 0, 0, 4, {{8, 1, 12}, {8, 0, 8}, {8, 0, 8}, {8, 0, 192}, {0, 0, 0}}, prog_call_j_row8},
  {"j_crows", 0, 0, 4, {{8, 1, 11664}, {8, 0, 7776}, {8, 0, 7776}, {8, 0, 192}, {0, 0, 0}}, prog_call_j_crows},
  {"j_eight", 0, 1, 13, {{8, 1, 23328}, {8, 1, 4}, {8, 1, 12}, {8, 1, 7776}, {8, 1, 7776}, {8, 1, 7776}, {8, 1, 7776}, {1, 0, -1}, {8, 0, 1944}, {8, 0, 972}, {8, 0, 12}, {8, 0, 12}, {8, 0, 128}, {0, 0, 0}}, prog_call_j_eight},
  {"j_fold1", 0, 0, 5, {{8, 1, 159744}, {1, 0, -1}, {8, 0, 6240}, {8, 0, 12}, {8, 0, 128}, {0, 0, 0}}, prog_call_j_fold1},
  {"j_axpy", 0, 2, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_axpy},
  {"j_lsig", 0, 0, 3, {{8, 1, 12}, {1, 0, 608}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_lsig},
  {"j_terma", 0, 1, 3, {{1, 1, -1}, {8, 0, -1}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_terma},
  {"j_rowq", 0, 0, 3, {{8, 1, 128}, {1, 0, 608}, {8, 0, 26}, {0, 0, 0}}, prog_call_j_rowq},
  {"j_termb", 0, 4, 2, {{1, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_termb},
  {"j_sum", 0, 3, 4, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_sum},
  {"j_p2", 0, 0, 7, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 12}, {8, 0, 12}, {8, 0, 26}, {0, 0, 0}}, prog_call_j_p2},
  {"j_masked", 0, 3, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_masked},
  {"j_elt", 0, 1, 3, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_elt},
  {"j_pts", 0, 0, 1, {{8, 1, 13312}, {0, 0, 0}}, prog_call_j_pts},
  {"j_numse", 0, 0, 4, {{8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_numse},
  {"j_lagr", 0, 1, 3, {{8, 1, -1}, {8, 0, 13312}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_lagr},
  {"j_down", 0, 1, 0, {{0, 0, 0}}, prog_call_j_down},
  {"j_cdot", 0, 0, 6, {{8, 1, 12}, {8, 1, 12}, {1, 0, -1}, {8, 0, 23328}, {8, 0, 128}, {8, 0, 4}, {0, 0, 0}}, prog_call_j_cdot},
  {"j_tdot", 0, 2, 3, {{8, 1, 12}, {8, 0, 6240}, {8, 0, 11664}, {0, 0, 0}}, prog_call_j_tdot},
  {"j_eval1", 0, 2, 5, {{1, 1, -1}, {8, 0, 6240}, {8, 0, 11664}, {8, 0, 12}, {8, 0, 128}, {0, 0, 0}}, prog_call_j_eval1},
  {"j_cmove", 0, 2, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_cmove},
  {"j_target", 0, 0, 6, {{8, 1, 12}, {1, 0, -1}, {1, 0, 608}, {8, 0, 12}, {8, 0, 12}, {8, 0, 26}, {0, 0, 0}}, prog_call_j_target},
  {"j_ctie", 0, 2, 3, {{1, 1, -1}, {8, 0, 12}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_ctie},
  {"j_edot", 0, 1, 3, {{8, 1, 12}, {1, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_edot},
  {"j_claim1", 0, 2, 5, {{1, 1, -1}, {8, 1, 12}, {8, 0, 13312}, {8, 0, 12}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_claim1},
  {"j_p3", 0, 0, 6, {{1, 1, -1}, {1, 0, 608}, {8, 0, 12}, {8, 0, 12}, {8, 0, 12}, {8, 0, 26}, {0, 0, 0}}, prog_call_j_p3},
  {"j_deni", 0, 0, 2, {{8, 1, -1}, {8, 1, -1}, {0, 0, 0}}, prog_call_j_deni},
  {"j_grow2", 0, 2, 3, {{8, 1, 24}, {4, 0, 24}, {4, 0, 24}, {0, 0, 0}}, prog_call_j_grow2},
  {"j_far", 0, 2, 5, {{8, 1, 24}, {4, 0, 159744}, {4, 0, 159744}, {8, 0, 13312}, {8, 0, 13312}, {0, 0, 0}}, prog_call_j_far},
  {"j_fold2", 0, 4, 2, {{8, 1, 159744}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_fold2},
  {"j_p4", 0, 0, 6, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 12}, {8, 0, 26}, {0, 0, 0}}, prog_call_j_p4},
  {"j_second", 0, 4, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_second},
  {"j_count", 0, 0, 1, {{8, 1, 13312}, {0, 0, 0}}, prog_call_j_count},
  {"j_lagi", 0, 0, 3, {{8, 1, -1}, {8, 0, 13312}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_lagi},
  {"j_blind", 0, 4, 3, {{8, 1, -1}, {1, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_blind},
  {"j_rest", 0, 3, 2, {{1, 1, -1}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_rest},
  {"j_claim2", 0, 3, 4, {{8, 1, 12}, {1, 1, -1}, {8, 0, 13312}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_claim2},
  {"j_p6", 0, 0, 7, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {8, 0, 12}, {8, 0, 12}, {8, 0, 32}, {8, 0, 26}, {0, 0, 0}}, prog_call_j_p6},
  {"j_ckP", 0, 0, 8, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 26}, {0, 0, 0}}, prog_call_j_ckP},
  {"j_pmove", 0, 4, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_pmove},
  {"j_pout", 0, 0, 4, {{1, 1, -1}, {8, 0, 64}, {1, 0, 32}, {1, 0, 80}, {0, 0, 0}}, prog_call_j_pout},
  {"j_pnext", 0, 0, 8, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, 32}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_pnext},
  {"j_dealRows", 0, 5, 7, {{8, 1, 65536}, {8, 0, 512}, {1, 0, -1}, {8, 0, 1288}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 7}, {0, 0, 0}}, prog_call_j_dealRows},
  {"j_vmont", 0, 1, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_vmont},
  {"j_dealIn", 0, 5, 6, {{1, 1, -1}, {1, 0, -1}, {8, 0, 1288}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 7}, {0, 0, 0}}, prog_call_j_dealIn},
  {"j_shares", 0, 0, 6, {{1, 1, -1}, {1, 0, -1}, {8, 0, 1288}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_shares},
  {"j_parts", 0, 1, 3, {{8, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_parts},
  {"j_hand", 0, 2, 5, {{1, 1, -1}, {8, 1, 4096}, {8, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_hand},
  {"j_resh4", 0, 1, 4, {{1, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_resh4},
  {"j_kmove", 0, 3, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_kmove},
  {"j_entry", 0, 1, 4, {{1, 1, -1}, {8, 1, 4}, {8, 0, 16}, {8, 0, 32}, {0, 0, 0}}, prog_call_j_entry},
  {"j_resh6", 0, 1, 8, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_resh6},
  {"j_agree", 0, 3, 8, {{8, 1, -1}, {8, 1, -1}, {8, 1, -1}, {8, 0, -1}, {1, 0, -1}, {1, 0, 608}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_agree},
  {"j_resh7", 0, 0, 4, {{1, 0, -1}, {1, 0, 608}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_resh7},
  {"j_nextR", 0, 0, 8, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, 32}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_nextR},
  {"j_squares", 0, 3, 3, {{1, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_squares},
  {"j_step3", 0, 1, 6, {{1, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_step3},
  {"j_signs", 0, 1, 4, {{8, 1, -1}, {1, 1, -1}, {1, 0, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_signs},
  {"j_bits", 0, 1, 4, {{8, 1, -1}, {1, 1, -1}, {1, 0, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_bits},
  {"j_keyTrip", 0, 0, 3, {{1, 1, -1}, {8, 0, 22628}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_keyTrip},
  {"j_keyPairs", 0, 1, 3, {{1, 1, -1}, {8, 0, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_keyPairs},
  {"j_key4", 0, 0, 3, {{1, 1, -1}, {1, 0, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_key4},
  {"j_submask", 0, 4, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_submask},
  {"j_kseg", 0, 7, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_kseg},
  {"j_showw", 0, 3, 3, {{1, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_showw},
  {"j_reveal", 0, 2, 4, {{1, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_reveal},
  {"j_keyPick", 0, 2, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_keyPick},
  {"j_plus", 0, 2, 2, {{1, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_plus},
  {"j_unslots", 0, 0, 3, {{8, 1, 256}, {8, 1, 648}, {8, 0, 1296}, {0, 0, 0}}, prog_call_j_unslots},
  {"j_keyGam", 0, 1, 2, {{8, 1, 256}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_keyGam},
  {"j_keyOut", 0, 0, 3, {{1, 1, -1}, {8, 0, 4165}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_keyOut},
  {"j_keyHold", 0, 1, 5, {{1, 1, -1}, {1, 1, -1}, {8, 1, 3840}, {8, 0, 8064}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_keyHold},
  {"j_absorb", 0, 0, 2, {{1, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_absorb},
  {"j_took", 0, 1, 3, {{1, 1, -1}, {1, 0, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_took},
  {"j_keyS", 0, 0, 4, {{8, 1, 3840}, {1, 0, -1}, {8, 0, 3840}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_keyS},
  {"j_keyCross", 0, 3, 3, {{1, 1, -1}, {8, 0, 648}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_keyCross},
  {"j_key5", 0, 0, 3, {{1, 1, -1}, {8, 0, 3840}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_key5},
  {"j_seginit", 0, 1, 4, {{8, 1, 24}, {8, 1, 24}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_seginit},
  {"j_keySeg", 0, 3, 4, {{8, 1, 3504}, {8, 1, 3504}, {1, 0, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_keySeg},
  {"j_stepV", 0, 0, 3, {{8, 1, 24}, {8, 1, 24}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_stepV},
  {"j_lessV", 0, 2, 3, {{8, 1, -1}, {8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_lessV},
  {"j_stepP", 0, 0, 4, {{8, 1, -1}, {8, 1, -1}, {8, 0, 24}, {8, 0, 24}, {0, 0, 0}}, prog_call_j_stepP},
  {"j_lessP", 0, 2, 4, {{8, 1, -1}, {8, 1, -1}, {8, 0, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_lessP},
  {"j_keyLess", 0, 4, 4, {{1, 1, -1}, {8, 1, 3504}, {8, 1, 3504}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_keyLess},
  {"j_key6", 0, 0, 2, {{1, 1, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_key6},
  {"j_keyVals", 0, 0, 3, {{8, 1, 73}, {1, 0, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_keyVals},
  {"j_num", 0, 0, 1, {{8, 0, -1}, {0, 0, 0}}, prog_call_j_num},
  {"j_key11", 0, 0, 3, {{1, 1, -1}, {1, 0, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_key11},
  {"j_keyCap", 0, 1, 0, {{0, 0, 0}}, prog_call_j_keyCap},
  {"j_key12", 0, 0, 6, {{1, 1, -1}, {8, 1, 3504}, {8, 1, 3504}, {8, 0, 73}, {1, 0, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_key12},
  {"j_key16", 0, 0, 4, {{1, 1, -1}, {8, 0, 3504}, {8, 0, 3504}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_key16},
  {"j_keyForm", 0, 1, 5, {{1, 1, -1}, {8, 0, 8064}, {8, 0, 3840}, {1, 0, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_keyForm},
  {"j_keyStep", 0, 1, 7, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 18}, {0, 0, 0}}, prog_call_j_keyStep},
  {"j_rowk", 0, 0, 3, {{8, 1, 128}, {8, 1, 5}, {8, 0, 11}, {0, 0, 0}}, prog_call_j_rowk},
  {"j_ckK0", 0, 0, 4, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {8, 0, 11}, {0, 0, 0}}, prog_call_j_ckK0},
  {"j_k7", 0, 0, 3, {{1, 0, 608}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_k7},
  {"j_k6", 0, 0, 7, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {8, 0, 12}, {8, 0, 12}, {8, 0, 32}, {8, 0, 11}, {0, 0, 0}}, prog_call_j_k6},
  {"j_k2", 0, 0, 6, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 12}, {8, 0, 11}, {0, 0, 0}}, prog_call_j_k2},
  {"j_k4", 0, 0, 7, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 12}, {8, 0, 12}, {8, 0, 11}, {0, 0, 0}}, prog_call_j_k4},
  {"j_ckK", 0, 0, 8, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 11}, {0, 0, 0}}, prog_call_j_ckK},
  {"j_nextK", 0, 0, 8, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, 32}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_nextK},
  {"j_enext", 0, 0, 8, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, 32}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_enext},
  {"j_wide", 0, 1, 2, {{8, 1, 256}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_wide},
  {"j_conv", 0, 1, 3, {{1, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_conv},
  {"j_tags", 0, 5, 4, {{1, 1, -1}, {1, 0, 85672}, {1, 0, 608}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_tags},
  {"j_shift", 0, 0, 2, {{8, 1, 3840}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_shift},
  {"j_file", 0, 3, 4, {{1, 1, -1}, {1, 0, -1}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_file},
  {"j_write", 0, 0, 5, {{1, 1, -1}, {8, 1, 4}, {1, 0, -1}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_write},
  {"shake128_2", 0, 0, 3, {{1, 0, -1}, {1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_shake128_2},
  {"rejntt", 0, 0, 2, {{4, 1, 256}, {1, 0, 1008}, {0, 0, 0}}, prog_call_rejntt},
  {"expandA", 0, 0, 2, {{4, 1, 14336}, {1, 0, 32}, {0, 0, 0}}, prog_call_expandA},
  {"j_ldq", 0, 0, 2, {{4, 1, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_ldq},
  {"vcopy", 0, 0, 2, {{4, 1, -1}, {4, 0, -1}, {0, 0, 0}}, prog_call_vcopy},
  {"subq", 0, 2, 0, {{0, 0, 0}}, prog_call_subq},
  {"addq", 0, 2, 0, {{0, 0, 0}}, prog_call_addq},
  {"ntt", 0, 0, 1, {{4, 1, 256}, {0, 0, 0}}, prog_call_ntt},
  {"ntts", 0, 0, 1, {{4, 1, -1}, {0, 0, 0}}, prog_call_ntts},
  {"arow", 0, 0, 3, {{4, 1, 256}, {4, 0, 1792}, {4, 0, 1792}, {0, 0, 0}}, prog_call_arow},
  {"intt", 0, 0, 1, {{4, 1, 256}, {0, 0, 0}}, prog_call_intt},
  {"amul", 0, 0, 3, {{4, 1, 2048}, {4, 0, 14336}, {4, 0, 1792}, {0, 0, 0}}, prog_call_amul},
  {"vadd", 0, 0, 2, {{4, 1, -1}, {4, 0, -1}, {0, 0, 0}}, prog_call_vadd},
  {"abar", 0, 0, 3, {{4, 1, 2048}, {4, 0, 14336}, {4, 0, 3840}, {0, 0, 0}}, prog_call_abar},
  {"j_widen", 0, 0, 2, {{8, 1, -1}, {4, 0, -1}, {0, 0, 0}}, prog_call_j_widen},
  {"j_formw", 0, 2, 2, {{1, 1, -1}, {1, 0, 32}, {0, 0, 0}}, prog_call_j_formw},
  {"j_sym", 0, 3, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_sym},
  {"j_symbols", 0, 6, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_symbols},
  {"j_otags", 0, 7, 5, {{1, 1, -1}, {1, 0, 85672}, {1, 0, 608}, {1, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_otags},
  {"j_move", 0, 3, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_move},
  {"j_say", 0, 6, 4, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_say},
  {"j_pass", 0, 0, 6, {{1, 0, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, 32}, {0, 0, 0}}, prog_call_j_pass},
  {"j_run", 0, 1, 8, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 32}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_run},
  {"j_k22", 0, 0, 6, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_k22},
  {"j_rho", 0, 0, 2, {{1, 1, 32}, {8, 0, 12}, {0, 0, 0}}, prog_call_j_rho},
  {"j_narrow", 0, 0, 2, {{4, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_narrow},
  {"j_tz", 0, 0, 3, {{8, 1, 2048}, {1, 0, -1}, {1, 0, 32}, {0, 0, 0}}, prog_call_j_tz},
  {"j_k23", 0, 0, 7, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_k23},
  {"j_tie", 0, 1, 3, {{1, 1, 3840}, {1, 0, 64}, {1, 0, 54}, {0, 0, 0}}, prog_call_j_tie},
  {"j_weights", 0, 1, 2, {{8, 1, 3840}, {1, 0, 3840}, {0, 0, 0}}, prog_call_j_weights},
  {"j_tee", 0, 0, 5, {{8, 1, 88}, {8, 1, 86}, {1, 0, -1}, {1, 0, 64}, {1, 0, 54}, {0, 0, 0}}, prog_call_j_tee},
  {"j_spread", 0, 0, 7, {{1, 0, -1}, {1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_spread},
  {"j_coefs", 0, 1, 2, {{8, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_coefs},
  {"j_longq", 0, 2, 4, {{8, 1, -1}, {1, 0, -1}, {8, 0, 1288}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_longq},
  {"j_keytie", 0, 0, 5, {{8, 0, 88}, {8, 0, 86}, {1, 0, -1}, {1, 0, 64}, {1, 0, 54}, {0, 0, 0}}, prog_call_j_keytie},
  {"j_movet", 0, 0, 3, {{8, 1, 2048}, {1, 0, -1}, {1, 0, 32}, {0, 0, 0}}, prog_call_j_movet},
  {"j_k25", 0, 0, 8, {{1, 0, -1}, {1, 1, -1}, {8, 1, 4}, {1, 1, 8736}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_k25},
  {"j_unload", 0, 0, 6, {{1, 1, -1}, {8, 1, 4}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_unload},
  {"j_long", 0, 3, 4, {{8, 1, -1}, {1, 0, -1}, {8, 0, 1288}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_long},
  {"j_lanes", 0, 0, 2, {{8, 1, 9720}, {8, 0, 3840}, {0, 0, 0}}, prog_call_j_lanes},
  {"j_keyin", 0, 1, 2, {{1, 1, -1}, {8, 0, 3840}, {0, 0, 0}}, prog_call_j_keyin},
  {"j_addw", 0, 1, 2, {{1, 1, -1}, {8, 0, -1}, {0, 0, 0}}, prog_call_j_addw},
  {"j_trim", 0, 1, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_trim},
  {"j_loaded", 0, 0, 5, {{1, 1, -1}, {1, 1, -1}, {1, 0, 608}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_loaded},
  {"j_post", 0, 0, 8, {{1, 1, -1}, {1, 1, -1}, {8, 1, 4}, {1, 1, 8736}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_post},
  {"j_verdict", 0, 4, 0, {{0, 0, 0}}, prog_call_j_verdict},
  {"j_judge", 0, 1, 13, {{1, 1, -1}, {1, 1, -1}, {1, 1, 608}, {1, 1, 8736}, {8, 1, 4}, {8, 1, 4}, {1, 0, 85672}, {1, 0, 64}, {1, 0, 1}, {8, 0, 2}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 2320}, {0, 0, 0}}, prog_call_j_judge},
  {"j_ready", 0, 1, 1, {{1, 1, -1}, {0, 0, 0}}, prog_call_j_ready},
  {"j_vtag", 0, 3, 3, {{1, 1, 64}, {1, 0, 64}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_vtag},
  {"j_cover", 0, 4, 3, {{1, 1, -1}, {1, 0, 64}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_cover},
  {"j_seal", 0, 7, 5, {{1, 1, -1}, {1, 1, 64}, {1, 0, 85672}, {1, 0, 608}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_seal},
  {"j_send", 0, 1, 7, {{1, 1, -1}, {1, 1, -1}, {1, 1, 608}, {1, 0, 85672}, {1, 0, 8736}, {8, 0, 4}, {8, 0, 4}, {0, 0, 0}}, prog_call_j_send},
  {"j_code", 0, 1, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_code},
  {"j_fresh", 0, 0, 2, {{1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_fresh},
  {"j_bit", 0, 1, 1, {{1, 0, 16}, {0, 0, 0}}, prog_call_j_bit},
  {"j_inside", 0, 0, 2, {{1, 0, 608}, {1, 0, 16}, {0, 0, 0}}, prog_call_j_inside},
  {"j_broad", 0, 0, 3, {{1, 0, 608}, {1, 0, 16}, {1, 0, 16}, {0, 0, 0}}, prog_call_j_broad},
  {"j_takes", 0, 1, 3, {{1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_takes},
  {"shake256_1", 0, 0, 2, {{1, 0, -1}, {1, 1, -1}, {0, 0, 0}}, prog_call_shake256_1},
  {"j_extat", 0, 1, 1, {{1, 0, 608}, {0, 0, 0}}, prog_call_j_extat},
  {"j_seed", 0, 1, 3, {{1, 1, 45}, {1, 0, -1}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_seed},
  {"j_sealu", 0, 1, 6, {{1, 1, -1}, {1, 1, 64}, {1, 0, 85672}, {1, 0, 608}, {1, 0, 64}, {1, 0, 16}, {0, 0, 0}}, prog_call_j_sealu},
  {"j_form1", 0, 3, 6, {{1, 1, -1}, {1, 0, 608}, {1, 0, 85672}, {1, 0, 64}, {1, 0, 64}, {1, 0, 16}, {0, 0, 0}}, prog_call_j_form1},
  {"j_oopen", 0, 0, 6, {{1, 1, -1}, {1, 0, -1}, {1, 0, 64}, {1, 0, 64}, {1, 0, 64}, {1, 0, 32}, {0, 0, 0}}, prog_call_j_oopen},
  {"j_start", 0, 0, 4, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_start},
  {"j_find", 0, 0, 2, {{1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_find},
  {"j_unseal", 0, 1, 4, {{1, 1, -1}, {1, 0, -1}, {1, 0, 608}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_unseal},
  {"j_late", 0, 3, 3, {{8, 1, 256}, {1, 0, 64}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_late},
  {"j_term", 0, 5, 3, {{8, 1, 10}, {1, 0, 64}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_term},
  {"j_ticket", 0, 4, 4, {{1, 1, 32}, {1, 0, 64}, {1, 0, 64}, {8, 0, 11}, {0, 0, 0}}, prog_call_j_ticket},
  {"j_check", 0, 2, 4, {{1, 1, -1}, {1, 0, -1}, {1, 0, 608}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_check},
  {"j_name", 0, 3, 2, {{1, 1, 1538}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_name},
  {"j_tally", 0, 2, 6, {{1, 0, 85672}, {1, 0, 64}, {1, 0, -1}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 2320}, {0, 0, 0}}, prog_call_j_tally},
  {"j_mine", 0, 4, 5, {{1, 0, -1}, {1, 0, -1}, {1, 0, 608}, {1, 0, -1}, {8, 0, 1288}, {0, 0, 0}}, prog_call_j_mine},
  {"j_counted", 0, 3, 8, {{8, 1, 10}, {1, 0, -1}, {1, 0, -1}, {1, 0, 608}, {1, 0, 85672}, {1, 0, -1}, {8, 0, 1288}, {8, 0, 2320}, {0, 0, 0}}, prog_call_j_counted},
  {"rd14", 0, 1, 0, {{0, 0, 0}}, prog_call_rd14},
  {"extend", 0, 0, 2, {{2, 1, 768}, {4, 0, 256}, {0, 0, 0}}, prog_call_extend},
  {"offsets", 0, 0, 2, {{2, 1, 12288}, {4, 0, 14336}, {0, 0, 0}}, prog_call_offsets},
  {"j_six", 0, 1, 2, {{1, 1, 52}, {8, 0, 10}, {0, 0, 0}}, prog_call_j_six},
  {"j_shifted", 0, 0, 4, {{2, 1, 2048}, {4, 0, 14336}, {1, 0, 8192}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_shifted},
  {"term", 0, 1, 0, {{0, 0, 0}}, prog_call_term},
  {"half", 0, 0, 2, {{2, 0, 1024}, {2, 0, 2560}, {0, 0, 0}}, prog_call_half},
  {"j_scores", 0, 0, 3, {{4, 1, 8192}, {2, 0, 12288}, {2, 0, 2048}, {0, 0, 0}}, prog_call_j_scores},
  {"j_least", 0, 0, 1, {{4, 0, 8192}, {0, 0, 0}}, prog_call_j_least},
  {"j_high", 0, 1, 3, {{4, 1, 2048}, {2, 0, 12288}, {2, 0, 2048}, {0, 0, 0}}, prog_call_j_high},
  {"j_cands", 0, 0, 3, {{1, 1, 32768}, {2, 0, 12288}, {2, 0, 2048}, {0, 0, 0}}, prog_call_j_cands},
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
  {"j_pick", 0, 0, 4, {{1, 1, 512}, {2, 0, 12288}, {2, 0, 2048}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_pick},
  {"j_picks", 0, 2, 2, {{1, 1, -1}, {8, 0, 10}, {0, 0, 0}}, prog_call_j_picks},
  {"j_kitat", 0, 0, 1, {{1, 0, 608}, {0, 0, 0}}, prog_call_j_kitat},
  {"j_formv", 0, 3, 4, {{1, 1, -1}, {1, 0, -1}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_formv},
  {"j_owns", 0, 1, 4, {{8, 1, 7680}, {8, 1, 128}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_owns},
  {"j_fars", 0, 1, 3, {{8, 1, 7680}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_fars},
  {"j_rests", 0, 5, 3, {{8, 1, 7680}, {8, 1, 60}, {8, 0, 128}, {0, 0, 0}}, prog_call_j_rests},
  {"j_admits", 0, 2, 0, {{0, 0, 0}}, prog_call_j_admits},
  {"j_cellsum", 0, 2, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_cellsum},
  {"j_share", 0, 2, 4, {{1, 0, -1}, {1, 0, -1}, {1, 0, 608}, {8, 0, 10}, {0, 0, 0}}, prog_call_j_share},
  {"j_part", 0, 4, 3, {{8, 1, 3791}, {8, 0, 7680}, {8, 0, 7680}, {0, 0, 0}}, prog_call_j_part},
  {"j_key", 0, 2, 2, {{8, 1, 10}, {8, 0, 60}, {0, 0, 0}}, prog_call_j_key},
  {"j_shut", 0, 1, 2, {{1, 1, -1}, {8, 0, 10}, {0, 0, 0}}, prog_call_j_shut},
  {"j_pieces", 0, 2, 6, {{1, 1, -1}, {8, 1, 60}, {1, 0, -1}, {1, 0, 608}, {1, 0, 85672}, {8, 0, 10}, {0, 0, 0}}, prog_call_j_pieces},
  {"widen", 0, 0, 2, {{4, 1, 256}, {1, 0, 256}, {0, 0, 0}}, prog_call_widen},
  {"cmul", 0, 0, 3, {{4, 1, -1}, {4, 0, -1}, {4, 0, 256}, {0, 0, 0}}, prog_call_cmul},
  {"j_encResps", 0, 5, 5, {{1, 1, -1}, {8, 0, 60}, {1, 0, -1}, {1, 0, 608}, {1, 0, 85672}, {0, 0, 0}}, prog_call_j_encResps},
  {"j_spent", 0, 1, 3, {{1, 1, -1}, {1, 0, -1}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_spent},
  {"j_form3", 0, 5, 6, {{1, 1, -1}, {1, 0, -1}, {1, 0, 608}, {1, 0, 85672}, {1, 0, 64}, {8, 0, 10}, {0, 0, 0}}, prog_call_j_form3},
  {"j_reply", 0, 3, 4, {{1, 1, -1}, {1, 1, -1}, {1, 0, 608}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_reply},
  {"j_burn", 0, 1, 2, {{1, 1, -1}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_burn},
  {"j_erase", 0, 1, 3, {{1, 1, -1}, {1, 0, -1}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_erase},
  {"j_return", 0, 2, 3, {{1, 1, -1}, {1, 1, -1}, {1, 0, 608}, {0, 0, 0}}, prog_call_j_return},
  {"j_runhash", 0, 2, 3, {{1, 1, 192}, {1, 0, 64}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_runhash},
  {"j_cx", 0, 0, 3, {{1, 1, 64}, {1, 0, 8813}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_cx},
  {"j_note", 0, 3, 3, {{1, 1, 32}, {1, 0, 64}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_note},
  {"j_notes", 0, 3, 3, {{1, 1, -1}, {1, 0, 8192}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_notes},
  {"j_rowed", 0, 2, 3, {{1, 1, 12192}, {1, 0, 8192}, {1, 0, 8813}, {0, 0, 0}}, prog_call_j_rowed},
  {"j_echoed", 0, 0, 1, {{1, 0, -1}, {0, 0, 0}}, prog_call_j_echoed},
  {"j_claim", 0, 0, 2, {{1, 0, -1}, {1, 0, 64}, {0, 0, 0}}, prog_call_j_claim},
  {"j_ticketed", 0, 0, 3, {{1, 0, 64}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_ticketed},
  {"j_value", 0, 0, 3, {{1, 1, 192}, {1, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_value},
  {"j_printed", 0, 0, 2, {{1, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_printed},
  {"j_cxof", 0, 0, 3, {{1, 1, 64}, {1, 0, 8813}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_cxof},
  {"j_accuse", 0, 2, 5, {{1, 1, 12192}, {1, 0, 8192}, {1, 0, 8813}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_accuse},
  {"j_witness", 0, 2, 4, {{1, 1, 12192}, {1, 0, 8192}, {1, 0, 8813}, {1, 0, 98}, {0, 0, 0}}, prog_call_j_witness},
  {"j_vouched", 0, 4, 3, {{1, 0, 8192}, {1, 0, 64}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_vouched},
  {"j_show", 0, 3, 5, {{1, 1, 12192}, {1, 0, 8192}, {1, 0, 8813}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_show},
  {"j_held", 0, 3, 4, {{1, 1, 12192}, {1, 0, 8192}, {1, 0, 8813}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_held},
  {"ballt", 0, 0, 2, {{4, 1, 256}, {1, 0, 64}, {0, 0, 0}}, prog_call_ballt},
  {"shift", 0, 1, 1, {{4, 1, 1792}, {0, 0, 0}}, prog_call_shift},
  {"vsub", 0, 0, 2, {{4, 1, -1}, {4, 0, -1}, {0, 0, 0}}, prog_call_vsub},
  {"back", 0, 0, 5, {{4, 1, 2048}, {4, 0, 14336}, {4, 0, 1792}, {4, 0, 256}, {4, 0, 2048}, {0, 0, 0}}, prog_call_back},
  {"hints", 0, 0, 3, {{1, 1, 83}, {4, 0, 2048}, {4, 0, 2048}, {0, 0, 0}}, prog_call_hints},
  {"vfrom", 0, 1, 1, {{4, 1, -1}, {0, 0, 0}}, prog_call_vfrom},
  {"assemble", 0, 1, 7, {{1, 1, 4627}, {4, 1, 1792}, {4, 0, 14336}, {1, 0, 2592}, {1, 0, 64}, {4, 0, 256}, {4, 0, 2048}, {0, 0, 0}}, prog_call_assemble},
  {"j_makee", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_makee},
  {"j_keygene", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_keygene},
  {"j_batche", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_batche},
  {"j_leavee", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_leavee},
  {"j_joine", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_joine},
  {"j_firste", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_firste},
  {"j_stepe", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_stepe},
  {"j_begin", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_begin},
  {"j_phase", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_phase},
  {"j_closee", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_closee},
  {"j_handede", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_handede},
  {"j_free", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_free},
  {"j_assist", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_assist},
  {"j_hear", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_hear},
  {"j_asm", 1, 0, 6, {{1, 1, -1}, {1, 1, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {1, 0, -1}, {0, 0, 0}}, prog_call_j_asm},
  {0, 0, 0, 0, {{0, 0, 0}}, 0}
};
