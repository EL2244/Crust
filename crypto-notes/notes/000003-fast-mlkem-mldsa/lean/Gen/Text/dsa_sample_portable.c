#include <stddef.h>
#include <stdint.h>
#include <string.h>


enum { DSA_Q = 8380417, DSA_SCRATCH = 4096 };
typedef struct { __attribute__((aligned(64))) int32_t c[256]; } dsa_poly, dsa_hat, dsa_low;
typedef struct { __attribute__((aligned(64))) uint8_t b[832]; } dsa_window;
typedef struct { __attribute__((aligned(64))) uint8_t b[1600]; } dsa_tail;
typedef struct { __attribute__((aligned(64))) const uint8_t *at[64]; } dsa_aimed;
typedef size_t dsa_sample_f(int32_t *a, const uint8_t *bytes, size_t blocks, size_t count);
typedef size_t dsa_eta_f(int8_t *s, const uint8_t *bytes, size_t count);
typedef size_t dsa_challenge_f(uint16_t *offsets, const uint8_t *bytes, size_t len, size_t tau);
typedef void dsa_pack_eta_f(uint8_t *out, const int8_t *s);
typedef void dsa_ntt_small_f(dsa_hat *out, const int8_t *s, void *scratch);
typedef void dsa_key_row_f(uint8_t *t1, uint8_t *t0, const dsa_poly *a, const dsa_hat *s, const int8_t *s2, void *scratch);
typedef size_t dsa_windows_f(dsa_window *out, const uint8_t *packed, void *scratch);
typedef void dsa_mask_ntt_f(dsa_hat *out, const uint8_t *mask, void *scratch);
typedef void dsa_commit_row_f(uint8_t *w1, dsa_low *low, const dsa_poly *a, const dsa_hat *y, void *scratch);
typedef void dsa_aim_f(dsa_aimed *out, const uint16_t *offsets, const dsa_window *s);
typedef size_t dsa_r0_f(dsa_low *low, const dsa_aimed *c, size_t further, void *scratch);
typedef size_t dsa_z_f(uint8_t *out, const uint8_t *mask, const dsa_aimed *c, size_t further, void *scratch);
typedef void dsa_prepare_f(dsa_tail *out, const uint8_t *packed, void *scratch);
typedef void dsa_ready_c_f(dsa_tail *out, const uint16_t *offsets, const dsa_tail *t, void *scratch);
typedef size_t dsa_hint_f(uint8_t *bits, const dsa_low *low, const uint8_t *w1, size_t further, const dsa_tail *c, void *scratch);
typedef size_t dsa_z_ntt_f(dsa_hat *out, const uint8_t *packed, void *scratch);
typedef void dsa_verify_c_f(dsa_tail *out, const uint16_t *offsets, const dsa_tail *t, void *scratch, const int8_t *terms);
typedef void dsa_verify_row_f(uint8_t *w1, const dsa_poly *a, const dsa_hat *z, size_t further, const dsa_tail *c, void *scratch);
typedef struct { uint64_t *s; const uint8_t *in; uint8_t *out; } dsa_job;
typedef void dsa_mask_ntt_with_f(dsa_hat *out, const uint8_t *mask, void *scratch, uint64_t *s, const uint8_t *in, uint8_t *jout);
typedef void dsa_commit_row_with_f(uint8_t *w1, dsa_low *low, const dsa_poly *a, const dsa_hat *y, void *scratch, uint64_t *s, const uint8_t *in, uint8_t *jout);
dsa_sample_f fastpq_dsa_sample_portable; dsa_eta_f fastpq_dsa_eta2_portable, fastpq_dsa_eta4_portable; dsa_challenge_f fastpq_dsa_challenge_portable; dsa_pack_eta_f fastpq_dsa_pack_eta2_portable, fastpq_dsa_pack_eta4_portable; dsa_ntt_small_f fastpq_dsa_ntt_small_portable; dsa_windows_f fastpq_dsa_windows2_portable, fastpq_dsa_windows4_portable; dsa_mask_ntt_f fastpq_dsa_mask_ntt17_portable, fastpq_dsa_mask_ntt19_portable; dsa_mask_ntt_with_f fastpq_dsa_mask_ntt17_with_portable, fastpq_dsa_mask_ntt19_with_portable; dsa_commit_row_with_f fastpq_dsa_commit_row44_with_portable, fastpq_dsa_commit_row65_with_portable, fastpq_dsa_commit_row87_with_portable; dsa_prepare_f fastpq_dsa_prepare_t0_portable, fastpq_dsa_prepare_t1_portable; dsa_key_row_f fastpq_dsa_key_row44_portable, fastpq_dsa_key_row65_portable, fastpq_dsa_key_row87_portable; dsa_commit_row_f fastpq_dsa_commit_row44_portable, fastpq_dsa_commit_row65_portable, fastpq_dsa_commit_row87_portable; dsa_r0_f fastpq_dsa_r0_44_portable, fastpq_dsa_r0_65_portable, fastpq_dsa_r0_87_portable; dsa_aim_f fastpq_dsa_aim44_portable, fastpq_dsa_aim65_portable, fastpq_dsa_aim87_portable; dsa_z_f fastpq_dsa_z_44_portable, fastpq_dsa_z_65_portable, fastpq_dsa_z_87_portable; dsa_ready_c_f fastpq_dsa_hint_c44_portable, fastpq_dsa_hint_c65_portable, fastpq_dsa_hint_c87_portable; dsa_hint_f fastpq_dsa_hint44_portable, fastpq_dsa_hint65_portable, fastpq_dsa_hint87_portable; dsa_z_ntt_f fastpq_dsa_z_ntt44_portable, fastpq_dsa_z_ntt65_portable, fastpq_dsa_z_ntt87_portable; dsa_verify_c_f fastpq_dsa_verify_c44_portable, fastpq_dsa_verify_c65_portable, fastpq_dsa_verify_c87_portable; dsa_verify_row_f fastpq_dsa_verify_row44_portable, fastpq_dsa_verify_row65_portable, fastpq_dsa_verify_row87_portable;
enum { Q = DSA_Q };
size_t fastpq_dsa_sample_portable(int32_t *a, const uint8_t *bytes, size_t blocks, size_t count) {
  for (size_t left = 56 * blocks; left > 0 && count < 256; left--, bytes += 3) {
    a[count] = bytes[0] | bytes[1] << 8 | (bytes[2] & 127) << 16;
    count += a[count] < Q;
  }
  return count;
}
static size_t eta(int8_t *s, const uint8_t *bytes, size_t count, int eta) {
  for (unsigned i = 0; i < 272 && count < 256; i++) {
    int b = bytes[i / 2] >> (i % 2 * 4) & 15;
    s[count] = (int8_t)(eta == 2 ? 2 - b + 5 * (13 * b >> 6) : 4 - b);
    count += b < (eta == 2 ? 15 : 9);
  }
  return count;
}
size_t fastpq_dsa_eta2_portable(int8_t *s, const uint8_t *bytes, size_t count) { return eta(s, bytes, count, 2); }
size_t fastpq_dsa_eta4_portable(int8_t *s, const uint8_t *bytes, size_t count) { return eta(s, bytes, count, 4); }
size_t fastpq_dsa_challenge_portable(uint16_t *offsets, const uint8_t *bytes, size_t len, size_t tau) {
  uint8_t taken[64] = {0}, term[256], place[64] = {0};
  uint64_t signs = 0;
  size_t n = 0, first = 256 - tau;
  memset(offsets, 0, 128);
  for (size_t b = 8; b < len && n < tau; b++) {
    taken[n] = bytes[b];
    n += bytes[b] <= first + n;
  }
  if (n < tau) return 0;
  memset(term, 63, sizeof term);
  for (n = 0; n < tau; n++) {
    uint8_t j = taken[n], moved = term[j];
    place[moved] = (uint8_t)(first + n);
    term[first + n] = moved;
    term[j] = (uint8_t)n;
    place[n] = j;
  }
  for (unsigned b = 0; b < 8; b++) signs |= (uint64_t)bytes[b] << 8 * b;
  for (n = 0; n < tau; n++, signs >>= 1) offsets[n] = (uint16_t)(256 + 256 * (signs & 1) - place[n]);
  return 1;
}
