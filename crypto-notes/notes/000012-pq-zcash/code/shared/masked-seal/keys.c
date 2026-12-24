// The prover's own calls to G: keys, masks and the witness digest (Sections 6 and S2). Kinds 10 and 11.
#include "seal.h"
void key1(u64 k1[8], int attempt, const u8 o[56], const u8 secret[32], Dg code) {
  u64 in[16] = {tag(10, 0, 1, 0, 0, attempt)}; memcpy(in + 1, o, 56); memcpy(in + 8, secret, 32); memcpy(in + 12, &code, 32); G(in, k1);
}
void key2(u64 k2[8], const u64 k1[8], Dg sid, Dg dg) {
  u64 in[16] = {tag(10, 0, 0, 0, 0, 0)}; memcpy(in + 1, k1, 56); memcpy(in + 8, &sid, 32); memcpy(in + 12, &dg, 32); G(in, k2);
}
// calls 0, 1, ... of one class, 64 bytes each; n is a multiple of 8
static void mask_fill(V *out, size_t n, int class, const u64 k2[8], Dg sid) {
#pragma omp parallel for
  for (size_t i = 0; i < n; i += 8) {
    V in[16], o[8];
    in[0] = _mm512_add_epi64(_mm512_set1_epi64(tag(10, class, 0, 0, 0, i)), _mm512_set_epi64(7ull << 32, 6ull << 32, 5ull << 32, 4ull << 32, 3ull << 32, 2ull << 32, 1ull << 32, 0));
    for (int j = 0; j < 15; j++) in[1 + j] = _mm512_set1_epi64(j < 8 ? k2[j] : j < 12 ? sid.w[j - 8] : 0);
    G8(in, o); t8(o); for (int j = 0; j < 8; j++) VS(out + i + j, o[j]);
  }
}
void masks(const Format *f, Table *T, const u64 k2[8], Dg sid) {
  mask_fill((V *)T->f[0], 8 * LOW, 1, k2, sid); mask_fill((V *)T->f[LOW], 8 * PADS, 2, k2, sid);
  mask_fill((V *)T->f[RING], 8 << (f->ub - 7), 3, k2, sid); mask_fill((V *)T->pi, f->lv[0].k / 4, 4, k2, sid);
}
void dg_chain8(const V *lanes, int n, V out[4]) {
  V in[16]; for (int i = 0; i < 4; i++) out[i] = ZE;
  for (int j = 0; 11 * j < n; j++) {
    in[0] = _mm512_set1_epi64(tag(11, 0, 0, 0, 0, j));
    for (int i = 0; i < 4; i++) in[1 + i] = out[i];
    for (int i = 0; i < 11; i++) in[5 + i] = 11 * j + i < n ? lanes[11 * j + i] : ZE;
    G8d(in, out);
  }
}
Dg dg_join(const Dg *slot, int n) {
  u64 o[8] = {0};
  for (int i = 0; i < n; i++) { u64 in[16] = {tag(11, 1, 0, 0, 0, i)}; memcpy(in + 1, o, 32); memcpy(in + 5, slot + i, 32); G(in, o); }
  return (Dg){{o[0], o[1], o[2], o[3]}};
}
Dg code_digest(const u8 *b, size_t len) {
  u64 o[8] = {len};
  for (size_t i = 0; 88 * i < len; i++) { u64 in[16] = {tag(11, 2, 0, 0, 0, i)}; memcpy(in + 1, o, 32); memcpy(in + 5, b + 88 * i, len - 88 * i < 88 ? len - 88 * i : 88); G(in, o); }
  return (Dg){{o[0], o[1], o[2], o[3]}};
}
