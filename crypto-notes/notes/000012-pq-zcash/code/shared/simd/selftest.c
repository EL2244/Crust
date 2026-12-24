// gcc -O2 -march=native -fno-strict-aliasing -w [-DSB=32] selftest.c -o selftest && ./selftest : known answers, and the field kernels against shift and add
#include "primitives.h"
void sx_sha(uint32_t *st, const void *d) {}
static void hex(const char *n, const void *p, int l) { printf("%s ", n); for (int i = 0; i < l; i++) printf("%02x", ((u8 *)p)[i]); puts(""); }
// BLAKE3's compression function, as in its specification
static void compress(const uint32_t *h, const uint32_t *in, uint32_t t0, uint32_t t1, uint32_t len, uint32_t flags, uint32_t *out) {
  static const int P[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8}, R[4] = {16, 12, 8, 7};
  uint32_t v[16] = {[12] = t0, t1, len, flags}, m[16], t[16]; memcpy(v, h, 32); memcpy(v + 8, IV, 16); memcpy(m, in, 64);
  for (int r = 0; r < 7; r++) {
    for (int g = 0; g < 8; g++) { int d = g / 4, a = g % 4, b = 4 + (g + d) % 4, c = 8 + (g + 2 * d) % 4, e = 12 + (g + 3 * d) % 4;
      for (int s = 0; s < 2; s++) { v[a] += v[b] + m[2 * g + s]; v[e] ^= v[a]; v[e] = v[e] >> R[2 * s] | v[e] << (32 - R[2 * s]);
        v[c] += v[e]; v[b] ^= v[c]; v[b] = v[b] >> R[2 * s + 1] | v[b] << (32 - R[2 * s + 1]); } }
    for (int i = 0; i < 16; i++) t[i] = m[P[i]];
    memcpy(m, t, 64); }
  for (int i = 0; i < 8; i++) out[i] = v[i] ^ v[8 + i];
}

int main() {
  fields();
  u8 k[32], p[16]; Z key[2], rk[15];
  for (int i = 0; i < 32; i++) k[i] = i;
  for (int i = 0; i < 16; i++) p[i] = 0x11 * i;
  for (int i = 0; i < 2; i++) key[i] = _mm512_broadcast_i32x4(_mm_loadu_si128((__m128i *)k + i));
  sched(key, rk); Z c = enc(_mm512_broadcast_i32x4(_mm_loadu_si128((__m128i *)p)), rk);
  hex(SB == 16 ? "FIPS 197, C.1:" : "FIPS 197, C.3:", &c, 16);
  uint32_t h[8], x[16] = {0}, w[8]; Z cv[8], m[16], o[8]; int same = 1;
  compress(IV, x, 0, 0, 0, 11, w); hex("BLAKE3 of the empty string:", w, 32);
  for (int i = 0; i < 128; i++) ((uint32_t *)cv)[i] = i * 0x9e3779b9u;
  for (int i = 0; i < 256; i++) ((uint32_t *)m)[i] = i * 0x85ebca6bu;
  b3(cv, m, 3, 77, o);
  for (int l = 0; l < 16; l++) {
    for (int i = 0; i < 8; i++) h[i] = ((uint32_t *)(cv + i))[l];
    for (int i = 0; i < 16; i++) x[i] = ((uint32_t *)(m + i))[l];
    compress(h, x, 48 + l, 77, 64, 16, w);
    for (int i = 0; i < 8; i++) same &= w[i] == ((uint32_t *)(o + i))[l]; }
  printf("16 lanes agree with that compression function: %d\n", same);
  u128 a = 3, b = 5; int ok = 1;
  for (int i = 0; i < 1000; i++) { u128 t = km(a, b); ok &= kf(a, b) == t && app(BW, app(FW, a)) == a; a = b ^ (u128)i << 100; b = t; }
  for (int x = 0; x < 256; x++) for (int y = 0; y < 256; y++) { Z t = AF(_mm512_set1_epi8(y), B64(MT[x])); ok &= *(u8 *)&t == gm(x, y); }
  printf("field kernels agree: %d\n", ok);
  return !(same && ok);
}
