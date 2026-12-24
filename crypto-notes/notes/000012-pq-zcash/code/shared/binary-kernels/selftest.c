// gcc -O2 -march=native -fno-strict-aliasing -w selftest.c -o selftest && ./selftest : known answers for the hashes, and the vector kernels against the scalar ones
#include "field.h"
typedef uint32_t u32;
#include "blake3.h"
#include "field8.h"

static u64 s = 1; static int all = 1;
static u64 rnd() { return s = s * 6364136223846793005ull + 1442695040888963407ull; }
static F rf() { u64 a = rnd(); return _mm_set_epi64x(a, rnd()); }
static u128 slow(u128 a, u128 b) { u128 r = 0; for (; b; b >>= 1, a = a << 1 ^ (a >> 127 ? 0x87 : 0)) if (b & 1) r ^= a; return r; }
static void hex(const char *n, const void *p) { printf("%s ", n); for (int i = 0; i < 32; i++) printf("%02x", ((u8 *)p)[i]); puts(""); }
static void sponge(const char *n, int rounds, u8 pad) {  // the empty message at rate 136
  u64 a[25] = {pad}; a[16] = 1ull << 63; V v[25];
  for (int i = 0; i < 25; i++) v[i] = _mm512_set1_epi64(a[i]);
  kp(a, rounds); kp8(v, rounds); hex(n, a);
  int ok = 1; for (int i = 0; i < 200; i++) ok &= ((u64 *)v)[i] == a[i / 8];
  printf("  eight states agree: %d\n", ok); all &= ok;
}

int main() {
  f_init();
  sponge("SHA3-256 of the empty string", 24, 6);
  sponge("TurboSHAKE256 of the empty string", 12, 0x1f);
  u32 m[16] = {0}, o[16]; b3c(B3IV, m, 0, 0, 11, o); hex("BLAKE3 of the empty string", o);
  V cv[8], mv[16], lo[8], hi[8]; int ok = 1;
  for (int i = 0; i < 128; i++) ((u32 *)cv)[i] = rnd() >> 32;
  for (int i = 0; i < 256; i++) ((u32 *)mv)[i] = rnd() >> 32;
  b3c16(cv, mv, IOTA16, 64, 27, lo, hi);
  for (int l = 0; l < 16; l++) { u32 k[8];
    for (int i = 0; i < 16; i++) m[i] = ((u32 *)(mv + i))[l];
    for (int i = 0; i < 8; i++) k[i] = ((u32 *)(cv + i))[l];
    b3c(k, m, l, 64, 27, o);
    for (int i = 0; i < 8; i++) ok &= o[i] == ((u32 *)(lo + i))[l] && o[8 + i] == ((u32 *)(hi + i))[l]; }
  printf("  16 lanes agree: %d\n", ok); all &= ok;
  int mul = 1, inv = 1;
  for (int t = 0; t < 1000; t++) { F a[8], b[8], c[4]; E x, y;
    for (int i = 0; i < 8; i++) ep(&x, i, a[i] = rf()), ep(&y, i, b[i] = rf());
    E z = em(x, y), w = einv(x); VS(c, vm(VL(a), VL(b)));
    for (int i = 0; i < 8; i++) { u128 p = slow(fu(a[i]), fu(b[i]));
      mul &= fu(fm(a[i], b[i])) == p && fu(eg(&z, i)) == p && (i > 3 || fu(c[i]) == p);
      inv &= fe(fm(a[i], finv(a[i])), F1) && fe(eg(&w, i), finv(a[i])); } }
  printf("products in GF(2^128) by one, four and eight agree with shift and add: %d; inverses: %d\n", mul, inv);
  // the transform evaluates sum_i a_i X_i, where X_i is the product of s_k(x) over the bits k of i, and s_k is x^2 + x iterated k times
  enum { M = 6, BASE = 192 }; F a[1 << M], e[1 << M]; ok = 1;
  for (int i = 0; i < 1 << M; i++) e[i] = a[i] = rf();
  fft(e, M, BASE);
  for (int p = 0; p < 1 << M; p++) { F v = F0;
    for (int i = 0; i < 1 << M; i++) { F x = a[i]; for (int k = 0; k < M; k++) if (i >> k & 1) x = fm(x, sk(k, WF[BASE + p])); v = fx(v, x); }
    ok &= fe(v, e[p]); }
  ifft(e, M, BASE);
  printf("the FFT agrees with direct evaluation: %d; the inverse undoes it: %d\n", ok, !memcmp(a, e, sizeof a));
  return !(all && mul && inv && ok && !memcmp(a, e, sizeof a));
}
