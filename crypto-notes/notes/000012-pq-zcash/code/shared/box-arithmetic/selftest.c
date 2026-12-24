// clang -O2 -march=native -w selftest.c -lm -lpthread -o selftest && ./selftest : a known answer, products against schoolbook products, and moments of the samplers
#include "../../delivery/private-batch-lookup/box/arith.h"   // sets the parameters, then includes arith.h of this folder
int main() {
  init(); gini();
  u32 k[8] = {0}, s[256], w[16]; xof(s, sizeof s, k, 0, 0, 0);
  for (int i = 0; i < 16; i++) w[i] = s[16 * i];
  printf("RFC 8439, A.1, vector 1: "); for (int i = 0; i < 64; i++) printf("%02x", ((u8 *)w)[i]); puts("");
  static vd a[N], b[N]; static i64 c[N]; int ok = 1;
  for (int i = 0; i < N; i++) for (int l = 0; l < VL; l++) a[i][l] = l ? ce(rnd() >> 1) : Q / 2, b[i][l] = l ? ce(rnd() >> 1) : -Q / 2;
  static vd x[N], y[N]; memcpy(x, a, sizeof a); memcpy(y, b, sizeof b); ntt(x); ntt(y);
  for (int i = 0; i < N; i++) x[i] = mv(rd(x[i]), rd(y[i]));
  intt(x);
  for (int l = 0; l < VL; l++) { memset(c, 0, sizeof c);
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { i64 t = (__int128)a[i][l] * b[j][l] % Q; c[(i + j) % N] = (c[(i + j) % N] + (i + j < N ? t : -t)) % Q; }
    for (int i = 0; i < N; i++) ok &= ce(c[i]) == x[i][l]; }
  printf("products modulo X^2048 + 1 agree: %d\n", ok);
  static i16 e[N], e2[N]; static i64 f[N], f2[N]; double v = 0, u = 0, sd = 0x1p40; int same = 1;
  for (int t = 0; t < 200; t++) { gau(e, k, t, 1); flood(f, sd, k, t, 2); for (int i = 0; i < N; i++) v += e[i] * e[i], u += f[i] / sd * f[i] / sd;
    if (t < 3) { FRC = 1; gau(e2, k, t, 1); flood(f2, sd, k, t, 2); FRC = 0; same &= !memcmp(e, e2, sizeof e) && !memcmp(f, f2, sizeof f); } }
  printf("variance over its target, 409,600 draws: errors %.3f, flooding %.3f; the 224-bit paths give the same draws: %d\n", v / 200 / N / (EB / 2. / EA), u / 200 / N, same);
  return !(ok && same);
}
