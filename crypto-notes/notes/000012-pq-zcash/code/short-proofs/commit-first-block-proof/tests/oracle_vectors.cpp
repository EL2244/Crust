// oracle_vectors.cpp : prints (kernel, x0..20, y) for every kind and kernel on random lanes
extern "C" {
#include "field.h"
}
#include <algorithm>
#include "field8.h"
#include "oracle_calls.h"
static u64 s_ = 88172645463325252ull;
static u64 R() {
  s_ ^= s_ << 13;
  s_ ^= s_ >> 7;
  return s_ ^= s_ << 17;
}
static u64 tg(u64 k) { return R() & 0x00ffff00ffffffffull | k << 32; }
static void pr(const char *n, const u64 *x, int s, const u64 *y, int t, int m) {
  printf("%s", n);
  for (int i = 0; i < 21; i++) printf(" %lx", x[i * s]);
  printf(" :");
  for (int i = 0; i < m; i++) printf(" %lx", y[i * t]);
  puts("");
}
static int no(u64 t) {
  int c = ocl(t >> 32);
  return c == 1 ? 21 : c == 2 ? 24 : 4;
}
int main() {
  alignas(64) u64 x[400], y[400];
  for (int r = 0; r < 20; r++) {
    for (int k = 0; k < 16; k++) {
      for (int i = 0; i < 400; i++) x[i] = R();
      x[20] = tg(k);
      memcpy(y, x, 200);
      ob1(y);
      pr("ob1", x, 1, y, 1, no(x[20]));
      for (int m = 0; m < 2; m++) {
        for (int i = 0; i < 8; i++) x[160 + i] = tg(m ? R() % 16 : k);
        memcpy(y, x, 1600);
        ob8(y);
        for (int i = 0; i < 8; i++) pr("ob8", x + i, 8, y + i, 8, no(x[160 + i]));
      }
#ifdef __AVX512VL__
      V *v = (V *)x;
      for (int i = 0; i < 16; i++) x[160 + i % 8 + i / 8 * 200] = tg(k);
      if (k == 2 || k == 13) {
        V *p[5] = {v, v + 4, v + 8, v + 12, v + 16}, *q[5] = {v + 25, v + 29, v + 33, v + 37, v + 41};
        oc16((V *)y, p, q, v[20], v[45], k > 2);
        for (int i = 0; i < 16; i++) pr("oc16", x + i % 8 + i / 8 * 200, 8, y + i % 8 + i / 8 * 32, 8, 4);
      }
      if (k == 3) {
        memcpy(v + 25, v + 8, 512);
        on16((V *)y, v, v[20], v[45]);
        for (int i = 0; i < 16; i++) pr("on16", x + i % 8 + i / 8 * 200, 8, y + i % 8 + i / 8 * 32, 8, 4);
      }
#endif
    }
    x[20] = tg(1) & ~0xffff0000ull;
    ON n(x);
    y[0] = r % 9;
    y[1] = n.find((O1)x[20], 1 << 30, (1 << r % 9) - 1);
    n.pos(y[1], y - 4, 28);
    pr("find", x, 1, y, 1, 16);
  }
}
