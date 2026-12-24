// With -DBOUND: runs the transforms on magnitudes, to show that no input causes a 16-bit or 32-bit overflow.
// Otherwise: tests the 16-bit steps on this instruction set. Reduction, rounding and multiplication run on every 16-bit input.
// The 5-bit comparison runs on every compressed value and every x in [-29400, 29400). The 11-bit comparison runs on every
// compressed value, with every such x within 40 of a match modulo q and one in 64 of the others.
#include <stdio.h>
#include <algorithm>
#ifdef BOUND
#include "lanes.h"
using namespace fs;
int top(VM *w, int n) {
  int m = 0;
  for (int i = 0; i < n; i++) m = w[i].b > m ? w[i].b : m;
  return m;
}
template <int n> int inv(V x) {
  VM w[128];
  for (auto &y : w) y = x;
  inv1<n>(w);
  int m = 0;
  for (int c = 0; c < n; c++) {
    V y[8];
    inv2<n>(w, c, y, {});
    m = m > top(y, 8) ? m : top(y, 8);
  }
  return m;
}
int main() {
  VM w[128];
  for (auto &y : w) y = 3328;
  fwd(w);
  V u = 1664, y = top(w, 128), z = y;
  AC s = mul(u + u, y), c = mul(u, z - y), k = mul(u, y), k2 = {8 * k.b};
  for (int j = 0; j < 3; j++) mac(s, u + u, y), mac(c, u, z - y);
  V r = mont(s + c), r2 = mont(k2);
  int a = inv<16>(r), b = inv<16>(r2);
  V e = V(a) + V(3328 + 1667), f = V(b) + V(3328);
  printf("fwd out %d; products out %d, %d; inverse out %d, %d; + u, e, m %d; red2 of it %d, off by %.3f q (< .5 - "
         "53/q); overflows %d\n",
         top(w, 128), r.b, r2.b, a, b, e.b, red2(e).b, e.b * 522. / 32768 / Q, bad);
}
#else
#include "setup.h"
extern "C" int km_dq();
using namespace fs;
int g0(V v) {
  i16 x;
  memcpy(&x, &v, 2);
  return x;
}
int md_(int x) { return (x % Q + Q) % Q; }
int cp(int x, int d) { return ((x << d) + 1664) / Q & (1 << d) - 1; }
template <int B> long df() {
  long bad = 0;
  for (int f = 0; f < 1 << B; f++)
    for (int x = -29400; x < 29400; x++) {
      int d = md_(x - ((f * Q + (1 << B - 1)) >> B));
      if (B == 11 && d > 40 && d < Q - 40 && (x + f) % 64) continue;
      V F = dup(f << 15 - B), u = rmh(F, Q), t = sat<B>(red2(dup(x) - u)) + (mls(shl<15>(u), F, Q) >> 15 - B);
      bad += g0(u) != (f * Q + (1 << B - 1)) >> B ||
             !g0(gt(mx(t, dup(0)), dup(1664)) | gt(dup(-1664), mn(t, dup(0)))) != (cp(md_(x), B) == f);
    }
  return bad;
}
int main() {
  ini();
  long b = 0;
  for (int x = -32768; x < 32768; x++) {
    V v = dup(x);
    int r = g0(red3(v)), s = g0(red2(v));
    b += md_(r - x) || abs(r) > 1664 || md_(s - x) || abs(s) > (Q * 16384L + abs(x) * 522L) >> 15 ||
         (g0(rq<1>(v)) & 1) != cp(md_(x), 1);
    for (int t = 0; t < 34; t++) {
      TW z = ldt(ZT[t]);
      FOR(h, 15, int y = g0(mulc<h + 1>(v, z));
          b += md_(y - x * ZT[t][(h + 1) * TS / 32]) || abs(y) > (Q * (32768L + abs(x))) >> 16);
    }
  }
  printf("variant %c: reduce, round, multiply wrong %ld; compare 11 wrong %ld, 5 wrong %ld\n", ISA, b, df<11>(),
         df<5>());
  if (ISA == 'c') printf("division by q exact below 2^31: %d\n", km_dq());
}
#endif
