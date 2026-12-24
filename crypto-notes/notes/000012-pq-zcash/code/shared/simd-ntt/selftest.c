// gcc -O2 -march=native -w -DW=4|8|16 selftest.c -o selftest && ./selftest : products by the transform against schoolbook products
#include "ntt.h"
int main() {
  int bad = 0;
  for (int n = 256; n <= 2048; n *= 2) {
    u32 q = (1u << 30) + 1; do q -= 2 * n; while (!isp(q));
    P p; mk(&p, n, q); u32 *a = al(4 * n), *b = al(4 * n), *c = al(4 * n);
    for (int i = 0; i < n; i++) a[i] = i ? rn() % q : q - 1, b[i] = rn() % q;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { u64 t = (u64)a[i] * b[j] % q; int k = (i + j) % n; c[k] = (c[k] + (i + j < n ? t : q - t)) % q; }
    ntt(&p, a); ntt(&p, b);
    V vq = bc(q), qn = bc(-p.qinv), *x = (V *)a, *y = (V *)b;
    for (int i = 0; i < n / W; i++) { V r = mred(MUL(x[i], y[i]), MUL((V64)x[i] >> 32, (V64)y[i] >> 32), vq, qn); x[i] = MIN(r, r - vq - vq); }
    intt(&p, a, ((u64)p.ni << 32) % q);
    int wrong = memcmp(a, c, 4 * n) != 0; bad |= wrong;
    printf("W %d n %d q %u: %s\n", W, n, q, wrong ? "WRONG" : "equal");
  }
  return bad;
}
