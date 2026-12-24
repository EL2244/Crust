/* stores.c: sizes of a store (public and secret part) in MB, from the function sizes of caller/glue.c, over the starts that the calling program admits. Built and run by stores.sh. */
#include <stdint.h>
#include <stdio.h>
void sizes(const uint8_t *hd, uint64_t *pub, uint64_t *sec);
static double mb(int kind, int f, int f2, int K, int kap, int m, int rest) { uint8_t hd[608] = {0}; uint64_t a, b;
  hd[1] = kind; hd[3] = f; hd[4] = f2; hd[5] = K; hd[6] = kap; hd[7] = m; hd[8] = rest; sizes(hd, &a, &b); return (a + b) / 1e6; }
typedef struct { double lo, hi; char at[2][80]; } range;
#define SEE(r, x, ...) do { double v = x; if (!r.lo || v < r.lo) r.lo = v, sprintf(r.at[0], __VA_ARGS__); if (v > r.hi) r.hi = v, sprintf(r.at[1], __VA_ARGS__); } while (0)
static void show(const char *s, range r) { printf("%s: %.2f (%s) to %.2f (%s)\n", s, r.lo, r.at[0], r.hi, r.at[1]); }
int main(void) { int more = 3, K = 32;      /* a committee that receives shares has 2f + more parties or more */
  range kg = {0}, rs = {0}, pk = {0};
  for (int f = 1; f <= 63; f++) for (int n = 2 * f + 1; n <= 128; n++) {
    if (n >= 2 * f + more) SEE(kg, mb(1, f, 0, 0, 0, n, 0), "N %d, f %d", n, f);
    for (int g = 1; g <= 63; g++) for (int n2 = 2 * g + more; n2 <= 128; n2++) SEE(rs, mb(3, f, g, 0, 0, n, n2), "%d old, f %d; %d new, f %d", n, f, n2, g);
    for (int kap = 2; 2 * (f + kap) - 1 <= n; kap++) for (int w = 2 * f + 1; w <= n; w++) SEE(pk, mb(4, f, 0, K, kap, w, n - w), "%d parties, %d signers, f %d, packing %d, K %d", n, w, f, kap, K); }
  show("key generation", kg); show("resharing", rs); show("batch", pk);
  int at[3][4] = {{3, 1, 5, 2}, {17, 8, 25, 5}, {67, 33, 100, 16}};
  for (int i = 0; i < 3; i++) { int *x = at[i]; printf("%d of %d, f %d: key generation %.2f, resharing by %d to the same sizes %.2f, batch of 32 at packing %d %.2f\n", x[0], x[2], x[1],
    mb(1, x[1], 0, 0, 0, x[2], 0), x[0], mb(3, x[1], x[1], 0, 0, x[0], x[2]), x[3], mb(4, x[1], 0, 32, x[3], x[0], x[2] - x[0])); }
  return 0; }
