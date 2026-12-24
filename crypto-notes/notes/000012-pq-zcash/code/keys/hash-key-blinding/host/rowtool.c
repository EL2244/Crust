// rowtool prove ROWFILE < head(128) inputs(128) key(160) > proof;  rowtool verify ROWFILE LEAST < head proof;  rowtool time ROWFILE RUNS;  rowtool format ROWFILE
#include "row.h"
#include "blake3.h"
static Row R;
static int cmp(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
int main(int c, char **v) {
  static u8 f[1 << 16] __attribute__((aligned(64))), in[ROW_MAX] __attribute__((aligned(64))), out[ROW_MAX]; FILE *p = c > 2 ? fopen(v[2], "rb") : 0; if (!p) return 2;
  row_load(&R, f, fread(f, 1, sizeof f, p));
  if (v[1][0] == 'f') { for (int i = 0; i < 32; i++) printf("%02x", R.cid[i]); return 0; }
  if (v[1][0] == 'p') { if (fread(in, 1, 416, stdin) != 416 || !row_prove(&R, in, (u64 *)(in + 128), in + 256, out)) return 1; fwrite(out, 1, R.bytes, stdout); return 0; }
  if (v[1][0] == 'v') { int n = fread(in, 1, sizeof in, stdin); return !row_verify(&R, in, in + 128, n - 128, atoi(v[3])); }
  int n = atoi(v[3]); double *t = malloc(24 * n); long calls[3] = {0};
  if (fread(in, 1, 416, stdin) != 416) return 1;
  for (int i = 0; i < n; i++) { memcpy(in, &i, 4); memcpy(in + 256, &i, 4);
    for (int k = 0; k < 3; k++) { row_calls = 0; u64 a = nanos(); int ok = k ? row_verify(&R, in, out, R.bytes, k - 1) : row_prove(&R, in, (u64 *)(in + 128), in + 256, out); t[k * n + i] = (nanos() - a) * 1e-6; calls[k] += row_calls; if (!ok) return 1; } }
  const char *nm[3] = {"prove", "verify", "verify, least nonces"};
  for (int k = 0; k < 3; k++) { qsort(t + k * n, n, 8, cmp); printf("%s: median %.3f ms, 5%% %.3f, 95%% %.3f, mean calls %ld\n", nm[k], t[k * n + n / 2], t[k * n + n / 20], t[k * n + n - n / 20 - 1], calls[k] / n); }
}
