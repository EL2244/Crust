// wallets n seed file [cheat [processes]]: writes n proofs for distinct paths, and checks them. REF=k runs the reference verifier on the first k. SKIP=mask and LAX=mask switch checks off.
#include "prover.h"
#include <unistd.h>
#include <fcntl.h>
#include <sys/wait.h>
#include <sys/random.h>
static int cmp(const void* a, const void* b) { double x = *(double*)a, y = *(double*)b; return x < y ? -1 : x > y; }
int main(int c, char** v) { int n = atoi(v[1]), cheat = c > 4 ? atoi(v[4]) : 0, np = c > 5 ? atoi(v[5]) : 1, ref = getenv("REF") ? atoi(getenv("REF")) : 0; u64 seed = atoll(v[2]);
  wallet_init(); if (getenv("SKIP")) skip = atoi(getenv("SKIP")); if (getenv("LAX")) lax = atoi(getenv("LAX")); int fd = open(v[3], O_RDWR | O_CREAT | O_TRUNC, 0644); double* r = mmap(0, 8 * (12L * n + 64), 3, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  for (int p = 0; p < np; p++) if (!fork()) { static u8 w[RWIRE + 256], key[32], fresh[32], x[32]; static Path path; static Kept k; Kept* kk[8] = {&k, &k, &k, &k, &k, &k, &k, &k}; Chal ch;
    for (int i = p; i < n; i += np) { u64 s[4] = {seed, i}; if (getrandom(key, 32, 0) != 32 || getrandom(fresh, 32, 0) != 32) abort(); make_path((u8*)s, cheat, &path, x); memset(tm_, 0, 64);
      double t = now(); int ok = prove(key, fresh, x, &path, w, cheat); r[i] = now() - t; memcpy(r + 3 * n + 8 * i, tm_, 64);
      int sk = skip; skip = 0; int a = coins(w, &ch) ? (skip = 16, check_algebra(w, &ch, &k) | (skip = 0, check_algebra(w, &ch, &k)) | 32 * !!check_hashes(kk, 0, 0)) : 64; skip = sk;
      r[n + i] = ok ? a : 128; r[2 * n + i] = i < ref && reference(w) != a; if (pwrite(fd, w, RWIRE, (off_t)i * RWIRE) != RWIRE) abort(); }
    _exit(0); }
  while (wait(0) > 0); int acc = 0, why[8] = {0}, dis = 0; double s[8] = {0}, m = 0;
  for (int i = 0; i < n; i++) { int a = r[n + i]; acc += !(a & ~skip); for (int b = 0; b < 8; b++) why[b] += a >> b & 1; dis += r[2 * n + i]; m += r[i] / n; for (int k = 0; k < 8; k++) s[k] += r[3 * n + 8 * i + k] / n; }
  qsort(r, n, 8, cmp); printf("rounds %d cheat %d skip %d: %d proofs of %d bytes after x, %d calls, accepted %d; failing g %d z1 %d z2 %d z3 %d V0 %d hash %d coins %d refused %d; reference differs %d/%d",
    HR, cheat, skip, n, RWIRE - 32, NCALL, acc, why[0], why[1], why[2], why[3], why[4], why[5], why[6], why[7], dis, ref < n ? ref : n);
  printf(" | wallet ms min %.1f median %.1f mean %.1f p99 %.1f: rows %.2f commit %.2f g %.2f P %.2f z %.2f grind %.2f open %.2f check %.2f\n", r[0], r[n / 2], m, r[n * 99 / 100], s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]); }
