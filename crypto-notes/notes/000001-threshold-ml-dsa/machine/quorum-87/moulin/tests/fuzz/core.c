/* core TRACE ROUNDS A.so [B.so]: calls recorded by stage.py (TRACE=), with changed answers, lengths, positions, hints and starts, on blocks of exact size; builds of core.c must reply alike. */
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint8_t u8; typedef uint64_t u64; static u64 s = 88172645463325252ULL; static u64 rnd(u64 n) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s % n; } /* xorshift64 (Marsaglia) */
int main(int c, char **v) { u8 *(*f[2])(), *z[2][3] = {{0}}; u64 calls = 0, bent = 0, bad = 0, said[10] = {0}; for (int k = 3; k < c; k++) f[k - 3] = (u8 *(*)())dlsym(dlopen(v[k], RTLD_NOW), "core");
  for (int r = 0; r < atoi(v[2]); r++) { FILE *t = fopen(v[1], "rb"); uint32_t h[5]; u64 rate = 1;
    while (fread(h, 4, 5, t) == 5) { int e = h[0], p = e > 4, open = e % 5 == 0; u8 *a[4]; u64 n[4], m[2]; u8 *o[2];
      for (int i = 0; i < 4; i++) if (fread(a[i] = malloc(n[i] = h[1 + i]), 1, h[1 + i], t) != n[i]) return 2;
      if (open) { rate = (u64[]){4, 20, 100, 1000}[rnd(4)]; for (int k = 0; k < c - 3; k++) { free(z[k][p]), z[k][p] = calloc(1, 1 << 20); if (!p) free(z[k][2]), z[k][2] = calloc(1, 1 << 25); } }
      if (!rnd(rate)) { int i = open ? rnd(4 - 2 * p) : 0, how = rnd(4); u64 l = n[i]; bent++;
        if (!open && e % 5 != 1) for (u64 u = 0; u < l; u++) a[0][u] = rnd(u || e % 5 != 3 ? 256 : 128);
        else if (how == 0 && !open) a[1][0] = rnd(rnd(2) ? 128 : 8);
        else if (how == 1) { l = (u64[]){0, 1, 16, 33, 64 + 16 * rnd(2), 5440, l + 1, l ? l - 1 : 0, rnd(99999), 1 << 24}[rnd(10)]; u8 *b = calloc(1, l); memcpy(b, a[i], l < n[i] ? l : n[i]); free(a[i]); a[i] = b; n[i] = l; }
        else for (u64 u = rnd(how == 2 ? 3 : 300) + 1; l && u--;) a[i][rnd(4) ? rnd(l) : open && i == 2 ? (2600 + rnd(4)) % l : rnd(l < 200 ? l : 200)] = rnd(3) ? rnd(256) : 255; }
      for (int k = 0; k < c - 3; k++) o[k] = f[k](e, z[k][p], 1ULL << 20, p ? 0 : z[k][2], p ? 0ULL : 1ULL << 25, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], m + k);
      calls++; said[e] += m[0] > 3; bad += !o[0] || (c > 4 && (m[0] != m[1] || memcmp(o[0], o[1], m[0])));
      for (int k = 0; k < c - 3; k++) free(o[k]);
      for (int i = 0; i < 4; i++) free(a[i]); }
    fclose(t); }
  printf("%lu calls, %lu changed, %lu differ; with replies: %lu next, %lu call, %lu claim, %lu and %lu in disputes\n", calls, bent, bad, said[2], said[3], said[4], said[7], said[8]); return !!bad; }
