// The device code on a host, with the host's own parts (Rand and the output signer), for long runs.
//   host sign FIRST N    signs N requests, and prints for each the counts of its steps and the bytes that the coder used
//   host bottom N P      pass rates and coder lengths for N randomizers, from P responses each
//   host run < input     one request as the emulator reads it; prints the counts and the reply
//   host find < input    seed, id and rs; prints the counter of the try at which Rand stops
//   host along SEED N    mean and mean square of the part of z along c s, over N accepted trials
//   host first N         signs with a pick that always takes the first entry, and estimates the key from c and z
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <math.h>
static long keys, trials, lists, loops_, repeats, longs, far, bytes; static int stuck;
static void response(void);
#define STAT(x) x
#define memcpy device_memcpy
#define memset device_memset
#include "device.c"
#undef memcpy
#undef memset
#include "signer.c"
void b3_short(u32 *out, const u32 *cv, const u32 *m, u32 counter, u32 lf) {
  static const u8 P[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8}; u32 v[16], w[16], t[16], h[8];
  memcpy(h, cv, 32); memcpy(v, cv, 32); memcpy(v + 8, B3_IV, 16); memcpy(w, m, 64); v[12] = counter; v[13] = 0; v[14] = lf & 255; v[15] = lf >> 8 & 255;
#define R(x, n) ((x) >> n | (x) << (32 - n))
#define G(a, b, c, d, i) v[a] += v[b] + w[i], v[d] = R(v[d] ^ v[a], 16), v[c] += v[d], v[b] = R(v[b] ^ v[c], 12), v[a] += v[b] + w[i + 1], v[d] = R(v[d] ^ v[a], 8), v[c] += v[d], v[b] = R(v[b] ^ v[c], 7)
  for (int r = 0; r < 7; r++) {
    G(0, 4, 8, 12, 0); G(1, 5, 9, 13, 2); G(2, 6, 10, 14, 4); G(3, 7, 11, 15, 6); G(0, 5, 10, 15, 8); G(1, 6, 11, 12, 10); G(2, 7, 8, 13, 12); G(3, 4, 9, 14, 14);
    for (int i = 0; i < 16; i++) t[i] = w[P[i]];
    memcpy(w, t, 64);
  }
  for (int i = 0; i < 8; i++) { out[i] = v[i] ^ v[i + 8]; if (lf >> 31) out[i + 8] = v[i + 8] ^ h[i]; }
}
void b3_compress(u32 *out, const u32 *cv, const u32 *m, u32 lo, u32 hi, u32 lf) { b3_short(out, cv, m, lo, lf); }

static u32 coins[3];
static void fresh(void *o, u32 n) { coins[2]++; h_start('?'); h_in(coins, 12); h_out(o, n); }   // plays the random source
static i32 t[N];
static u32 try(const u8 *rs, u32 i) { rand_draw(rs, i); amul(S->u, S->r, BV); for (int a = 0; a < N; a++) S->u[a] = modq(S->u[a] + t[a]); return rand_stop(); }
static u32 rand_(const u8 *rs) { u32 i = 0; while (!try(rs, i)) i++; return i; }
static u32 output_trial(u32 n) { if (!nonce(n)) return 0; u32 any = S->head[53] % (4 * NL); list_start(); query(picked = any / 4, 1); dense(any % 4); wipe(S->work, NS); return 1; }
static double sum[M1]; static int averaging;
static double along;   // the part of z along c s, in standard deviations
static void response(void) {
  double a = 0, b = 0; i8 *cs = (i8 *)S->work;
  for (int i = 0; i < NS; i++) { double w = i < LK * D ? W1 : W2; a += w * cs[i] * (i < LK * D ? S->y[i] : S->u[i - LK * D]); b += w * cs[i] * cs[i]; }
  along = a * sqrt(2 * log(2) / (1 << 28) / b);
  if (averaging) for (int a = 0; a < LK; a++) for (int i = 0; i < K; i++) for (int x = 0; x < D; x++) { int e = (S->e[i] + x) % (2 * D); sum[a * D + x] += e < D ? S->y[a * D + e] : -S->y[a * D + e - D]; }
}

int main(int c, char **v) {
  mmap((void *)0x40000000, 4096, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0); mmap((void *)0x50000000, 1 << 18, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
  u32 seed[8], ak[12], z[16] = {0}; u8 rs[64], salt[64]; long n = c > 2 ? atol(v[c - 1]) : 0;
  if (!strcmp(v[1], "run")) {
    fread((void *)HOST, 1, 65536, stdin); const u32 *h = (const u32 *)HOST;
    struct sign_in in = {h + 2, h + 10, h + 18, h + 26, HOST + 136, h[1]}; u32 r = signer_sign(&in);
    printf("counts %u %ld %ld %ld %ld %ld %ld %ld\nreply ", r, keys, trials, lists, loops_, repeats, longs, far);
    for (u32 i = 0; i < port_sent(); i++) printf("%02x", ((u8 *)0x50000000)[i]);
    puts("");
  } else if (!strcmp(v[1], "find")) {
    fread(seed, 1, 32, stdin); fread(z, 1, 4, stdin); fread(rs, 1, 64, stdin); keygen(seed, z[0], (u8 *)ak); memcpy(t, S->u, sizeof t); printf("%u\n", rand_(rs));
  } else if (!strcmp(v[1], "sign")) for (long i = atol(v[2]); n--; i++) {   // a spend, and an output under a key of its own
    coins[0] = i; coins[2] = 0; fresh(seed, 32); fresh(rs, 64); fresh(salt, 64); keys = trials = lists = loops_ = repeats = longs = far = 0;
    keygen(seed, 0, (u8 *)ak); memcpy(t, S->u, sizeof t); u32 tries = rand_(rs) + 1; fresh(S->mu, 2 * LAM); fresh(z, 32);
    nonce_key(seed, 0, salt, z, z); u32 done = loops(), used = 0, good = 0;
    if (done) { trial(done - 1); used = shift((u8 *)S->work); good = !differ(S->work, S->sig, SIGLEN) && verify(S->sig); }
    printf("spend %ld %u %ld %ld %ld %ld %ld %ld %u %u\n", keys, tries, trials, lists, loops_, repeats, longs, far, used, good);
    memset(t, 0, sizeof t); wipe(S->s, NS); fresh(rs, 64); fresh(salt, 64); tries = rand_(rs) + 1; nonce_key(0, 0, salt, z + 8, z + 8); loops_ = used = 0;
    u32 a = 0; for (int l = 0; l < 8 && !used; l++) { while (!output_trial(a++)); used = shift(S->sig); }
    printf("output %u %u %ld %u %u\n", tries, a, loops_, used, used && verify(S->sig));
  } else if (!strcmp(v[1], "bottom")) {
    coins[1] = 2; wipe(S->s, NS);
    for (long i = atol(v[2]); i--;) {
      long pass = 0, coded = 0, l1 = 0, l2 = 0; u32 a = 0; fresh(rs, 64); rand_(rs); fresh(S->ck, 64);
      for (long j = 0; j < n; j++) { while (!output_trial(a++)); bytes = 0; pass += !!shift(S->sig); if (bytes) { long l = SIGLEN - RAW - bytes; coded++; l1 += l; l2 += l * l; } }
      printf("%ld %ld %ld %ld %ld\n", pass, n, coded, l1, l2);
    }
  } else if (!strcmp(v[1], "along")) {
    double a = 0, b = 0; coins[1] = 4; coins[0] = atol(v[2]); wipe(S->r, 2 * M);
    for (long i = 0; i < n; i++) { if (i % 100 == 0) { fresh(seed, 32); keygen(seed, 0, (u8 *)ak); } fresh(S->ck, 64); u32 j = 0; while (!trial(j++)); shift(S->sig); a += along; b += along * along; }
    printf("%f %f\n", a / n, b / n);
  } else if (!strcmp(v[1], "first")) {
    coins[1] = 3; fresh(seed, 32); keygen(seed, 0, (u8 *)ak); averaging = 1; wipe(S->r, 2 * M);
    for (long i = 1; i <= n; i++) {
      fresh(S->ck, 64); stuck = 1; u32 a = 0; while (!trial(a++)); shift(S->sig);
      if (!(i & (i - 1)) || i == n || i % 25000 == 0) {
        int wrong = 0; double e = 0; for (int x = 0; x < LK * D; x++) { double g = sum[x] / i / K; wrong += lround(g) != S->s[x]; e += (g - S->s[x]) * (g - S->s[x]); }
        printf("%ld %.3f %d\n", i, sqrt(e / (LK * D)), wrong);
      }
    }
  }
}
