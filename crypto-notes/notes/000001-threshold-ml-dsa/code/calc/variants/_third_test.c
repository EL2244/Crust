/* Finds challenges of ML-DSA-44 that fail the test on c t0, for sets_yedoma_third_test.py.
   Standard input: 64 bytes (tr in mode m, mu in mode w), w1 as 768 packed bytes, and t0 as 1024 numbers of four bytes. Arguments: mode, first, last.
   Mode m: the number i gives the message "m" followed by i in eight bytes. Mode w: its digits in base 44 take the last eight places of w1.
   It prints each i from first to last - 1 for which a coefficient of c t0 has size 95232 or more. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const uint64_t RC[24] = {0x1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009,
  0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008};
static const int TURN[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
static inline uint64_t rot(uint64_t x, int n) { return n ? x << n | x >> (64 - n) : x; }

static void keccak(uint64_t *a) {
  for (int r = 0; r < 24; r++) {
    uint64_t c[5], b[25];
#pragma GCC unroll 5
    for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
#pragma GCC unroll 25
    for (int i = 0; i < 25; i++) {
      int x = i % 5, y = i / 5;
      b[y + 5 * ((2 * x + 3 * y) % 5)] = rot(a[i] ^ c[(x + 4) % 5] ^ rot(c[(x + 1) % 5], 1), TURN[i]);
    }
#pragma GCC unroll 25
    for (int i = 0; i < 25; i++) a[i] = b[i] ^ (~b[i - i % 5 + (i + 1) % 5] & b[i - i % 5 + (i + 2) % 5]);
    a[0] ^= RC[r];
  }
}

/* SHAKE256 on a little-endian machine: whole blocks of 136 bytes, and then the rest with its padding. */
static void blocks(uint64_t *s, const uint8_t *in, int n) {
  for (; n > 0; n--, in += 136) {
    for (int i = 0; i < 136; i++) ((uint8_t *)s)[i] ^= in[i];
    keccak(s);
  }
}
static void last(uint64_t *s, const uint8_t *in, int n) {
  uint8_t *t = (uint8_t *)s;
  for (int i = 0; i < n; i++) t[i] ^= in[i];
  t[n] ^= 0x1f, t[135] ^= 0x80;
  keccak(s);
}

static int32_t whole[2][4][512];
static int16_t eighth[2][4][512];
typedef int16_t lanes __attribute__((vector_size(64)));
static const lanes none;

static int fails(const uint64_t *digest) {
  uint64_t s[25] = {0}, signs;
  int8_t c[256] = {0};
  int at = 8, place[39], minus[39], n = 0;
  last(s, (const uint8_t *)digest, 32);
  signs = s[0];
  for (int i = 256 - 39; i < 256; i++) {
    int j;
    do {
      if (at == 136) keccak(s), at = 0;
      j = ((uint8_t *)s)[at++];
    } while (j > i);
    c[i] = c[j], c[j] = 1 - 2 * (signs & 1), signs >>= 1;
  }
  for (int i = 0; i < 256; i++)
    if (c[i]) place[n] = 256 - i, minus[n++] = c[i] < 0;
  for (int r = 0; r < 4; r++) {
    lanes near = {0};      /* sums of eighths are under 39 off */
    for (int j = 0; j < 256; j += 128) {
      lanes x[4] = {0}, y;
      for (int k = 0; k < 39; k++)
        for (int h = 0; h < 4; h++) memcpy(&y, &eighth[minus[k]][r][place[k] + j + 32 * h], sizeof y), x[h] += y;
      for (int h = 0; h < 4; h++) near |= (x[h] > 95232 / 8 - 40) | (x[h] < 40 - 95232 / 8);
    }
    if (!memcmp(&near, &none, sizeof near)) continue;
    for (int j = 0; j < 256; j++) {
      int32_t v = 0;
      for (int k = 0; k < 39; k++) v += whole[minus[k]][r][place[k] + j];
      if (abs(v) >= 95232) return 1;
    }
  }
  return 0;
}

int main(int count, char **arg) {
  uint8_t head[64], in[832], message[75] = {0};
  int32_t t0[1024];
  uint64_t start[25] = {0};
  if (count != 4 || fread(head, 1, 64, stdin) != 64 || fread(in + 64, 1, 768, stdin) != 768 || fread(t0, 4, 1024, stdin) != 1024) return 1;
  for (int i = 0; i < 1024; i++) if (t0[i] < -4096 || t0[i] > 4096) return fputs("t0 out of range\n", stderr), 2;
  for (int i = 0; i < 1024; i++)
    for (int minus = 0; minus < 2; minus++)
      for (int half = 0; half < 2; half++) {
        int32_t v = minus == half ? -t0[i] : t0[i];
        whole[minus][i / 256][256 * half + i % 256] = v, eighth[minus][i / 256][256 * half + i % 256] = v / 8;
      }
  memcpy(in, head, 64), memcpy(message, head, 64), message[66] = 'm';
  blocks(start, in, 6);
  if (arg[1][0] != 'm' && strtoull(arg[3], 0, 10) > 14048223625216ull) return fputs("last too large\n", stderr), 2;
  for (uint64_t i = strtoull(arg[2], 0, 10), end = strtoull(arg[3], 0, 10); i < end; i++) {
    uint64_t s[25] = {0};
    if (arg[1][0] == 'm') {
      memcpy(message + 67, &i, 8);
      last(s, message, 75);
      memcpy(in, s, 64), memset(s, 0, sizeof s);
      blocks(s, in, 6);
    } else {
      uint64_t digits = 0, rest = i;
      for (int k = 0; k < 8; k++, rest /= 44) digits |= rest % 44 << 6 * k;
      memcpy(in + 826, &digits, 6), memcpy(s, start, sizeof s);
    }
    last(s, in + 816, 16);
    if (fails(s)) printf("%llu\n", (unsigned long long)i);
  }
  return 0;
}
