/* drive CPU BITS WHAT: calls of the C implementation, each once, under these bits of cpu (hexadecimal).
 * WHAT is a method of fastp_init_with (hexadecimal; 0 is that of fastp_init), under which the main calls run, or a group of further calls: eight, points, claims. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "fastp.h"
volatile long follow; /* hw follows all calls of the assembly while this is set, and else one in some */
static fastp_curve c; static fastp_work w; static fastp_key key; static fastp_peer peer; static fastp_extra e; static fastp_room room;
static int size, bad;
static void __attribute__((noinline)) grow(void) { volatile char b[1 << 20]; memset((void *)b, 1, sizeof b); }
static void draw(uint8_t *to, int n) { while (n--) to[n] = rand(); }
static void scalars(uint8_t *to, int n) { draw(to, n * size); while (n--) to[n * size] = 0; }
#define GOOD(call) (bad |= (call) != 0)
#define REFUSED(call) (bad |= (call) == 0)

static void main_calls(void) {
  uint8_t d[66], k[66], s[32], h[64], p[132], x[66], y[66], g[132];
  scalars(d, 1), scalars(k, 1), draw(s, 32), draw(h, 64);
  follow = 1; GOOD(fastp_public_key(&c, &w, p, d)); GOOD(fastp_sign(&c, &w, g, d, k, h, 64)); GOOD(fastp_verify(&c, &w, p, h, 64, g)); GOOD(fastp_ecdh(&c, &w, x, k, p, s));
  follow = 0; GOOD(fastp_prepare_key(&c, &w, &key, p));
  follow = 1; GOOD(fastp_verify_prepared(&c, &w, &key, h, 64, g));
  follow = 0; GOOD(fastp_prepare_peer(&c, &w, &peer, p, s));
  follow = 1; GOOD(fastp_ecdh_prepared(&c, &w, y, k, &peer)); GOOD(memcmp(x, y, size));
  g[9] ^= 1; REFUSED(fastp_verify(&c, &w, p, h, 64, g));
  p[20] ^= 1; REFUSED(fastp_ecdh(&c, &w, x, k, p, s));
}

static void further_calls(char group) {
  enum { CLAIMS = 8 };
  static uint8_t d[8 * 66], k[8 * 66], h[8 * 48], p[16 * 132], g[8 * 132], small[16 * 67], q[16 * 132], m[6 * 132], claims[CLAIMS * 6 * 66], random[16 * CLAIMS], one[66], r[66];
  scalars(d, 8), scalars(k, 8), draw(h, sizeof h), draw(random, sizeof random), one[size - 1] = 1;
  GOOD(fastp_extend(&c, &e));
  follow = group == 'e'; GOOD(fastp_public_keys8(&c, &e, &w, p, d)); GOOD(fastp_sign8(&c, &e, &w, g, d, k, h, 48));
  follow = group == 'p'; GOOD(fastp_check_point(&c, &w, p)); GOOD(fastp_multiply(&c, &e, &w, q, k, p, random));
  memcpy(p + 16 * size, p, 16 * size);
  for (int i = 0; i < 16; i++) small[i * (size + 1)] = 2 + (p[2 * size * (i + 1) - 1] & 1), memcpy(small + i * (size + 1) + 1, p + 2 * size * i, size);
  for (int n = 1; n <= 16; n *= 4) GOOD(fastp_decompress(&c, &e, &w, q, small, n)), GOOD(memcmp(p, q, 2 * size * n));
  for (int n = 2; n <= 6; n++) if (6 % n == 0) GOOD(fastp_multiples(&c, &e, &w, m, p, n)), GOOD(fastp_verify_multiples(&c, &e, &w, m, n, h, 48, g));
  for (int i = 0; i < 2; i++) GOOD(fastp_verify_even(&c, &e, &w, p + 2 * size * i, h + 48 * i, 48, g + 2 * size * i));
  follow = 0;
  for (int i = 0; i < CLAIMS; i++) { /* with the nonce 1 the signature of a digest r is (x, r + x·d) for x = x(G), so a claim has s = r + x·d and h = x */
    uint8_t *a = claims + 6 * size * i;
    h[48 * i] = 0, memcpy(r + size - 48, h + 48 * i, 48), memcpy(a, p + 2 * size * i, 2 * size);
    GOOD(fastp_public_key(&c, &w, a + 2 * size, r)); GOOD(fastp_sign(&c, &w, g, d + size * i, one, h + 48 * i, 48));
    memcpy(a + 4 * size, g + size, size), memcpy(a + 5 * size, g, size);
  }
  follow = group == 'c'; GOOD(fastp_check_claim(&c, &e, &w, claims)); GOOD(fastp_check_claims(&c, &e, &w, &room, claims, random, CLAIMS));
  claims[5 * size - 1] ^= 1; REFUSED(fastp_check_claim(&c, &e, &w, claims));
}

int main(int n, char **v) {
  unsigned cpu = strtoul(v[1], 0, 16); int bits = atoi(v[2]), further = strlen(v[3]) > 3;
  size = (bits + 7) / 8; grow(); unsigned seed = getenv("SEED") ? atoi(getenv("SEED")) : time(0); srand(seed);
  GOOD(fastp_init_with(&c, &w, bits, cpu, further ? 0 : strtoul(v[3], 0, 16)));
  if (further) further_calls(v[3][0]); else main_calls();
  fprintf(stderr, "%s cpu %x of %x, bits %d, %s, SEED=%u\n", bad ? "--- FAIL" : "right results:", cpu, fastp_cpu(), bits, v[3], seed); return bad;
}
