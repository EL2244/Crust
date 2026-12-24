// What a host can compute from the bytes that the streamed prover releases. A library for faults.py.
#define main stream_main
#include "stream.c"
#undef main

enum { TREE = 98, GROUP = 12, OPEN = 32, DELTA = 8 + TREE * NT + GROUP * NG, WORDS = DELTA + 5 + OPEN * NT };

int words(void) { return WORDS; }
int sbox(int s) { return SB[s]; }

// The public k0 of a seed.
void key0(const u32 *seed, u8 *k0) {
  u32 pk[12];
  keygen(pk, seed);
  memcpy(k0, pk, 16);
}

// The prover's x, to score a run.
void secret(const u32 *seed, u8 *x) {
  u32 b[16];
  xof(b, seed, 0);
  memcpy(x, b, 16);
}

// Byte n of block 0 from eight bit planes.
static u8 byte_of(const u32 *planes, int n) {
  int lane = 8 * (n & 3) + 2 * (n >> 2), v = 0;
  F(i, 8) v |= (planes[i] >> lane & 1) << i;
  return v;
}

// Is x a secret for the public key (k0, y0) of this request and header?
static int fits(const u32 *request, const u32 *header, const u8 *x) {
  u8 y[16];
  aes(y, (const u8 *)request, x);
  F(n, 16) if (y[n] != byte_of(header, n)) return 0;
  return 1;
}

static int delta(const u32 *proof, int j) { return proof[DELTA + (j >> 4)] >> 2 * (j & 15) & 3; }

// Two proofs that open a tree at different leaves show its four seeds, if they share them. The seeds unmask c_j,
// which holds x. Returns 1, with x, if some tree gives a secret for the key of proof a.
int two_openings(const u32 *request, const u32 *a, const u32 *b, u8 *x) {
  F(j, NT) {
    int da = delta(a, j);
    if (da == delta(b, j)) continue;
    u32 u[8], r[16];
    const u32 *c = a + 8 + TREE * j + GROUP * (j / 8);
    F(i, 8) u[i] = c[80 + i];
    F(leaf, 4) {  // words 80..87 of a vector are words 88..95 of its seed's expansion
      xof(r, (leaf == da ? b : a) + DELTA + 5 + OPEN * j + 8 * leaf, 5);
      F(i, 8) u[i] ^= r[8 + i];
    }
    F(n, 16) x[n] = byte_of(u, n);
    if (fits(request, a, x)) return 1;
  }
  return 0;
}

// The byte of y0 that state byte n of the last round reaches.
static int shifted(int n) {
  F(i, 16) if (((i + 4 * (i & 3)) & 15) == n) return i;
  return -1;
}

// Searches for a message under which the header, and the header with d added at the place of state byte n, have the
// same tag. The message is a counter in word 8 of the request. Returns the number of messages tried.
u32 match_tag(u32 *request, const u32 *header, int n, int d, u32 mask) {
  int out = shifted(n), lane = 8 * (out & 3) + 2 * (out >> 2);
  u32 m[2][16] = {{0}}, s[2][12];
  F(i, 8) m[0][i] = header[i], m[1][i] = header[i] ^ (u32)(d >> i & 1) << lane;
  for (request[8] = 0;; request[8]++) {
    F(i, 8) s[0][i] = spec[i];
    ab(s[0], request, 0, 0, 0);
    memcpy(s[1], s[0], sizeof s[0]);
    F(q, 2) ab(s[q], m[q], 1, ROLE, 0);
    if (!((s[0][0] ^ s[1][0]) & mask)) return request[8] + 1;
  }
}

// The difference between two headers at the place of state byte n.
int difference(const u32 *header, const u32 *other, int n) { return byte_of(header, shifted(n)) ^ byte_of(other, shifted(n)); }

// d[n] is the output difference seen when bit 0 of state byte n was flipped before the last round. Each leaves two or four
// values of that byte, and each choice of the state gives a candidate for x. Returns 1, with x, if one fits.
int last_round(const u32 *request, const u32 *header, const u8 *d, u8 *x) {
  u8 key[16], rc = 1, options[16][4];
  int count[16] = {0}, pick[16] = {0};
  memcpy(key, request, 16);
  F(r, 10) {
    F(i, 4) key[i] ^= SB[key[12 + (i + 1 & 3)]];
    key[0] ^= rc, rc = xm(rc);
    F(i, 12) key[4 + i] ^= key[i];
  }
  F(n, 16) F(s, 256) if ((SB[s] ^ SB[s ^ 1]) == d[n] && count[n] < 4) options[n][count[n]++] = s;
  F(n, 16) if (!count[n]) return 0;
  for (;;) {
    F(n, 16) x[shifted(n)] = byte_of(header, shifted(n)) ^ key[shifted(n)] ^ SB[options[n][pick[n]]];
    if (fits(request, header, x)) return 1;
    int n = 0;
    while (n < 16 && ++pick[n] == count[n]) pick[n++] = 0;
    if (n == 16) return 0;
  }
}
