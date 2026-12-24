// What provers and validators compute outside circuits: the fingerprint and its challenge.
#include "tags.h"
static void mul2(F *a, const F *b) {
  F p = fm(a[0], b[0]), q = fm(a[1], b[1]), r = fm(a[0] ^ a[1], b[0] ^ b[1]);
  a[0] = p ^ fm(q, uf(OMEGA));
  a[1] = r ^ p;
}
// product of gamma + x over n items of 32 bytes, on sixteen chains
static void fingerprint(const F *ga, const u8 *l, long n, F *pi) {
  V a[4][2], g0 = _mm512_broadcast_i32x4(ga[0]), g1 = _mm512_broadcast_i32x4(ga[1]),
             om = _mm512_broadcast_i32x4(uf(OMEGA)), ev = _mm512_setr_epi64(0, 1, 4, 5, 8, 9, 12, 13),
             od = _mm512_setr_epi64(2, 3, 6, 7, 10, 11, 14, 15);
  for (int j = 0; j < 4; j++) a[j][0] = _mm512_broadcast_i32x4(F1), a[j][1] = _mm512_setzero_si512();
  long i = 0;
  for (; i + 16 <= n; i += 16) {
    _Pragma("GCC unroll 4")
    for (int j = 0; j < 4; j++) {
      V x = _mm512_loadu_si512(l + 32 * i + 128 * j), y = _mm512_loadu_si512(l + 32 * i + 128 * j + 64),
        b0 = vx(g0, _mm512_permutex2var_epi64(x, ev, y)), b1 = vx(g1, _mm512_permutex2var_epi64(x, od, y)),
        p = vm(a[j][0], b0), q = vm(a[j][1], vm(b1, om)), r = vm(vx(a[j][0], a[j][1]), vx(b0, b1));
      a[j][0] = vx(p, q);
      a[j][1] = vx(p, r);
    }
  }
  pi[0] = F1;
  pi[1] = F0;
  for (int j = 0; j < 16; j++) mul2(pi, (F[]){((F *)a[j / 4])[j % 4], ((F *)a[j / 4])[4 + j % 4]});
  for (; i < n; i++) {
    F x[2];
    memcpy(x, l + 32 * i, 32);
    x[0] ^= ga[0];
    x[1] ^= ga[1];
    mul2(pi, x);
  }
}
// gamma is a tagged chain over the digest of the block's list, the commitment with its shift and key (160 bytes), and
// 29 constant blocks, the lag of Appendix C
static void challenge(const u8 *head, const u8 *l, long n, F *ga) {
  F b[128];
  b3(b, 32, l, 32 * n);
  memcpy(b + 2, head, 160);
  for (int i = 12; i < 128; i++) b[i] = uf(i);
  g_dig(b, 128, TAG_GAMMA, (u8 *)ga);
}
// Cm for the top digest cd: a hash of (s, cd + shift + H s); st is a block statement with shift and key filled in
static void commit_top(F *st, const F *cd, const F *s) {
  F x[SALT_WORDS + 2];
  memcpy(x, s, 16 * SALT_WORDS);
  for (int i = 0; i < 2; i++) {
    F y = cd[i] ^ st[B_SHIFT + i];
    for (int j = 0; j < SALT_WORDS; j++) y ^= fm(st[B_KEY + i + j], s[j]);
    x[SALT_WORDS + i] = y;
  }
  g_dig(x, SALT_WORDS + 2, TAG_COMMIT, (u8 *)(st + B_CM));
}
