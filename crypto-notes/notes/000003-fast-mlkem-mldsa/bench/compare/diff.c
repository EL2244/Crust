/* diff N A=a.so B=b.so : cross-checks B against A on N random inputs per algorithm, and on altered ML-DSA signatures. Exit 1 on
 * any disagreement. */
#include "pq.h"
static uint64_t rs = 0x243f6a8885a308d3ull;
static uint64_t rnd(void) {
  rs ^= rs << 13; /* Marsaglia's xorshift */
  rs ^= rs >> 7;
  rs ^= rs << 17;
  return rs;
}
static void fill(uint8_t *b, size_t n) {
  for (size_t i = 0; i < n; i++)
    b[i] = rnd() >> 24;
}
static long bad, tot;
static uint8_t z[32];
#define T(c, what)                                                                                                     \
  do {                                                                                                                 \
    tot++;                                                                                                             \
    if (!(c)) {                                                                                                        \
      bad++;                                                                                                           \
      if (bad < 30)                                                                                                    \
        printf("MISMATCH %s %d iter %d\n", what, p, i);                                                                \
    }                                                                                                                  \
  } while (0)
#define SG (y.srand ? x.verify(e1, x.pk, m, ml, cx, cl, s2, x.sg) == 1 : !memcmp(s1, s2, x.sg))
#define EN                                                                                                             \
  (y.erand ? (x.dec(D1, s2, x.ct, a) == 1 && !memcmp(a, ss2, 32)) : !memcmp(s1, s2, x.ct) && !memcmp(ss1, ss2, 32))
#define TE(r, w) T(r1 == 1 && (r) == 1 && (EN), w)
int main(int c, char **v) {
  int N = atoi(v[1]);
  Lib A = lib_open(v[2]), Bb = lib_open(v[3]);
  static uint8_t k[66], s1[5000], s2[5000], m[300], cx[255], a[5000], b[5000],
      e1[2600], e2[2600], d1[5000], ss1[32], ss2[32];
  for (int j = 0; j < 3; j++) {
    int p = j == 0 ? 44 : j == 1 ? 65 : 87;
    DSA x = dsa_of(&A, p), y = dsa_of(&Bb, p);
    if (!x.fromseed || !y.fromseed)
      continue;
    long t0 = tot;
    for (int i = 0; i < N; i++) {
      fill(k, 32);
      void *h1 = x.fromseed(k), *h2;
      x.keygen(k, e1, d1);
      if (y.krand)
        h2 = y.import(d1, x.sk);
      else {
        h2 = y.fromseed(k);
        y.pkof(h2, e2);
        T(!memcmp(e1, e2, x.pk), "dsa pk");
      }
      if (y.keygen && !y.krand)
        T(y.keygen(k, e2, b) == 1 && !memcmp(e1, e2, x.pk) && !memcmp(d1, b, x.sk), "dsa keygen");
      void *h3 = y.import ? y.import(d1, x.sk) : 0;
      void *hx2 = y.fromseedx && (i & 1) ? y.fromseedx(k) : y.expand ? y.expand(y.fromseed(k)) : 0;
      void *pp = y.prep ? y.prep(e1, x.pk) : 0;
      for (int r = 0; r < 3; r++) {
        size_t ml = rnd() % 300, cl = r && !y.noctx ? rnd() % 256 : 0;
        fill(m, ml);
        fill(cx, cl);
        T(x.sign(h1, m, ml, cx, cl, z, s1) == 1 && y.sign(h2, m, ml, cx, cl, z, s2) == 1 && SG, "dsa sign");
        if (hx2)
          T(y.signx(hx2, m, ml, cx, cl, z, s2) == 1 && SG, "dsa signx");
        if (h3)
          T(y.sign(h3, m, ml, cx, cl, z, s2) == 1 && SG, "dsa import sign");
        if (y.sign1)
          T(y.sign1(d1, x.sk, m, ml, cx, cl, z, s2) == 1 && SG, "dsa sign1");
        for (int mu = 0; mu < 2; mu++) {
          memcpy(a, s1, x.sg);
          if (mu == 1)
            a[rnd() % x.sg] ^= 1 << (rnd() & 7);
          int r1 = x.verify(e1, x.pk, m, ml, cx, cl, a, x.sg), r2 = y.verify(e1, x.pk, m, ml, cx, cl, a, x.sg);
          T(r1 == r2 && (mu || r1 == 1), "dsa verify");
          if (pp)
            T(y.pverify(pp, m, ml, cx, cl, a, x.sg) == r1, "dsa pverify");
        }
      }
      x.fr(h1);
      y.fr(h2);
      if (h3)
        y.fr(h3);
      if (hx2)
        y.xfree(hx2);
      if (pp)
        y.pfree(pp);
    }
    printf("ML-DSA-%d: %ld checks\n", p, tot - t0);
  }
  for (int j = 0; j < 3; j++) {
    int p = 512 + 256 * j;
    KEM x = kem_of(&A, p), y = kem_of(&Bb, p);
    if (!x.keygen || !y.keygen)
      continue;
    long t0 = tot;
    for (int i = 0; i < N; i++) {
      fill(k, 64);
      x.keygen(k, e1, d1);
      y.keygen(k, e2, b);
      if (!y.krand)
        T(!memcmp(e1, e2, x.ek) && (!y.idk || !x.idk || !memcmp(d1, b, x.dk)), "kem keygen");
      void *D1 = x.idk ? x.idk(d1, x.dk) : x.dkseed(k), *D2 = y.idk ? y.idk(d1, x.dk) : y.dkseed(k);
      {
        memcpy(e2, e1, x.ek);
        fill(m, 32);
        void *h1 = x.iek(e2, x.ek), *h2 = y.iek(e2, x.ek);
        int r1 = h1 && x.enc(h1, m, s1, ss1) == 1, r2 = h2 && y.enc(h2, m, s2, ss2) == 1;
        TE(r2, "kem encaps");
        if (y.enc1) {
          r2 = y.enc1(e2, x.ek, m, s2, ss2) == 1;
          TE(r2, "kem enc1");
        }
        if (y.prep) {
          void *h3 = y.prep(e2, x.ek);
          int r3 = h3 && y.penc(h3, m, s2, ss2) == 1;
          TE(r3, "kem encaps precomputed");
          if (h3)
            y.pfree(h3);
        }
        if (h1)
          x.ekfree(h1);
        if (h2)
          y.ekfree(h2);
        if (r1) {
          T(x.dec(D1, s1, x.ct, a) == 1 && y.dec(D2, s1, x.ct, b) == 1 && !memcmp(a, b, 32) && !memcmp(a, ss1, 32),
            "kem decaps");
          if (y.dec1)
            T(y.dec1(d1, x.dk, s1, x.ct, b) == 1 && !memcmp(a, b, 32), "kem dec1");
          if (y.kgdec && !y.krand)
            T(y.kgdec(k, s2, s1, x.ct, b) == 1 && !memcmp(a, b, 32) && !memcmp(s2, e1, x.ek), "kem kgdec");
        }
      }
      x.dkfree(D1);
      y.dkfree(D2);
    }
    printf("ML-KEM-%d: %ld checks\n", p, tot - t0);
  }
  printf("%s vs %s: %ld checks, %ld mismatches\n", A.name, Bb.name, tot, bad);
  return bad != 0;
}
