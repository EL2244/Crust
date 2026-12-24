/* Tests and times inversions of the C implementation, in core cycles.
 *
 *   time NAME       the IFMA inversion as linked: compared with the portable one unless NAME has "bare", then timed
 *   time backends   for each backend: inversions, one squaring and whole calls
 *   time units      the same without squarings and calls
 *   time window     the value of WINDOW (cycles.h) */
#define _GNU_SOURCE
#include "curve.c"
#include "checked.h"
#include "cycles.h"

static fastp_curve storage __attribute__((aligned(64)));
static fastp_work work;
static const curve *c = (const curve *)&storage;
static memory *m;
static uint64_t text[16];
static uint8_t secret_key[66], point[132], out[132], seed[32];
static uint64_t op(int code, int n, int d, int a, int b) { return code | (uint64_t)n << 8 | (uint64_t)d << 16 | (uint64_t)a << 32 | (uint64_t)b << 48; }
static void run_text(void *x) { (void)x, execute(c, text, m, 0, 0, 0, 0); }
static void public_key(void *x) { (void)x, fastp_public_key(&storage, &work, out, secret_key); }
static void ecdh(void *x) { (void)x, fastp_ecdh(&storage, &work, out, secret_key, point, seed); }
static void signature(void *x) { (void)x, fastp_sign(&storage, &work, out, secret_key, secret_key, seed, 32); }

static void draw(uint64_t *x) {
  for (int i = 0; i < 9; i++) x[i] = i < c->words ? random_word() : 0;
  x[c->words - 1] >>= 64 * c->words - c->bits + 1;
}
static void inversions(int count, int passes, int modulus) {
  for (int i = 0; i < count; i++) text[i] = op(INVERT, c->limbs, SLOT * T3 | passes << 11, SLOT * T3, SLOT * modulus);
  text[count] = END;
}
/* inversion gives the cycles of one of ten in a chain. */
static double inversion(int passes) {
  m = memory_of(c, &work);
  draw(SLOT_AT(m, T3));
  inversions(0, passes, P);
  double empty = cycles(run_text, 0, 2001);
  inversions(10, passes, P);
  return (cycles(run_text, 0, 2001) - empty) / 10;
}
/* input number k: powers of two, then their negatives, zero and random numbers */
static void input(uint64_t *x, int k, const uint64_t *modulus) {
  memset(x, 0, 72);
  if (k < c->bits - 1) x[k / 64] = (uint64_t)1 << k % 64;
  else if (k < 2 * c->bits - 2) x[(k - c->bits + 1) / 64] = (uint64_t)1 << (k - c->bits + 1) % 64, fastp_sub(x, modulus, x);
  else if (k > 2 * c->bits - 2) draw(x);
}
/* wrong counts the inputs on which INVERT differs from the portable code. */
static int wrong(int passes) {
  int count = 0;
  for (int i = 0; i < 4000; i++) {
    int modulus = i % 2 ? N : P;
    uint64_t x[9], z[10];
    m = memory_of(c, &work);
    input(x, i / 2, SLOT_AT(m, modulus));
    memcpy(SLOT_AT(m, T3), x, 72);
    fastp_inverse(z, x, SLOT_AT(m, modulus), c->limbs, c->passes, 0);
    inversions(1, passes, modulus);
    run_text(0);
    count += memcmp(z, SLOT_AT(m, T3), 72) != 0;
  }
  return count;
}

/* two writes count pairs of secret inversions, modulo p and n, which run as one under PAIRED; or count divisions. */
static void two(int count, int divide) {
  uint64_t *at = text;
  for (int i = 0; i < count; i++) {
    int d = T0 + i % 2, a = T1 - i % 2;
    if (divide) *at++ = op(DIVIDE, 1, SLOT * d, SLOT * a, SLOT * T2);
    else for (int k = 0; k < 2; k++) *at++ = op(INVERT, c->limbs, SLOT * (d + 2 * k) | c->passes << 11, SLOT * (a + 2 * k), SLOT * (k ? N : P));
  }
  *at = END;
}
/* pair tests such a pair or division, and gives its cycles, or 0 if it is wrong. */
static double pair(uint64_t pace, int divide) {
  m = memory_of(c, &work);
  m->w[PACE] = pace;
  uint64_t *p = SLOT_AT(m, P), x[10], y[10], unit[9] = {1};
  for (int i = 0; i < 1000; i++) {
    draw(SLOT_AT(m, T1)), draw(SLOT_AT(m, T2)), draw(SLOT_AT(m, T3));
    if (divide) memcpy(y, SLOT_AT(m, T2), 72), fastp_mul(y, unit, p, c->words);
    else fastp_inverse(x, SLOT_AT(m, T1), p, c->limbs, c->passes, 0), fastp_inverse(y, SLOT_AT(m, T3), SLOT_AT(m, N), c->limbs, c->passes, 0);
    two(1, divide), run_text(0);
    if (divide) memcpy(x, SLOT_AT(m, T0), 72), fastp_mul(x, SLOT_AT(m, T1), p, c->words);
    if (divide ? memcmp(x, y, 72) : memcmp(x, SLOT_AT(m, T0), 72) || memcmp(y, SLOT_AT(m, T2), 72)) return 0;
  }
  two(0, divide);
  double empty = cycles(run_text, 0, 2001);
  two(6, divide);
  return (cycles(run_text, 0, 2001) - empty) / 6;
}

/* Public numbers: each sample inverts 32 further ones, so that no branch is learnt. */
static checker check;
static uint64_t pool[4096][9];
static int refused;
static void checked(uint64_t *z, const uint64_t *x) {
  candidate(z, x, &check);
  if (!accepted(z, x, &check)) refused++, fastp_inverse(z, x, check.m, c->limbs, c->passes, 1);
}
static void many(void *by_candidate) {
  static unsigned at;
  for (int i = 0; i < 32; i++) {
    const uint64_t *x = pool[at++ % 4096];
    if (by_candidate) checked(SLOT_AT(m, T3), x);
    else memcpy(SLOT_AT(m, T3), x, 72), run_text(0);
  }
}
static double public(int way) { /* 0: the full count, 1: leaving at g = 0, 2: a checked candidate */
  m = memory_of(c, &work);
  for (int i = 0; i < 4096; i++) draw(pool[i]);
  inversions(0, c->passes, P);
  double empty = way < 2 ? cycles(many, 0, 501) : 0;
  inversions(1, c->passes, P);
  text[0] |= (uint64_t)way << 12;
  return (cycles(many, way < 2 ? 0 : &check, 501) - empty) / 32;
}
/* tested compares checked with the portable code. Among the listed inputs some candidates have to be refused, among random ones few. */
static int tested(int modulus) {
  uint64_t x[9], y[10], z[10] = {1};
  m = memory_of(c, &work);
  const uint64_t *to = c->constants + SLOT * modulus;
  fastp_inverse(y, z, to, c->limbs, c->passes, 0), prepare(&check, to, c->words, y);
  refused = 0;
  for (int k = 0; k < 200000; k++) {
    if (k == 2 * c->bits - 1 && refused < 2) return 0;
    if (k == 2 * c->bits - 1) refused = 0;
    input(x, k, to), checked(z, x), fastp_inverse(y, x, to, c->limbs, c->passes, 0);
    if (memcmp(y, z, 72)) return 0;
  }
  return refused <= 20 && printf("checked P-%d refused %d\n", c->bits, refused);
}

int main(int argc, char **argv) {
  if (argc != 2) return 1;
  if (!strcmp(argv[1], "window")) return printf("%.0f\n", unshared()), 0;
  int calls = !strcmp(argv[1], "backends"), all = calls || !strcmp(argv[1], "units"), half = argv[1][0] == 'h' || argv[1][0] == 'f';
  unsigned cpu = fastp_cpu() | MORE, plain = cpu & ~FASTP_TUNED, list[] = {cpu, plain, plain | FASTP_NARROW, FASTP_MULX | FASTP_AVX2, FASTP_MULX, 0};
  if (!(cpu & FASTP_IFMA)) return printf("needs IFMA\n"), 1;
  for (int i = 0; i < (all ? 6 : 1); i++)
    for (int bits = 384; bits <= 521; bits += 137) {
      if (fastp_init(&storage, &work, bits, list[i])) return 1;
      const char *name = all ? (const char *[]){"ifma", "programs", "ifma128", "avx2", "mulx", "portable"}[i] : argv[1];
      if (!strstr(name, "bare") && (wrong(c->passes) || !wrong(c->passes / 2))) return printf("%s is wrong, or its control is not\n", name), 1;
      printf("%s P-%d inversion %.0f\n", name, bits, inversion(c->passes));
      if (!all) { /* 15 and 30 passes of modulus.c differ by 18 batches under half-delta and by 20 under period three */
        printf("%s P-%d batch %.1f\n", name, bits, (inversion(30) - inversion(15)) / (half ? 18 : 20));
        continue;
      }
      if (i == 0) {
        double t[] = {pair(0, 0), pair(PAIRED, 0), pair(PAIRED | WIDE_PAIR, 0), pair(0, 1)};
        for (int k = 0; k < 4; k++) printf("%s P-%d %s %.0f%s\n", name, bits, (const char *[]){"two", "pair256", "pair512", "divide"}[k], t[k], t[k] ? "" : " wrong");
      }
      if (!calls) continue;
      printf("%s P-%d full %.0f\n%s P-%d early %.0f\n", name, bits, public(0), name, bits, public(1));
      if (!list[i] && !(tested(N) && tested(P))) return printf("the checked inversion is wrong, or refuses too little or too much\n"), 1;
      if (!list[i]) printf("checked P-%d early %.0f\n", bits, public(2));
      int at = FIELD_AT + 8 * field_of(c)->unit;
      m = memory_of(c, &work);
      draw(SLOT_AT(m, T3));
      uint64_t chain[] = {op(SET, 1, at, SLOT * T3, 0), op(REPEAT, 50, 0, 0, 0), op(SQR, 1, at, at, 0), op(SQR, 1, at, at, 0), op(NEXT, 0, 0, 0, 0), END};
      memcpy(text, chain, sizeof chain);
      double few = cycles(run_text, 0, 2001);
      text[1] = op(REPEAT, 250, 0, 0, 0);
      printf("%s P-%d squaring %.1f\n", name, bits, (cycles(run_text, 0, 2001) - few) / 400);
      for (int j = 1; j < 66; j++) secret_key[j] = random_word(), seed[j % 32] = random_word();
      if (fastp_public_key(&storage, &work, point, secret_key)) return 1;
      printf("%s P-%d keygen %.0f\n%s P-%d sign %.0f\n", name, bits, cycles(public_key, 0, 2001), name, bits, cycles(signature, 0, 2001));
      printf("%s P-%d ecdh %.0f\n", name, bits, cycles(ecdh, 0, 1001));
    }
  return 0;
}
