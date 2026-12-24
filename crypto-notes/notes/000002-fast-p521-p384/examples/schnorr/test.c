/* test vectors.txt cases.txt: the scheme against spec.py, on every backend of this processor. */
#include <schnorr.h>
#include "../tests/choices.h"

enum { MOST = 100 };
static schnorr s;
static fastp_work w;
static schnorr_room *room;
static unsigned long checks, bad;
#define EXPECT(x) (checks++, (x) || (bad++, printf("line %d: %s\n", __LINE__, #x)))

static size_t unhex(uint8_t *out, const char *text) {
  size_t n = 0;
  for (unsigned v; sscanf(text, "%2x", &v) == 1; text += 2) out[n++] = (uint8_t)v;
  return n;
}

static uint8_t sigs[MOST * 133], pks[MOST * 67], texts[MOST][2100], ctx[255], rnd[32];
static const uint8_t *msgs[MOST];
static size_t lens[MOST], L;
static int batch(size_t m, uint8_t ctx_len) { return schnorr_verify_batch(&s, &w, room, m, sigs, pks, ctx, ctx_len, msgs, lens, rnd); }

/* vectors leaves those without a context in the lists above. */
static void vectors(FILE *f, const char *curve) {
  static char line[10000], word[6][4200];
  size_t m = 0;
  for (rewind(f); fgets(line, sizeof line, f);) {
    if (sscanf(line, "%s %s %s %s %s %s", word[0], word[1], word[2], word[3], word[4], word[5]) != 6 || strcmp(word[0], curve)) continue;
    uint8_t seed[66], mine[133], *pk = pks + (L + 1) * m, *sig = sigs + (2 * L + 1) * m, n = (uint8_t)unhex(ctx, word[2]);
    schnorr_key key;
    unhex(seed, word[1]), lens[m] = unhex(texts[m], word[3]), msgs[m] = texts[m], unhex(pk, word[4]), unhex(sig, word[5]);
    EXPECT(!schnorr_keygen(&s, &w, &key, seed) && !memcmp(key.pk, pk, L + 1));
    EXPECT(!schnorr_sign(&s, &w, mine, &key, ctx, n, msgs[m], lens[m]) && !memcmp(mine, sig, 2 * L + 1));
    EXPECT(!schnorr_verify(&s, &w, sig, pk, ctx, n, msgs[m], lens[m]));
    EXPECT(schnorr_verify(&s, &w, sig, pk, ctx, n, msgs[m], lens[m] + 1) && schnorr_verify(&s, &w, sig, pk, ctx, n ^ 1, msgs[m], lens[m]));
    for (size_t i = m % 5; i < 8 * (3 * L + 2); i += i < 16 ? 3 : 97) { /* one wrong bit in the signature or the key */
      uint8_t *at = i < 8 * (2 * L + 1) ? sig + i / 8 : pk + i / 8 - (2 * L + 1);
      *at ^= (uint8_t)(1 << i % 8);
      EXPECT(schnorr_verify(&s, &w, sig, pk, ctx, n, msgs[m], lens[m]));
      *at ^= (uint8_t)(1 << i % 8);
    }
    m += n == 0;
  }
  EXPECT(m >= 33);
}

static void exchange(size_t i, size_t j) {
  uint8_t t[66], *a = sigs + (2 * L + 1) * i + L + 1, *b = sigs + (2 * L + 1) * j + L + 1;
  memcpy(t, a, L), memmove(a, b, L), memcpy(b, t, L);
}

static void cases(FILE *f, const char *curve) {
  static char line[3000], kind[8], name[8], word[5][1200];
  static uint8_t claims[9 * 6 * 66], random[9 * 16], x[5][600];
  int seen = 0, held = 0, all = 0;
  for (rewind(f); fgets(line, sizeof line, f);) {
    int n = sscanf(line, "%7s %7s %s %s %s %s %s", kind, name, word[0], word[1], word[2], word[3], word[4]), answer = line[strlen(line) - 2] - '0';
    if (strcmp(name, curve)) continue;
    for (int i = 0; i < n - 2; i++) unhex(x[i], word[i]);
    seen |= 1 << (*kind - 'a');
    if (*kind == 'r') {
      order_reduce_by(&order521, x[2], x[0], 144);
      EXPECT(!memcmp(x[2], x[1], L));
      if (strspn(word[0], "0") < 2 * (112 - L)) continue;
      order_reduce(x[2], x[0] + 112 - L);
      EXPECT(!memcmp(x[2], x[1], L));
    } else if (*kind == 's') {
      order_multiply_add(x[4], x[0], x[1], x[2]);
      EXPECT(!memcmp(x[4], x[3], L));
      schnorr_nonzero(&s, x[4]);
      x[3][L - 1] |= strspn(word[3], "0") == 2 * L;
      EXPECT(!memcmp(x[4], x[3], L));
    } else if (*kind == 'c') { /* singly, and the true ones with every fourth false one in batches of nine */
      uint8_t *claim = claims + 6 * L * (size_t)held;
      memcpy(x[2] + L + 1, x[3], L + 1), memcpy(claim + 4 * L, x[0], L), memcpy(claim + 5 * L, x[1], L);
      if (fastp_decompress(&s.curve, &s.extra, &w, claim, x[2], 2)) {
        EXPECT(answer);
        continue;
      }
      EXPECT(fastp_check_claim(&s.curve, &s.extra, &w, claim) == answer);
      if (answer && rand() % 4) continue;
      all |= answer;
      if (++held < 9) continue;
      for (size_t i = 0; i < sizeof random; i++) random[i] = (uint8_t)rand();
      EXPECT(fastp_check_claims(&s.curve, &s.extra, &w, &room->room, claims, random, 9) == all);
      held = all = 0;
    } else {
      size_t m = strtoul(word[2], 0, 10), i = strtoul(word[3], 0, 10), j = strtoul(word[4], 0, 10);
      memcpy(rnd, x[0], 32), exchange(i, j);
      EXPECT(batch(m, 0) == answer && !memcmp((uint8_t *)(room + 1) + 6 * L * m, x[1], 16 * m));
      exchange(i, j);
    }
  }
  EXPECT(seen == (1 << ('r' - 'a') | 1 << ('s' - 'a') | 1 << ('c' - 'a') | 1 << ('b' - 'a')));
}

/* Lists of every length: all keys different, three keys, one key, and signatures that come again. */
static void lists(void) {
  for (int kind = 0; kind < 4; kind++) {
    for (size_t i = 0; i < MOST; i++) {
      schnorr_key key;
      size_t of = kind == 3 ? i % 3 : i;
      uint8_t seed[66] = {(uint8_t)(kind == 1 ? i % 3 : kind == 2 ? 0 : of)};
      memset(texts[i], (int)of, 300), msgs[i] = texts[i], lens[i] = 85 * (size_t)kind + (i > 30) + (i > 61);
      schnorr_keygen(&s, &w, &key, seed);
      schnorr_sign(&s, &w, sigs + (2 * L + 1) * i, &key, ctx, 5, msgs[i], lens[i]);
      memcpy(pks + (L + 1) * i, key.pk, L + 1);
    }
    for (size_t m = 0; m <= MOST; m += m < 18 || (m > 81 && m < 86) ? 1 : 16) {
      rnd[m % 32] = (uint8_t)rand();
      EXPECT(!batch(m, 5));
      for (int part = 0; part < 5 && m; part++) { /* the other y of R and of A, first bytes that name no point, s, a message */
        size_t i = part % 2 ? m - 1 : (size_t)rand() % m;
        uint8_t *at = part == 1 ? pks + (L + 1) * i : part == 4 ? texts[i] : sigs + (2 * L + 1) * i + (part == 3) * 2 * L;
        *at ^= part == 2 ? 4 : 1;
        EXPECT(batch(m, 5) == (part < 4 || lens[i] > 0));
        *at ^= part == 2 ? 4 : 1;
      }
    }
  }
}

/* A curve that fastp.h refuses gives no key and no signature. */
static void refused(void) {
  static schnorr spoilt;
  static const uint8_t zeros[sizeof(schnorr_key)];
  schnorr_key key, none;
  uint8_t seed[66] = {1}, sig[133];
  spoilt.size = s.size;
  schnorr_keygen(&s, &w, &key, seed);
  EXPECT(schnorr_sign(&spoilt, &w, sig, &key, 0, 0, seed, 3) == 1 && !memcmp(sig, zeros, 2 * L + 1));
  EXPECT(schnorr_keygen(&spoilt, &w, &none, seed) == 1 && !memcmp(&none, zeros, sizeof none));
}

int main(int argc, char **argv) {
  FILE *f = argc > 2 ? fopen(argv[1], "r") : 0, *g = argc > 2 ? fopen(argv[2], "r") : 0;
  unsigned cpu[CHOICES];
  int count = choices(cpu);
  if (!f || !g || !(room = malloc(sizeof *room + MOST * SCHNORR_BYTES))) return 2;
  for (int i = 0; i < count; i++) {
    if (schnorr_init(&s, &w, cpu[i])) return 2;
    L = (size_t)s.size;
    vectors(f, "p521");
    cases(g, "p521");
    lists();
    refused();
    if (bad) return printf("cpu %u: %lu wrong\n", cpu[i], bad), 1;
  }
  printf("%lu checks\n", checks);
  return 0;
}
