// check format.kf verifier batch [flips [repetitions]] : runs the compiled verifier on a batch (items, then proof)
#include "interface.h"
#include "blake3.h"
#include "programs.h"
#include "formats.h"
void *gk_px(const Pg *);
long gk_run(const Pg *, const u8 *, F *, F *, long, F *, long);

static Pg *verifier;
static F *words, errors[128];

static long false_rows(const u8 *batch) {
  return gk_run(verifier, batch, words, words + verifier->nword, -1, errors, -1);
}

static u64 next_random(void) {
  static u64 s = 88172645463325252ULL;
  s ^= s << 13;
  s ^= s >> 7;
  s ^= s << 17;
  return s * 0x2545F4914F6CDD1DULL;
}

int main(int c, char **v) {
  static Fm format;
  if (c < 4) return puts("check format.kf verifier batch [flips [repetitions]]"), 2;
  f_init();
  fm_load(&format, v[1]);
  tb_init();
  verifier = pg_load(v[2]);
  if (memcmp(verifier->pad + 4, format.fd, 32)) return puts("the verifier is for another format"), 2;
  gk_px(verifier);
  words = big(16L * (verifier->nword + verifier->nform));
  u8 *batch = big(verifier->nin + 65536);
  FILE *f = fopen(v[3], "rb");
  long n = f ? fread(batch, 1, verifier->nin + 1, f) : -1;
  if (n != verifier->nin) return printf("refused: length %ld, not %d\n", n, verifier->nin), 1;
  long bad = false_rows(batch);
  printf(bad ? "refused: %ld false rows\n" : "accepted\n", bad);
  int flips = c > 4 ? atoi(v[4]) : 0, passed = 0, repetitions = c > 5 ? atoi(v[5]) : 0;
  for (int i = 0; i < flips; i++) {
    long j = next_random() % n;
    u8 m = 1 << next_random() % 8;
    batch[j] ^= m;
    passed += !false_rows(batch);
    batch[j] ^= m;
  }
  if (flips) printf("flips accepted %d of %d\n", passed, flips);
  u64 t = nanos();
  for (int i = 0; i < repetitions; i++) false_rows(batch);
  if (repetitions) fprintf(stderr, "%.2f ms a check\n", (nanos() - t) / 1e6 / repetitions);
  return bad > 0;
}
